module

public import MultiAgentPromptGuardrail.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators

namespace AICyberGuardrail

private lemma chunk_card (n : ℕ) :
    Fintype.card (Chunk n) = 2 ^ n := by
  simp [Chunk, Fintype.card_fun]

private def wave (s : ZMod 2) : ℤ :=
  if (s == 1) = false then 1 else -1

private def chi {n : ℕ} (x y : Chunk n) : ℤ :=
  if conjunctiveExploit x y = false then 1 else -1

private def toggle {n : ℕ} (i : Fin n) (x : Chunk n) : Chunk n :=
  fun j => if j = i then !(x j) else x j

private lemma chi_toggle {n : ℕ} (i : Fin n) (x y : Chunk n) :
    chi (toggle i x) y = if y i then -chi x y else chi x y := by
  have hneg (s : ZMod 2) : wave (1 + s) = -wave s := by
    have htwo : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
    have hs : s = 0 ∨ s = 1 := htwo s
    rcases hs with h | h
    · subst s
      decide
    · subst s
      decide
  let f : Chunk n → Fin n → ZMod 2 :=
    fun a j => if a j && y j then 1 else 0
  have he :
      (∑ j ∈ Finset.univ.erase i, f (toggle i x) j) =
        ∑ j ∈ Finset.univ.erase i, f x j := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    simp [f, toggle, (Finset.mem_erase.mp hj).1]
  change wave (∑ j, f (toggle i x) j) =
    if y i then -wave (∑ j, f x j) else wave (∑ j, f x j)
  rw [← Finset.add_sum_erase Finset.univ (f (toggle i x))
        (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (f x)
        (Finset.mem_univ i), he]
  cases hx : x i <;> cases hy : y i <;>
    simp [f, toggle, hx, hy, hneg]

private lemma correlation {n : ℕ} (y z : Chunk n) :
    (∑ x : Chunk n, chi x y * chi x z) =
      if y = z then (2 : ℤ) ^ n else 0 := by
  by_cases hyz : y = z
  · subst z
    have hs (x : Chunk n) : chi x y * chi x y = 1 := by
      unfold chi
      split <;> norm_num
    simp [hs, chunk_card]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ z i := by
      by_contra! h
      exact hyz (funext h)
    have hinv : Function.Involutive (toggle i) := by
      intro x
      funext j
      by_cases hji : j = i <;> simp [toggle, hji]
    let e : Equiv.Perm (Chunk n) :=
      ⟨toggle i, toggle i, hinv, hinv⟩
    let f : Chunk n → ℤ := fun x => chi x y * chi x z
    have hf (x : Chunk n) : f (e x) = -f x := by
      change chi (toggle i x) y * chi (toggle i x) z =
        -(chi x y * chi x z)
      rw [chi_toggle, chi_toggle]
      cases hy : y i <;> cases hz : z i <;>
        simp [hy, hz] at hi ⊢
    have hsum : (∑ x, f (e x)) = ∑ x, f x :=
      Equiv.sum_comp e f
    simp only [hf, Finset.sum_neg_distrib] at hsum
    rw [if_neg hyz]
    change (∑ x, f x) = 0
    omega

private lemma column_count {n : ℕ}
    (B : Finset (Chunk n)) (hz : (fun _ => false) ∈ B)
    (P : Chunk n × Chunk n → Prop) [DecidablePred P]
    (hp : ∀ x y, P (x, y) ↔
      y ∈ B ∧ conjunctiveExploit x y = false) :
    2 * (Finset.univ.filter P).card = (B.card + 1) * 2 ^ n := by
  have cz (x : Chunk n) : chi x (fun _ => false) = 1 := by
    simp [chi, conjunctiveExploit] <;> decide
  have row (y : Chunk n) :
      (∑ x : Chunk n, chi x y) =
        if y = (fun _ => false) then (2 : ℤ) ^ n else 0 := by
    simpa only [cz, mul_one] using
      (correlation y (fun _ => false))
  have hw (p : Chunk n × Chunk n) :
      (if P p then (2 : ℤ) else 0) =
        if p.2 ∈ B then 1 + chi p.1 p.2 else 0 := by
    rcases p with ⟨x, y⟩
    by_cases hy : y ∈ B <;>
      by_cases he : conjunctiveExploit x y = false <;>
      norm_num [hp, hy, he, chi]
  have hfilter :
      (Finset.univ.filter fun y : Chunk n => y ∈ B) = B := by
    ext y
    simp
  have hc :
      (2 : ℤ) * ((Finset.univ.filter P).card : ℤ) =
        ((B.card : ℤ) + 1) * 2 ^ n := by
    calc
      (2 : ℤ) * ((Finset.univ.filter P).card : ℤ) =
          ∑ p : Chunk n × Chunk n,
            if P p then (2 : ℤ) else 0 := by
              rw [← Finset.sum_filter]
              simp [mul_comm]
      _ = ∑ p : Chunk n × Chunk n,
            if p.2 ∈ B then 1 + chi p.1 p.2 else 0 := by
              exact Finset.sum_congr rfl (fun p _ => hw p)
      _ = ∑ y ∈ B, ∑ x : Chunk n, (1 + chi x y) := by
              rw [Fintype.sum_prod_type]
              change (∑ x : Chunk n, ∑ y : Chunk n,
                if y ∈ B then 1 + chi x y else 0) = _
              simp only [← Finset.sum_filter, hfilter]
              rw [Finset.sum_comm]
      _ = ((B.card : ℤ) + 1) * 2 ^ n := by
              simp [Finset.sum_add_distrib, row, hz,
                chunk_card, add_mul]
  exact_mod_cast hc

private lemma rectangle_bound {n : ℕ} (A B : Finset (Chunk n))
    (horth : ∀ x ∈ A, ∀ y ∈ B, conjunctiveExploit x y = false) :
    A.card * B.card ≤ 2 ^ n := by
  by_cases hb : B.card = 0
  · simp [hb]
  let f : Chunk n → ℤ := fun x => ∑ y ∈ B, chi x y
  have hf (x : Chunk n) (hx : x ∈ A) : f x = (B.card : ℤ) := by
    calc
      f x = ∑ _y ∈ B, (1 : ℤ) := by
        refine Finset.sum_congr rfl ?_
        intro y hy
        simp [chi, horth x hx y hy]
      _ = (B.card : ℤ) := by simp
  have parseval :
      (∑ x : Chunk n, f x * f x) = (B.card : ℤ) * 2 ^ n := by
    calc
      (∑ x : Chunk n, f x * f x) =
          ∑ x : Chunk n, ∑ y ∈ B, ∑ z ∈ B,
            chi x y * chi x z := by
              simp only [f, Finset.sum_mul]
              simp only [Finset.mul_sum]
      _ = ∑ _y ∈ B, (2 : ℤ) ^ n := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl ?_
              intro y hy
              rw [Finset.sum_comm]
              simp [correlation, hy]
      _ = (B.card : ℤ) * 2 ^ n := by simp
  have hle :
      (A.card : ℤ) * (B.card : ℤ) * (B.card : ℤ) ≤
        (2 : ℤ) ^ n * (B.card : ℤ) := by
    calc
      (A.card : ℤ) * (B.card : ℤ) * (B.card : ℤ) =
          ∑ _x ∈ A, (B.card : ℤ) * (B.card : ℤ) := by
            simp [mul_assoc]
      _ = ∑ x ∈ A, f x * f x := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            rw [hf x hx]
      _ ≤ ∑ x : Chunk n, f x * f x := by
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ A)
              (fun x _ _ => mul_self_nonneg (f x))
      _ = (2 : ℤ) ^ n * (B.card : ℤ) := by
            rw [parseval, mul_comm]
  have hn :
      A.card * B.card * B.card ≤ 2 ^ n * B.card := by
    exact_mod_cast hle
  by_contra! h
  exact (not_lt_of_ge hn)
    (Nat.mul_lt_mul_of_pos_right h (Nat.pos_of_ne_zero hb))

private lemma zmod2_cases (s : ZMod 2) : s = 0 ∨ s = 1 := by
  have htwo : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
  exact htwo s

/-- Embedding of a chunk into the `𝔽₂`-vector space `Fin n → ZMod 2`. -/
def chunkVec {n : ℕ} (x : Chunk n) (i : Fin n) : ZMod 2 :=
  if x i then 1 else 0

/-- The standard `𝔽₂` dot product as a bilinear map. -/
def dotZ2 (n : ℕ) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun u v : Fin n → ZMod 2 => ∑ i, u i * v i)
    (fun a b c => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r a b => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _)
    (fun a b c => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun r a b => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)

private lemma dotZ2_apply (n : ℕ) (u v : Fin n → ZMod 2) :
    dotZ2 n u v = ∑ i, u i * v i := by
  first
    | rfl
    | simp [dotZ2]

private lemma chunkVec_bijective (n : ℕ) :
    Function.Bijective (chunkVec : Chunk n → Fin n → ZMod 2) := by
  constructor
  · intro x y h
    funext i
    have hi : chunkVec x i = chunkVec y i := congrFun h i
    revert hi
    show (if x i = true then (1 : ZMod 2) else 0) =
      (if y i = true then 1 else 0) → x i = y i
    cases hx : x i <;> cases hy : y i <;> decide
  · intro v
    refine ⟨fun i => v i == 1, ?_⟩
    funext i
    show (if (v i == 1) = true then (1 : ZMod 2) else 0) = v i
    rcases zmod2_cases (v i) with h | h <;> rw [h] <;> decide

private lemma exploit_false_iff {n : ℕ} (x y : Chunk n) :
    conjunctiveExploit x y = false ↔
      dotZ2 n (chunkVec x) (chunkVec y) = 0 := by
  have hs : (∑ i : Fin n, if x i && y i then (1 : ZMod 2) else 0) =
      dotZ2 n (chunkVec x) (chunkVec y) := by
    rw [dotZ2_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show (if (x i && y i) = true then (1 : ZMod 2) else 0) =
      (if x i = true then 1 else 0) * (if y i = true then 1 else 0)
    cases hx : x i <;> cases hy : y i <;> decide
  unfold conjunctiveExploit
  rw [hs]
  generalize dotZ2 n (chunkVec x) (chunkVec y) = s
  rcases zmod2_cases s with h | h <;> subst h <;> decide

open Classical in
private lemma span_card {n : ℕ} (U : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    (Finset.univ.filter fun x : Chunk n => chunkVec x ∈ U).card =
      2 ^ Module.finrank (ZMod 2) U := by
  have e : {x : Chunk n // chunkVec x ∈ U} ≃ U :=
    (Equiv.ofBijective chunkVec (chunkVec_bijective n)).subtypeEquiv
      (fun _ => Iff.rfl)
  have h : Fintype.card U =
      Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) U := by
    first
      | exact Module.card_eq_pow_finrank
      | exact card_eq_pow_finrank
  rw [ZMod.card] at h
  have hc : Fintype.card {x : Chunk n // chunkVec x ∈ U} = Fintype.card U :=
    Fintype.card_congr e
  rw [← h, ← hc]
  convert (Fintype.card_subtype (fun x : Chunk n => chunkVec x ∈ U)).symm

/-- Clause 2: for an orthogonal rectangle `A × B`,
`dim span A + dim span B ≤ n` over `𝔽₂`. -/
theorem rectangle_span_bound {n : ℕ} (A B : Finset (Chunk n))
    (horth : ∀ x ∈ A, ∀ y ∈ B, conjunctiveExploit x y = false) :
    Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (chunkVec '' (A : Set (Chunk n)))) +
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (chunkVec '' (B : Set (Chunk n)))) ≤ n := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
      V = Submodule.span (ZMod 2) (chunkVec '' (A : Set (Chunk n))) :=
    ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2),
      W = Submodule.span (ZMod 2) (chunkVec '' (B : Set (Chunk n))) :=
    ⟨_, rfl⟩
  rw [← hV, ← hW]
  have h1 : ∀ x ∈ A, W ≤ LinearMap.ker (dotZ2 n (chunkVec x)) := by
    intro x hx
    rw [hW, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact (exploit_false_iff x y).mp (horth x hx y (Finset.mem_coe.mp hy))
  have hVW : ∀ v ∈ V, ∀ w ∈ W, dotZ2 n v w = 0 := by
    intro v hv w hw
    have hle : V ≤ LinearMap.ker ((dotZ2 n).flip w) := by
      rw [hV, Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
      exact LinearMap.mem_ker.mp (h1 x (Finset.mem_coe.mp hx) hw)
    have h := hle hv
    rwa [LinearMap.mem_ker, LinearMap.flip_apply] at h
  let A' := Finset.univ.filter fun x : Chunk n => chunkVec x ∈ V
  let B' := Finset.univ.filter fun y : Chunk n => chunkVec y ∈ W
  have hr : A'.card * B'.card ≤ 2 ^ n :=
    rectangle_bound A' B' (fun x hx y hy =>
      (exploit_false_iff x y).mpr
        (hVW _ (Finset.mem_filter.mp hx).2 _ (Finset.mem_filter.mp hy).2))
  have hA : A'.card = 2 ^ Module.finrank (ZMod 2) V := by
    convert span_card V
  have hB : B'.card = 2 ^ Module.finrank (ZMod 2) W := by
    convert span_card W
  rw [hA, hB, ← pow_add] at hr
  by_contra hc
  push_neg at hc
  have h2 : 2 ^ (n + 1) ≤
      2 ^ (Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) W) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ] at h2
  have h0 : 0 < 2 ^ n := by positivity
  linarith

/-- Clause 2 for every sound gate: each provenance class `A_t × B_t`
satisfies `dim span A_t + dim span B_t ≤ n`. -/
theorem zero_bypass_span_ceiling (n M : ℕ)
    (tag : Chunk n → Fin M) (gate : Fin M → Chunk n → Bool)
    (hsound : IsZeroBypassSound tag gate) (t : Fin M) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (chunkVec ''
        ((Finset.univ.filter fun x : Chunk n => tag x = t :
          Finset (Chunk n)) : Set (Chunk n)))) +
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (chunkVec ''
        ((Finset.univ.filter fun y : Chunk n => gate t y = true :
          Finset (Chunk n)) : Set (Chunk n)))) ≤ n := by
  refine rectangle_span_bound _ _ ?_
  intro x hx y hy
  have ht : tag x = t := (Finset.mem_filter.mp hx).2
  have hg : gate t y = true := (Finset.mem_filter.mp hy).2
  cases he : conjunctiveExploit x y with
  | false => rfl
  | true =>
      have hbad := hsound x y he
      rw [ht, hg] at hbad
      contradiction

theorem totalBenignPairs_eq (n : ℕ) (hn : 1 ≤ n) :
    totalBenignPairs n = 2 ^ (2 * n - 1) + 2 ^ (n - 1) := by
  have h := column_count (n := n) Finset.univ (Finset.mem_univ _)
    (fun p => conjunctiveExploit p.1 p.2 = false)
    (by intro x y; simp)
  rw [Finset.card_univ, chunk_card] at h
  change 2 * totalBenignPairs n = (2 ^ n + 1) * 2 ^ n at h
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [h, mul_add, ← pow_succ', ← pow_succ',
    show 2 * n - 1 + 1 = 2 * n by omega,
    show n - 1 + 1 = n by omega,
    two_mul n, pow_add]
  ring

theorem zero_bypass_provenance_ceiling (n M : ℕ)
    (tag : Chunk n → Fin M) (gate : Fin M → Chunk n → Bool)
    (hsound : IsZeroBypassSound tag gate) :
    allowedPairCount tag gate ≤ M * 2 ^ n := by
  let S := Finset.univ.filter fun p : Chunk n × Chunk n =>
    gate (tag p.1) p.2 = true
  let A : Fin M → Finset (Chunk n) :=
    fun t => Finset.univ.filter fun x => tag x = t
  let B : Fin M → Finset (Chunk n) :=
    fun t => Finset.univ.filter fun y => gate t y = true
  have hs (t : Fin M) :
      (S.filter fun p => tag p.1 = t) =
        Finset.product (A t) (B t) := by
    ext ⟨x, y⟩
    by_cases ht : tag x = t <;> simp [S, A, B, ht]
  have hr (t : Fin M) : (A t).card * (B t).card ≤ 2 ^ n := by
    refine rectangle_bound (A t) (B t) ?_
    intro x hx y hy
    have ht : tag x = t := (Finset.mem_filter.mp hx).2
    have hg : gate t y = true := (Finset.mem_filter.mp hy).2
    cases he : conjunctiveExploit x y with
    | false => rfl
    | true =>
        have hbad := hsound x y he
        rw [ht, hg] at hbad
        contradiction
  calc
    allowedPairCount tag gate =
        ∑ p ∈ S, ∑ t : Fin M,
          if tag p.1 = t then (1 : ℕ) else 0 := by
            simp [S, allowedPairCount]
    _ = ∑ t : Fin M, (A t).card * (B t).card := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro t _
            rw [← Finset.sum_filter, hs t]
            simp [Finset.card_product]
    _ ≤ ∑ _t : Fin M, 2 ^ n := by
            exact Finset.sum_le_sum (fun t _ => hr t)
    _ = M * 2 ^ n := by simp

private def encodeBits : (k : ℕ) → Chunk k → ℕ
  | 0, _ => 0
  | k + 1, x =>
      2 * encodeBits k (fun i => x i.succ) +
        (if x 0 then 1 else 0)

private def decodeBits : (k : ℕ) → ℕ → Chunk k
  | 0, _ => Fin.elim0
  | k + 1, t => fun i =>
      Fin.cases (motive := fun _ => Bool)
        (t % 2 == 1) (decodeBits k (t / 2)) i

private lemma codec (k : ℕ) (x : Chunk k) :
    encodeBits k x < 2 ^ k ∧
      decodeBits k (encodeBits k x) = x := by
  induction k with
  | zero =>
      constructor
      · simp [encodeBits]
      · funext i
        exact Fin.elim0 i
  | succ k ih =>
      let a : Chunk k := fun j => x j.succ
      obtain ⟨hb, hd⟩ := ih a
      let t := 2 * encodeBits k a + (if x 0 then 1 else 0)
      have ht : t / 2 = encodeBits k a := by
        dsimp only [t]
        split <;> omega
      have hu : t % 2 = (if x 0 then 1 else 0) := by
        dsimp only [t]
        split <;> omega
      have hl : (t % 2 == 1) = x 0 := by
        rw [hu]
        cases x 0 <;> rfl
      change t < 2 ^ (k + 1) ∧ decodeBits (k + 1) t = x
      constructor
      · rw [pow_succ]
        dsimp only [t]
        split <;> omega
      · funext i
        refine Fin.cases ?_ ?_ i
        · simpa only [decodeBits, Fin.cases_zero] using hl
        · intro j
          simpa only [decodeBits, Fin.cases_succ, ht] using
            congrFun hd j

theorem subspace_provenance_sharp_achievability (n k : ℕ)
    (hn : 1 ≤ n) (hk : k ≤ n) :
    ∃ (tag : Chunk n → Fin (2 ^ k)) (gate : Fin (2 ^ k) → Chunk n → Bool),
      IsZeroBypassSound tag gate ∧
      allowedPairCount tag gate = (2 ^ k + 1) * 2 ^ (n - 1) := by
  let cut : Chunk n → Chunk k :=
    fun x i => x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  let pad : Chunk k → Chunk n :=
    fun a i => if hi : i.val < k then a ⟨i.val, hi⟩ else false
  have hleft : Function.LeftInverse cut pad := by
    intro a
    funext i
    simp [cut, pad, i.isLt]
  let B : Finset (Chunk n) := Finset.univ.image pad
  have hB : B.card = 2 ^ k := by
    unfold B
    rw [Finset.card_image_of_injective _ hleft.injective,
      Finset.card_univ, chunk_card]
  have hz : (fun _ => false) ∈ B := by
    refine Finset.mem_image.mpr
      ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : i.val < k <;> simp [pad, hi]
  have hrestrict (x y : Chunk n) (hy : y ∈ B) :
      conjunctiveExploit (pad (cut x)) y =
        conjunctiveExploit x y := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    unfold conjunctiveExploit
    apply congrArg (fun s : ZMod 2 => s == 1)
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : i.val < k <;> simp [pad, cut, hi]
  let tag : Chunk n → Fin (2 ^ k) :=
    fun x => ⟨encodeBits k (cut x), (codec k (cut x)).1⟩
  let gate : Fin (2 ^ k) → Chunk n → Bool :=
    fun t y => decide (y ∈ B ∧
      conjunctiveExploit (pad (decodeBits k t.val)) y = false)
  have hg (x y : Chunk n) :
      gate (tag x) y = true ↔
        y ∈ B ∧ conjunctiveExploit x y = false := by
    change decide (y ∈ B ∧
      conjunctiveExploit
        (pad (decodeBits k (encodeBits k (cut x)))) y = false) =
          true ↔ _
    rw [decide_eq_true_eq, (codec k (cut x)).2]
    by_cases hy : y ∈ B
    · rw [hrestrict x y hy]
    · simp [hy]
  refine ⟨tag, gate, ?_, ?_⟩
  · intro x y he
    cases h : gate (tag x) y with
    | false => rfl
    | true =>
        have hf := ((hg x y).mp h).2
        rw [he] at hf
        contradiction
  · have hc := column_count B hz
      (fun p => gate (tag p.1) p.2 = true) hg
    rw [hB] at hc
    change 2 * allowedPairCount tag gate =
      (2 ^ k + 1) * 2 ^ n at hc
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    rw [hc, mul_left_comm (2 : ℕ) (2 ^ k + 1),
      ← pow_succ', show n - 1 + 1 = n by omega]

end AICyberGuardrail
