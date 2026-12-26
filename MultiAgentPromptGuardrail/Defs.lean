module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open scoped BigOperators

namespace AICyberGuardrail

/-- An `n`-bit context chunk arriving at one stage of a two-stage RAG / multi-agent AI pipeline. -/
abbrev Chunk (n : ℕ) := Fin n → Bool

/-- Split-payload conjunctive exploit over `𝔽_2^n`: composed execution triggers iff inner product mod `2` equals `1`. -/
def conjunctiveExploit {n : ℕ} (x y : Chunk n) : Bool :=
  (∑ i : Fin n, if x i && y i then (1 : ZMod 2) else 0) == 1

/-- An `M`-state runtime provenance monitor `(tag, gate)` is zero-bypass sound if no exploit pair `(x, y)` is permitted. -/
def IsZeroBypassSound {n M : ℕ}
    (tag : Chunk n → Fin M) (gate : Fin M → Chunk n → Bool) : Prop :=
  ∀ x y : Chunk n, conjunctiveExploit x y = true → gate (tag x) y = false

/-- Number of input pairs `(x, y)` permitted by the provenance monitor `(tag, gate)`. -/
def allowedPairCount {n M : ℕ}
    (tag : Chunk n → Fin M) (gate : Fin M → Chunk n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Chunk n × Chunk n => gate (tag p.1) p.2 = true).card

/-- Total number of benign (non-exploit) input pairs `(x, y)` in `Chunk n × Chunk n`. -/
def totalBenignPairs (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Chunk n × Chunk n => conjunctiveExploit p.1 p.2 = false).card

end AICyberGuardrail
