/-
The action of tuples of series on tuples of series.
-/
import Canon.Lemmas.KashiwaraVergne.Cosimplicial

/-!
# Brackets and conjugation of tangential derivations

A tangential derivation is given by a tuple.  The commutator of two derivations has the tuple
`bracketTuple`, and conjugation by `exp u` the tuple `adTuple u`.
-/

noncomputable section

namespace GoldmanTuraev

open KV

variable {K : Type*} [Field K] {n : ℕ}

/-- The bracket `KV.tbr u w` of tuples, linearly in `w`. -/
def bracketTuple (u : Fin n → Ass K (Fin n)) :
    (Fin n → Ass K (Fin n)) →ₗ[K] Fin n → Ass K (Fin n) where
  toFun := tbr u
  map_add' w w' := funext fun k => by
    have : tupleDer (w + w') = tupleDer w + tupleDer w' := by
      simp only [tupleDer, ← Ass.der_add]
      congr 1
      funext i
      simp only [Pi.add_apply]
      rw [mul_add, add_mul]; abel
    simp only [tbr, Pi.add_apply, this, LinearMap.add_apply, map_add, mul_add, add_mul]
    abel
  map_smul' c w := funext fun k => by
    have : tupleDer (c • w) = c • tupleDer w := by
      simp only [tupleDer, ← Ass.der_smul]
      congr 1
      funext i
      simp [smul_sub]
    simp [tbr, Pi.smul_apply, this, smul_sub, smul_add]

theorem bracketTuple_apply (u w : Fin n → Ass K (Fin n)) : bracketTuple u w = tbr u w :=
  rfl

/-- The tuple of `exp u ∘ w ∘ exp (-u)`: the sum of the iterated brackets over factorials. -/
def adTuple (u w : Fin n → Ass K (Fin n)) : Fin n → Ass K (Fin n) :=
  fun k => Ass.sum fun m => (m.factorial : K)⁻¹ • (bracketTuple u ^ m) w k

end GoldmanTuraev

end
