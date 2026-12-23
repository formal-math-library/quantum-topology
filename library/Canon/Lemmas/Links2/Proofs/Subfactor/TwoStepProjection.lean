import Canon.Bridge.Proofs.Subfactor.FiniteDepth.DoubleTunnel
import Canon.Published2.JonesProjection.MultiStep

/-!
# The Jones projection of a double step of a tunnel

The algebras `S a ⊇ S (a + 1) ⊇ S (a + 2) ⊇ ⋯` of a tunnel are a tower read downwards. Leaving out
every other one gives a tunnel again, whose Jones projections the proofs write as words in the given
ones. These are the official Jones projections over two steps.

## Main results

* `Published2.Links.Subfactor.stepTwoProj_eq_multiStepJonesProjection`
-/

open Canon Canon.Subfactor.PopaClassification

namespace Published2.Links.Subfactor

/-- **The Jones projection of a double step.** In a tunnel of index `d ^ 2` the proofs' projection
below the level `a` is the official Jones projection over two steps at the bottom of the tower
`S (a + 4) ⊆ S (a + 3) ⊆ S (a + 2) ⊆ S (a + 1) ⊆ S a`, whose first three Jones projections are
`e (a + 2)`, `e (a + 1)` and `e a`. -/
theorem stepTwoProj_eq_multiStepJonesProjection {M : Type*} [CStarAlgebra M]
    [FiniteVonNeumannAlgebra M] [IIOneFactor M] {S : ℕ → Subfactor M}
    {e : ℕ → M} {lam : ℝ} (h : IsTunnel S e lam) {d : ℂ} (hd : d ^ 2 = (lam : ℂ)⁻¹) (a : ℕ) :
    stepTwoProj e lam a = multiStepJonesProjection d (fun j => e (a + 3 - j)) 0 2 := by
  have hw : multiStepJonesProjection d (fun j => e (a + 3 - j)) 0 2 =
      d ^ 2 • (e (a + 1) * e (a + 2) * (e a * e (a + 1))) := by
    simp [multiStepJonesProjection, List.range_succ]
  rw [hw, hd, stepTwoProj, mul_assoc _ (e a), ← h.proj_comm_add_two a]
  simp only [mul_assoc]

end Published2.Links.Subfactor
