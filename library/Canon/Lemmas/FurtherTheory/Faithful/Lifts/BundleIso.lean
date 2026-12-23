/-
Isomorphisms of prequantum line bundles with their connections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFrame
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.ParallelMap

/-!
# Isomorphisms of prequantum line bundles

Two prequantum line bundles over the moduli space have the same curvature.

## Main definition

* `FurtherTheory.Faithful.BundleIso`: an isomorphism of two prequantum line bundles with their
  connections over a map of the moduli space; for one bundle these are the lifts
  `QuantumRep.SUn.QuantumModuli.BundleLift`.

## Main results

* `FurtherTheory.Faithful.isCircleConnection_of_charted`,
  `FurtherTheory.Faithful.hasCurvatureForm_of_charted`: the second bundle over the smooth structure
  and with the curvature of the first.
-/

open FlatConnection QuantumRep.SUn
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- An isomorphism of two prequantum line bundles over the moduli space, the points below being
related by `R`: a homeomorphism of the circle bundles that commutes with the rotations and, over the
irreducible locus, is smooth with a smooth inverse and takes one connection to the other. -/
structure BundleIso (Q Q' : QuantumModuli g n d)
    (R : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d → Prop) where
  /-- The isomorphism of the circle bundles over the whole moduli space. -/
  toHomeomorph : Q.Total ≃ₜ Q'.Total
  map_smul : ∀ (c : Circle) p, toHomeomorph (c • p) = c • toHomeomorph p
  rel_proj : ∀ p, R (Q.proj p) (Q'.proj (toHomeomorph p))
  /-- Its restriction over the irreducible locus. -/
  restrict : IrrTotal Q ≃ IrrTotal Q'
  restrict_apply : ∀ p, (restrict p).1 = toHomeomorph p.1
  contMDiff_restrict : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) ∞ restrict
  contMDiff_restrict_symm :
    ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) ∞ restrict.symm
  map_θ : ∀ (p : IrrTotal Q) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
    Q'.θ (restrict p) (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n + 1)) restrict p v) =
      Q.θ p v

/-- An isomorphism of a prequantum line bundle with itself is a lift. -/
def BundleIso.toBundleLift {Q : QuantumModuli g n d}
    {R : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d → Prop} (Ψ : BundleIso Q Q R) :
    Q.BundleLift R :=
  { Ψ with }

attribute [local instance] irrAction

variable (Q Q' : QuantumModuli g n d)

/-- Two prequantum line bundles have one smooth structure below. -/
theorem charted_eq_charted : Q'.charted = Q.charted :=
  Q'.charted_eq.trans Q.charted_eq.symm

/-- The second bundle over the smooth structure of the first. -/
theorem isCircleConnection_of_charted : letI := Q.charted
    IsCircleConnection (F := EuclideanSpace ℝ (Fin (moduliDim g n + 1)))
      (E := EuclideanSpace ℝ (Fin (moduliDim g n)))
      (fun (t : ℝ) (p : IrrTotal Q') => Circle.exp t • p) Q'.projIrr Q'.θ := by
  rw [← charted_eq_charted Q Q']
  exact isCircleConnection Q'.toPrequantumModuli

/-- The second bundle has the curvature of the first. -/
theorem hasCurvatureForm_of_charted : letI := Q.charted
    HasCurvatureForm (𝓡 (moduliDim g n + 1)) Q'.θ fun p v w => Q.form (Q'.projIrr p)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q'.projIrr p v)
      (mfderiv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q'.projIrr p w) := by
  have h : Q.form = Q'.form := by
    funext m v w
    exact (Q.symplecticForm_apply m v w).trans (Q'.symplecticForm_apply m v w).symm
  rw [h, ← charted_eq_charted Q Q']
  exact Q'.curvature

end FurtherTheory.Faithful

end
