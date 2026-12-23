/-
The free modules on the isotopy classes of stated tangles.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ClassEquiv
import Canon.Lemmas.Skein.StatedAlgebra

/-!
# Free modules on stated tangles

The bijection of the isotopy classes of stated tangles, given by framed curves and by bands, extends
to the free modules on these classes.

## Main results

* `Published2.Links.StatedTangle.freeEquiv`: the linear bijection of the free modules.
-/

noncomputable section

open Canon Canon.Skein Skein
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) {R : Type*} [CommRing R]

variable (R) in
/-- The free modules on the isotopy classes of stated tangles. -/
def freeEquiv : TangleModule F R ≃ₗ[R] (StatedTangle.Class (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ →₀ R) :=
  (MonoidAlgebra.coeffLinearEquiv R).trans (Finsupp.domLCongr (classEquiv o))

variable {o} in
/-- The basis vector of a stated tangle goes to that of the bands which it represents. -/
theorem freeEquiv_freeClass {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F}
    (h : Represents α T) : freeEquiv o R (freeClass R α) = Finsupp.single (Quot.mk _ T) 1 := by
  rw [← (classEquiv_mk_eq_iff o).2 h]
  exact Finsupp.domLCongr_single (R := R) (classEquiv o) (TangleClass.mk α) (1 : R)

end Published2.Links.StatedTangle
