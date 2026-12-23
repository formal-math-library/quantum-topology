import Canon.Geometry.Hyperbolic.Lobachevsky
import Canon.Lemmas.Links2.Proofs.Hyperbolic.HermitianModel
import Canon.Lemmas.Links2.Proofs.Hyperbolic.IdealTetrahedron
import Canon.Published2.Hyperbolic.Hull

/-!
# Hyperbolic convex hulls

`UpperHalfSpace.hyperbolicHull` is the convex hull of finitely many points of hyperbolic 3-space
and of its sphere at infinity, which are given by their Hermitian matrices.  The official hull is
that of any set of such points.  For finitely many points the two hulls are the same, under the
identity of the coordinates of the two upper half-spaces.

* `image_hyperbolicHull`: the hulls agree.
-/

noncomputable section

open UpperHalfSpace (hermitianMatrix hyperbolicHull)
open Hyperbolic.UpperHalfSpace (toOther)
open Set

namespace Published2.Links.HyperbolicHull

/-- The point `(x, y, t)` of `ℝ³` as the point `(x + i y, t)`. -/
def toPair : UpperHalfSpace ≃ₜ Hyperbolic.UpperHalfSpace :=
  HalfSpace.point.trans toOther.symm.toHomeomorph

/-- The two Hermitian matrices of a point of hyperbolic space are the same. -/
theorem toHermitian_toPair (p : UpperHalfSpace) :
    HermitianModel.toHermitian (toPair p) = hermitianMatrix p := by
  rw [← HermitianModel.toHermitian_toOther, ← IdealTetrahedron.toHermitian_point]
  exact congrArg _ (toOther.apply_symm_apply _)

/-- The two Hermitian matrices of a point at infinity are the same. -/
theorem idealPointMatrix_eq : UpperHalfSpace.idealPointMatrix = Hyperbolic.idealPointMatrix := by
  funext v
  induction v using OnePoint.rec <;> rfl

/-- The hull `UpperHalfSpace.hyperbolicHull` of the Hermitian matrices of finitely many points of
hyperbolic 3-space and of its sphere at infinity is the hull `Published2.Hyperbolic.hull` of the
set of these points.  This holds for all finite families of points. -/
theorem image_hyperbolicHull {ι : Type*} [Fintype ι] (x : ι → UpperHalfSpace ⊕ OnePoint ℂ) :
    toPair '' hyperbolicHull
        (fun i => Sum.elim hermitianMatrix UpperHalfSpace.idealPointMatrix (x i)) =
      Hyperbolic.hull (range fun i => Sum.map toPair id (x i)) := by
  have hx : ∀ i, Sum.elim HermitianModel.toHermitian Hyperbolic.idealPointMatrix
      (Sum.map toPair id (x i)) = Sum.elim hermitianMatrix UpperHalfSpace.idealPointMatrix (x i) :=
    fun i => by
      rcases x i with p | v
      exacts [toHermitian_toPair p, congrFun idealPointMatrix_eq.symm v]
  ext q
  obtain ⟨p, rfl⟩ := toPair.surjective q
  rw [toPair.injective.mem_set_image, Hyperbolic.hull, mem_ofPred_eq, toHermitian_toPair,
    ← range_comp, PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  simp only [Function.comp_apply, hx]
  exact ⟨fun ⟨c, hc, h⟩ => ⟨fun i => ⟨c i, hc i⟩, h.symm⟩,
    fun ⟨c, h⟩ => ⟨fun i => c i, fun i => (c i).2, h.symm⟩⟩

end Published2.Links.HyperbolicHull

end
