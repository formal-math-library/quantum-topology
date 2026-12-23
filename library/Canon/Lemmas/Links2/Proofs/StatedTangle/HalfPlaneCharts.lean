/-
Embedded half-planes at the boundary of a surface.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Skein.StatedInsertion

/-!
# Embedded half-planes at the boundary of a surface

The relations of stated skein algebras are pictures in the thickened half-plane, carried to a
surface by a chart at a boundary point.  In the proofs such a chart is an open embedding of the
half-plane; in the official relations it only has to be injective on a half-disc.  It becomes an
open embedding when the half-plane is first compressed into this half-disc.

## Main results

* `Published2.Links.StatedTangle.isPositiveHalfPlaneChart_comp_halfDiscCompress`.
-/

open Canon Canon.Skein Skein
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {ψ : EuclideanHalfSpace 2 → F}

/-- The origin of the half-plane. -/
theorem halfPlanePoint_zero : halfPlanePoint 0 = 0 :=
  Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [halfPlanePoint] <;> rfl)

/-- The standard frame is positive for the orientation of the half-plane. -/
theorem isPositiveFrame_halfPlaneOrientation (p : EuclideanHalfSpace 2) :
    IsPositiveFrame (halfPlaneOrientation.toFun p) fun i =>
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) := by
  show IsPositiveFrame (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
    (finCongr _) (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation) _
  rw [← Module.Basis.orientation_reindex]
  convert! isPositiveFrame_orientation_self _ using 1
  funext i
  simp

/-- **Compressed half-discs are embedded half-planes.** A chart at a boundary point that preserves
the orientation and is injective on the standard half-disc is a smooth open embedding of the
half-plane, with positive differentials, after the compression of the half-plane into the
half-disc. -/
theorem isPositiveHalfPlaneChart_comp_halfDiscCompress
    (h : IsOrientedHalfDisc (Manifold.Orientation.ofOther o) ψ) :
    IsPositiveHalfPlaneChart o (ψ ∘ halfDiscCompress) := by
  have h' := h.isMarkedEmbedding_comp_halfDiscCompress
  have hp : ∀ x, PreservesOrientation (differential (𝓡∂ 2) (𝓡∂ 2) (ψ ∘ halfDiscCompress)
      x).toLinearMap (halfPlaneOrientation.toFun x) (o.orient _) := fun x =>
    (Manifold.Orientation.preservesAt_iff_other _ _ _ x).1 (h'.preserves x)
  refine ⟨.of_continuous_injective_isOpenMap h'.contMDiff.continuous h'.injective
    (IsLocalDiffeomorph.isOpenMap (I := 𝓡∂ 2) (J := 𝓡∂ 2) (n := ∞) fun x =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary h'.contMDiff (hp x).bijective
        (.of_forall h'.boundary)), h'.contMDiff, fun x => ?_⟩
  exact ((hp x).2 _).1 (isPositiveFrame_halfPlaneOrientation x)

end Published2.Links.StatedTangle
