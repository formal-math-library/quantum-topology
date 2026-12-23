import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Restriction

/-!
# The image of the field by a glued structure

The structure of glued fields takes `T` to the glued field, so from `M` its reading is the
homotopy at the phase of the point and from `N` it is the change of frame of that.  Hence on a
level of the exterior the lifts to spinors needed along circles are those of the maps the fields
are glued from.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.read_J_gluedFields_lower`,
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.read_J_gluedFields_upper`.
-/

open Set FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite.SpinC _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [T1Space M]
  {D : TraceModel X M N} {P : Finset (ℝ × M)} (F : D.JoinData (P : Set (ℝ × M)))
  (hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q))

open Classical in
/-- **The image of `T` read from `M`.** -/
theorem read_J_gluedFields_lower {x : X} (hl : x ∈ D.lower.domain)
    (hx : x ∉ (gluedFields F hP).points) :
    D.lower.read x ((pairOfFields oX g (gluedFields F hP)).J x (D.T x)) =
      if x ∈ D.upper.domain then F.joining (D.phase x) (D.lower.base x)
      else F.lowerMap (D.lower.base x) := by
  rw [show D.T x = (gluedFields F hP).fst x from rfl, pairOfFields_J_fst hx]
  exact read_glue_lower F hl

/-- **The image of `T` read from `N`.** -/
theorem read_J_gluedFields_upper {x : X} (hu : x ∈ D.upper.domain)
    (h : x ∈ D.lower.domain → D.phase x = 1) (hx : x ∉ (gluedFields F hP).points) :
    D.upper.read x ((pairOfFields oX g (gluedFields F hP)).J x (D.T x)) =
      F.upperMap (D.upper.base x) := by
  rw [show D.T x = (gluedFields F hP).fst x from rfl, pairOfFields_J_fst hx]
  exact read_glue_upper F hu h

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

end
