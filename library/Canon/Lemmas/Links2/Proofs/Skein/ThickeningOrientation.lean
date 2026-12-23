/-
The orientation of a thickened surface of the proofs and that of the library.
-/
import Canon.Lemmas.Links2.Proofs.ManifoldOrientation.Port
import Canon.Lemmas.Port.Manifold.ThickenedOrientation
import Canon.Skein.Algebra

/-!
# The orientation of a thickened surface

The proofs thicken an oriented manifold `F` to `F × (0, 1)`, the library thickens it to `F × ℝ`.
Both orient the thickening by `F` followed by the upward direction, so the first thickening is an
open subset of the second with the restricted orientation.

## Main statements

* `Published2.Links.Skein.thickeningOrientation_orient`: the orientations agree at every point.
* `Published2.Links.Skein.preserves_thickeningOrientation`: the inclusion preserves orientation.
-/

open Module
open scoped Manifold ContDiff

namespace Published2.Links.Skein

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- At every point of `F × (0, 1)` the orientation of the proofs is that of the official orientation
of `F × ℝ`, for every orientation of `F`. -/
theorem thickeningOrientation_orient (o : Manifold.Orientation I F)
    (p : F × Port.openUnitInterval) :
    (Port.Skein.thickeningOrientation (PortOrientation.equiv I F o)).orient p =
      (Skein.thickenedOrientation o).toFun (p.1, (p.2 : ℝ)) := by
  refine Eq.trans ?_ (PortOrientation.prodOrientation_eq_prod (E := E) (F := ℝ) _ _)
  exact congrArg (Port.prodOrientation (E := E) (F := ℝ) (o.toFun p.1))
    (Port.Skein.heightOrientation_orient p.2)

/-- The inclusion of `F × (0, 1)` in `F × ℝ` preserves orientation, for the orientation of the
proofs on the first and the official one on the second. -/
theorem preserves_thickeningOrientation (o : Manifold.Orientation I F) :
    ((PortOrientation.equiv (I.prod 𝓘(ℝ)) (F × Port.openUnitInterval)).symm
      (Port.Skein.thickeningOrientation (PortOrientation.equiv I F o))).Preserves
        (Skein.thickenedOrientation o) (Prod.map id Subtype.val) := by
  refine (PortOrientation.isOrientationPreserving_equiv_iff _ _ _).1 ?_
  rw [Equiv.apply_symm_apply, Skein.thickenedOrientation, PortOrientation.equiv_prod]
  exact Port.IsOrientationPreserving.prodMap (Port.isOrientationPreserving_id _)
    (Port.ManifoldOrientation.isOrientationPreserving_restrict _ _) mdifferentiable_id
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)

end Published2.Links.Skein
