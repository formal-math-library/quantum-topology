/-
The flat unit circle as the zero-framed unknot.
-/
import Canon.Homfly.ClosedSkein
import Canon.Lemmas.Homfly.PlaneCircle
import Canon.Lemmas.Homfly.PlaneValue.OfFramedLink
import Canon.Lemmas.Links2.Proofs.FramedLink.RoundCircles

/-!
# The flat unit circle is the zero-framed unknot

The proofs use the unit circle of the plane with the vertical field, `Homfly.PlaneCircle.circle`,
as a framed link over the plane.  It is isotopic to the zero-framed unlink with one component.

## Main definitions

* `Published2.Links.Homfly.unitCircle`: the same circle as a framed link of three-space, in the
  parameter of period `2π`.

## Main results

* `Published2.Links.Homfly.mk_planeCircle_eq_zeroFramedUnlink`: the isotopy classes over the plane
  are the same.
* `Published2.Links.Homfly.isZeroFramedUnlink_unitCircle`: the circle is a zero-framed unknot.
* `Published2.Links.Homfly.points_planeCircle`: its framed points are the trivial circle of the
  relations of the skein.
-/

noncomputable section

namespace Published2.Links.Homfly

open Set _root_.Homfly Published2.FramedUnlink

/-- The vertical vector is nowhere tangent to the unit circle of the plane. -/
theorem vertical_ne_smul_deriv_unknot (i : Fin 1) (t a : ℝ) :
    EuclideanSpace.single 2 (1 : ℝ) ≠ a • deriv (Knot.unknot i) t := fun h => by
  rw [show deriv (Knot.unknot i) t = _ from (Knot.hasDerivAt_unknotCurve t).deriv] at h
  simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h

/-- The unit circle of the plane with the vertical field, as a framed link of three-space in the
parameter of period `2π`. -/
def unitCircle : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.FramedLink.blackboard Knot.unknot (EuclideanSpace.single 2 1) vertical_ne_smul_deriv_unknot

/-- The unit circle of the plane with the vertical field is a zero-framed unknot. -/
theorem isZeroFramedUnlink_unitCircle : IsZeroFramedUnlink unitCircle :=
  FramedUnlink.isZeroFramedUnlink_of_circles (c := fun _ => 0) (R := fun _ => 1) (z := 0)
    (fun _ => one_pos) (fun _ _ _ _ _ _ => Subsingleton.elim _ _)
    (fun _ t => by simp [unitCircle, Knot.unknot, Knot.unknotCurve]) fun _ _ => rfl

/-- The circle of the proofs is the unit circle, run through with period `1`. -/
theorem framedCurvesOf_unitCircle : framedCurvesOf unitCircle = PlaneCircle.circle := by
  have h : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = vertical := by
    ext k
    fin_cases k <;> simp [vertical]
  simp only [framedCurvesOf, unitCircle, PlaneCircle.circle, ← h]
  congr 3
  exact funext fun i => i.elim0

/-- **The flat unit circle of the proofs is isotopic to the zero-framed unlink with one
component**, as a framed link over the plane. -/
theorem mk_planeCircle_eq_zeroFramedUnlink :
    Quot.mk (FramedCurves.Isotopic (IsSurfaceTangle univ ∅ ∅))
        ⟨PlaneCircle.circle, PlaneCircle.isSurfaceTangle_circle⟩ =
      Quot.mk _ (ofFramedLink (zeroFramedUnlink 1)) := by
  rw [← mk_ofFramedLink_eq_of_isotopicB isZeroFramedUnlink_unitCircle]
  exact congrArg (Quot.mk _) (Subtype.ext framedCurvesOf_unitCircle.symm)

/-- The framed points of the circle of the proofs are the trivial circle in the relations of the
skein. -/
theorem points_planeCircle : PlaneCircle.circle.points = trivialCircle :=
  PlaneCircle.points_circle

end Published2.Links.Homfly
