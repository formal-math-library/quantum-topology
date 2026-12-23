/-
The classes of circles which run along closed curves in the standard surfaces.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Windings
import Canon.Lemmas.FiniteTypeFoundations.Topology.LinkingTransport

/-!
# Circles along closed curves in the standard surfaces

A closed curve in `F_g`, run once, is a map of the circle, whose class is that of the curve.  Run
backwards it has the opposite class, which for a meridian or a parallel is another class.

## Main results

* `FurtherTheory.ColourCurve.exists_circle`: a closed curve as a map of the circle.
* `FurtherTheory.ColourCurve.circle_class`, `reversed_circle_class`: the classes.
-/

open FiniteTypeFoundations Windings HandleTwist

noncomputable section

namespace FurtherTheory.ColourCurve

variable {g : ℕ} {γ : ℝ → Space}

/-- A closed curve in the surface is a map of the circle. -/
theorem exists_circle (hc : Continuous γ) (hmem : ∀ t, γ t ∈ standardSurface g)
    (hp : Function.Periodic γ (2 * Real.pi)) :
    ∃ y : C(Circle, standardSurface g), ∀ t, (y (Circle.exp t) : Space) = γ t := by
  have hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isAddQuotientCoveringMap_exp.toIsQuotientMap
  let u : C(ℝ, standardSurface g) := ⟨fun t => ⟨γ t, hmem t⟩, by fun_prop⟩
  have h : Function.FactorsThrough u Circle.exp := fun s t e => by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 e
    exact Subtype.ext (hp.int_mul m t)
  exact ⟨hq.lift u h, fun t => congrArg Subtype.val (DFunLike.congr_fun (hq.lift_comp u h) t)⟩

variable {hc : Continuous γ} {hmem : ∀ t, γ t ∈ standardSurface g} {hp : γ (2 * Real.pi) = γ 0}

/-- The class of a circle which runs along a closed curve. -/
theorem circle_class (y : C(Circle, standardSurface g))
    (h : ∀ t, (y (Circle.exp t) : Space) = γ t) :
    firstHomologyMap y (loopClassInt (Circle.loop 0 1)) = loopHomology γ hc hmem hp := by
  refine firstHomologyMap_loopClassInt_of_forall y fun t => Subtype.ext ?_
  refine (h _).trans (congrArg γ ?_)
  push_cast
  ring

/-- The class of a circle which runs backwards along a closed curve. -/
theorem reversed_circle_class (y : C(Circle, standardSurface g))
    (h : ∀ t, (y (Circle.exp t) : Space) = γ (-t)) :
    firstHomologyMap y (loopClassInt (Circle.loop 0 1)) = -loopHomology γ hc hmem hp := by
  let v : C(Circle, Circle) := ⟨fun z => z⁻¹, continuous_inv⟩
  have hv : firstHomologyMap v (loopClassInt (Circle.loop 0 1)) =
      -loopClassInt (Circle.loop 0 1) := by
    rw [← neg_one_zsmul, ← loopClassInt_circleLoop]
    refine firstHomologyMap_loopClassInt_of_forall v fun s => ?_
    show (Circle.exp _)⁻¹ = Circle.exp _
    rw [← Circle.exp_neg]
    congr 1
    push_cast
    ring
  have h1 := circle_class (hc := hc) (hmem := hmem) (hp := hp) (y.comp v) fun t => by
    show (y (Circle.exp t)⁻¹ : Space) = γ t
    rw [← Circle.exp_neg, h, neg_neg]
  have h2 : firstHomologyMap (y.comp v) (loopClassInt (Circle.loop 0 1)) =
      firstHomologyMap y (firstHomologyMap v (loopClassInt (Circle.loop 0 1))) :=
    SingularHomology.integralH1.map_comp_apply y v _
  rw [← h1, h2, hv, map_neg, neg_neg]

/-- The class of a meridian is not its own opposite. -/
theorem meridianClass_ne_neg (i : Fin g) : meridianClass i ≠ -meridianClass i := fun h => by
  have := congrArg (winding (angleMap i)) h
  rw [map_neg, core_meridianClass, if_pos rfl] at this
  norm_num at this

end FurtherTheory.ColourCurve

end
