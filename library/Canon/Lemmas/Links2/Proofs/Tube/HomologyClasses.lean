/-
Classes of meridians and longitudes of open solid tori.
-/
import Canon.Lemmas.Links2.Proofs.EulerStructure.Loops
import Canon.Lemmas.Links2.Proofs.Tube.OpenFamily
import Canon.Published2.SolidTori.Classes

/-!
# Classes of meridians and longitudes

The proofs take the meridians and longitudes of a family of open solid tori on the tori of radius
one about the cores.  Their homology classes are the official ones of the closed solid tori of
radius one, in the homology of the complement of the cores.

## Main results

* `Published2.Links.Tube.homologyEquiv_meridianClass`
* `Published2.Links.Tube.homologyEquiv_longitudeClass`
-/

open Metric
open Published2.Links.EulerStructure (homologyEquiv homologyEquiv_loopCycleClass)

namespace Published2.Links.Tube

variable {Z : Type} [TopologicalSpace Z] {ι : Type*} {τ : ι → Circle × ℂ → Z}

/-- The closed solid tori of radius one in a family of disjoint open solid tori are disjoint. -/
theorem isDisjointFamily_of_isEmbeddedTubeFamily (h : Canon.IsEmbeddedTubeFamily τ) :
    SolidTori.IsDisjointFamily fun i (p : Circle × closedBall (0 : ℂ) 1) => τ i (p.1, p.2) where
  isEmbedding i := (h.isOpenEmbedding i).isEmbedding.comp (.prodMap .id .subtypeVal)
  disjoint _ _ hij := (h.disjoint hij).mono (Set.range_comp_subset_range _ _)
    (Set.range_comp_subset_range _ _)

/-- The class of a loop that runs once around a closed curve is the class of the curve. -/
theorem homologyEquiv_loopCycleClass_eq_curveClass {x : Z} (p : Path x x) (c : C(Circle, Z))
    (hc : ∀ t, p t = c (Circle.exp (2 * Real.pi * t))) :
    homologyEquiv Z 1 (Canon.loopCycleClass p) = Homology.curveClass c := by
  obtain rfl : x = c 1 := by simpa using hc 0
  obtain rfl : p = FundamentalGroup.circleLoop c := Path.ext (funext hc)
  exact homologyEquiv_loopCycleClass _

/-- **The classes of the meridians agree.** -/
theorem homologyEquiv_meridianClass (h : Canon.IsEmbeddedTubeFamily τ) (i : ι) :
    homologyEquiv _ 1 (h.meridianClass i) =
      SolidTori.meridianClass (isDisjointFamily_of_isEmbeddedTubeFamily h) i := by
  refine (congrArg _ (Canon.singularHomologyMap_loopCycleClass _ _)).trans
    (homologyEquiv_loopCycleClass_eq_curveClass _ _ fun t => Subtype.ext ?_)
  refine (h.coe_torus_straightLoop_zero i t).trans ?_
  rw [AddCircle.toCircle_apply_mk, div_one]
  rfl

/-- **The classes of the longitudes agree.** -/
theorem homologyEquiv_longitudeClass (h : Canon.IsEmbeddedTubeFamily τ) (i : ι) :
    homologyEquiv _ 1 (h.longitudeClass i) =
      SolidTori.longitudeClass (isDisjointFamily_of_isEmbeddedTubeFamily h) i := by
  refine (congrArg _ (Canon.singularHomologyMap_loopCycleClass _ _)).trans
    (homologyEquiv_loopCycleClass_eq_curveClass _ _ fun t => Subtype.ext ?_)
  show τ i (AddCircle.toCircle
    ((((t : ℝ) * ((Pi.single 1 1 : Fin 2 → ℤ) 1 : ℤ) : ℝ)) : UnitAddCircle), (AddCircle.toCircle
    ((((t : ℝ) * ((Pi.single 1 1 : Fin 2 → ℤ) 0 : ℤ) : ℝ)) : UnitAddCircle) : ℂ)) =
      τ i (Circle.exp (2 * Real.pi * t), ((1 : Circle) : ℂ))
  simp [AddCircle.toCircle_apply_mk]

end Published2.Links.Tube
