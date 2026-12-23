/-
Two values of the hat differential on the diagram of genus one of the product of sphere and circle.
-/
import Canon.Lemmas.FloerTheory.BoundaryGenerators.Witnesses.Values
import Canon.Lemmas.FloerTheory.HatBoundary.Link

/-!
# The hat differential on a diagram with two bigons

The diagram of `S² × S¹` of genus one has two crossings and two bigons, both from one crossing
to the other.  For the complex structure, with the basepoint in one bigon the other one makes the
differential carry the one generator to the other.  With the basepoint off both bigons, where the
diagram is admissible, the two bigons cancel and the differential is zero.

## Main results

* `FloerTheory.HatBoundary.exists_hatBoundaryMap_bigon`: a coefficient one.
* `FloerTheory.HatBoundary.exists_admissible_hatBoundaryMap_eq_zero`: the admissible diagram.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer FloerAnalysis FloerTheory.BoundaryGenerators

noncomputable section

namespace FloerTheory.HatBoundary

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The point of the bigon basepoint is the lower point of the sine wave. -/
theorem bigonBasepoint_eq_lowerPoint :
    SphereCircleFinger.bigonBasepoint = SineBigon.lowerPoint := by
  unfold SphereCircleFinger.bigonBasepoint SineBigon.lowerPoint
  rw [show -(π / 2) = 3 * π / 2 + -(2 * π) by ring, Circle.exp_add, Circle.exp_neg,
    Circle.exp_two_pi, inv_one, mul_one]

/-- On the meridian and the sine wave with the basepoint in the lower bigon. -/
theorem hatFloerDifferential_lowerPoint {a b : Fin 1 → Set AngleTorus}
    (ha : a = range ∘ TorusSlopes.flat) (hb : b = range ∘ SineBigon.wave 1) :
    ∃ x y : ↥(torus a ∩ torus b), x ≠ y ∧ (∀ u, u = x ∨ u = y) ∧
      hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => SineBigon.lowerPoint)
          (fun _ => SineBigon.lowerPoint) (complexStructurePath (SymmetricProductSpace AngleTorus 1))
          (Finsupp.single x 1) = Finsupp.single y 1 ∧
        hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => SineBigon.lowerPoint)
          (fun _ => SineBigon.lowerPoint) (complexStructurePath (SymmetricProductSpace AngleTorus 1))
          (Finsupp.single y 1) = 0 := by
  subst ha hb
  exact ⟨SineBigon.startGenerator, SineBigon.finishGenerator, SineBigon.upperGen_ne_lowerGen,
    SineBigon.eq_upperGen_or_eq_lowerGen, hatDifferential_lowerPoint.1,
    hatDifferential_lowerPoint.2⟩

/-- On the meridian and the sine wave with the basepoint off both bigons. -/
theorem hatFloerDifferential_outerPoint {a b : Fin 1 → Set AngleTorus}
    (ha : a = range ∘ TorusSlopes.flat) (hb : b = range ∘ SineBigon.wave 1)
    (x : ↥(torus a ∩ torus b)) :
    hatFloerDifferential SymmetricProductSpace.mk a b (fun _ : Fin 1 => SineBigon.outerPoint)
        (fun _ => SineBigon.outerPoint) (complexStructurePath (SymmetricProductSpace AngleTorus 1))
        (Finsupp.single x 1) = 0 := by
  subst ha hb
  have : Finite ↥(torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ SineBigon.wave 1)) :=
    SineBigon.diagram.finite_generator
  exact Finsupp.ext fun y => (levelCount_zero_eq _ _ _ _ x y).symm.trans
    (SineBigon.levelCount_eq_zero x y 0)

/-- **A coefficient one.**  On the diagram of `S² × S¹` with the basepoint in one of the bigons
there are two generators, and the differential carries one to the other and that one to zero. -/
theorem exists_hatBoundaryMap_bigon :
    ∃ (D : AnalyticDiagram SphereCircleModel.orientation) (x y : D.Generator),
      x ≠ y ∧ (∀ u, u = x ∨ u = y) ∧
      D.hatBoundaryMap (complexStructurePath D.SymProduct) (Finsupp.single x 1) =
          Finsupp.single y 1 ∧
        D.hatBoundaryMap (complexStructurePath D.SymProduct) (Finsupp.single y 1) = 0 := by
  have h := hatFloerDifferential_lowerPoint range_comp_lowerCurve range_comp_upperCurve
  rw [← bigonBasepoint_eq_lowerPoint] at h
  obtain ⟨x, y, hne, hall, hx, hy⟩ := h
  exact ⟨SphereCircleFinger.diagram SphereCircleFinger.inclusion_bigonBasepoint_mem, x, y, hne,
    hall, (LinearMap.congr_fun (hatBoundaryMap_eq_hatFloerDifferential _ _) _).trans hx,
    (LinearMap.congr_fun (hatBoundaryMap_eq_hatFloerDifferential _ _) _).trans hy⟩

/-- **The admissible diagram.**  With the basepoint off both bigons the diagram is admissible, it
has a generator, and the differential is zero: the two bigons cancel. -/
theorem exists_admissible_hatBoundaryMap_eq_zero :
    ∃ D : AnalyticDiagram SphereCircleModel.orientation, D.IsAdmissible ∧ Nonempty D.Generator ∧
      D.hatBoundaryMap (complexStructurePath D.SymProduct) = 0 := by
  refine ⟨SphereCircleFinger.diagram inclusion_outerPoint_mem, isAdmissible_diagram, ?_, ?_⟩
  · show Nonempty ↥(torus (range ∘ SphereCircleFinger.lowerCurve) ∩
      torus (range ∘ SphereCircleFinger.upperCurve))
    rw [range_comp_lowerCurve, range_comp_upperCurve]
    exact ⟨SineBigon.startGenerator⟩
  · refine (hatBoundaryMap_eq_hatFloerDifferential _ _).trans ?_
    exact Finsupp.lhom_ext' fun x => LinearMap.ext_ring
      (hatFloerDifferential_outerPoint range_comp_lowerCurve range_comp_upperCurve x)

end FloerTheory.HatBoundary
