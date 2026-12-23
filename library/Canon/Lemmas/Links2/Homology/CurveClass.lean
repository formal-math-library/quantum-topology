/-
The homology class of a closed curve, in every universe.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Links2.Homology.LoopClass

/-!
# Classes of closed curves

A closed curve in a space `X`, a continuous map from the unit circle to `X`, has a class in
`H₁(X; ℤ)`.

* `Published2.Homology.curveClass c`: the class of the closed curve `c`.
* `Published2.Homology.map_curveClass`: the class is natural.
* `Published2.Homology.curveClass_eq_of_homotopic`: homotopic closed curves have one class.
* `Published2.Homology.curveClass_eq_zero`: a null-homotopic closed curve has class zero.
* `Published2.Homology.zsmul_curveClass_eq_zero_iff`: a closed curve has a class of infinite order
  if some map of the space to the circle is the identity on it.
-/

universe u

open AlgebraicTopology FundamentalGroup

namespace Published2.Homology

section Class

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of a closed curve `c : S¹ → X` in the first integral homology of `X`: that of the
singular simplex `t ↦ c (exp (2πit))`, which runs once around the curve. -/
noncomputable def curveClass (c : C(Circle, X)) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
      (TopCat.of X) :=
  cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1
    ((circleLoop c).toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(_, _))))

/-- The class of a closed curve is that of any element of the fundamental group that represents
it. -/
theorem curveClass_eq_loopClass {c : C(Circle, X)} {x : X} {g : FundamentalGroup X x}
    (h : RepresentsLoop g c) : curveClass c =
      Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{u} ℤ)) ULift.moduleEquiv x
        (Additive.ofMul g) := by
  obtain ⟨q, hq⟩ := h
  rw [curveClass, cycleClass_ofSimplex_loop, ← hq]
  exact Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ q (Additive.ofMul g)

/-- A map carries the class of a closed curve to the class of the image curve. -/
theorem map_curveClass (f : C(X, Y)) (c : C(Circle, X)) :
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).map
      (TopCat.ofHom f)).hom (curveClass c) = curveClass (f.comp c) := by
  rw [curveClass_eq_loopClass (representsLoop_circleClass c), Hurewicz.loopClass_map,
    curveClass_eq_loopClass (representsLoop_circleClass (f.comp c))]
  rfl

/-- Homotopic closed curves have one class. -/
theorem curveClass_eq_of_homotopic {c c' : C(Circle, X)} (h : c.Homotopic c') :
    curveClass c = curveClass c' := by
  rw [curveClass_eq_loopClass (representsLoop_circleClass c),
    curveClass_eq_loopClass ((representsLoop_circleClass c).of_homotopic h)]

/-- A null-homotopic closed curve has class zero. -/
theorem curveClass_eq_zero {c : C(Circle, X)} (h : c.Nullhomotopic) : curveClass c = 0 := by
  rw [curveClass_eq_loopClass ((representsLoop_one_iff (x₀ := c 1)).2 ⟨⟨Path.refl _⟩, h⟩), ofMul_one,
    map_zero]

end Class

/-- If a map of the space to the circle is the identity on a closed curve, then the class of the
curve has infinite order. -/
theorem zsmul_curveClass_eq_zero_iff {X : Type} [TopologicalSpace X] {a : C(X, Circle)}
    {c : C(Circle, X)} (h : a.comp c = ContinuousMap.id Circle) (k : ℤ) :
    k • curveClass c = 0 ↔ k = 0 := by
  refine ⟨fun hk => ?_, fun hk => by rw [hk, zero_smul]⟩
  have h1 : Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom a)).hom (curveClass c)) = 1 := by
    rw [map_curveClass, h, curveClass_eq_loopClass (representsLoop_circleClass _)]
    exact (Hurewicz.circleHomologyOneEquiv_loopClass _ _ _).trans (congrArg
      (fun m : Multiplicative ℤ => ((m.toAdd : ℤ) : ℤ)) Circle.fundamentalGroupEquiv_circleClass_id)
  have h2 := congrArg (fun y => Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom a)).hom y)) hk
  simp only [map_zsmul, map_zero] at h2
  rw [h1] at h2
  simpa using h2

end Published2.Homology
