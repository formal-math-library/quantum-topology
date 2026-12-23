/-
The classes of closed curves in the first homology of a closed surface.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Lemmas.Links2.Homology.CurveClass
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Surface.HomologyByCircleMaps
import Canon.Lemmas.Surface.TypeCircle
import Canon.Lemmas.Surface.TypeCompact
import Canon.StandardForms.Blanchfield

/-!
# The classes of closed curves on a closed surface

The first homology of a closed surface of genus `g` has rank `2 g`.  A combination of the classes
of closed curves is zero in it exactly when no map of the surface to the circle turns along the
combination.

## Main results

* `Published2.Links.AttachingCircles.linearCombination_curveClass_eq_zero_iff`: relations between
  the classes of closed curves.
* `Published2.Links.AttachingCircles.finrank_homology`: the rank of the first homology.
-/

open Set Function AlgebraicTopology Module StandardForms.Blanchfield

noncomputable section

namespace Published2.Links.AttachingCircles

variable {X : Type} [TopologicalSpace X] {g n : ℕ}

/-- The class of a self-map of the circle is its degree times the class of the circle. -/
theorem circleHomologyOneEquiv_curveClass (a : C(Circle, Circle)) :
    Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
      (curveClass a) = Circle.degree a := by
  have h : curveClass a = Published2.Homology.curveClass a := rfl
  rw [h, Published2.Homology.curveClass_eq_loopClass
    (FundamentalGroup.representsLoop_circleClass _)]
  refine (Hurewicz.circleHomologyOneEquiv_loopClass _ _ _).trans ?_
  rw [Circle.fundamentalGroupEquiv_circleClass]
  rfl

/-- **Relations in homology.**  A combination of closed curves of a closed surface is
null-homologous exactly when no map of the surface to the circle turns along it. -/
theorem linearCombination_curveClass_eq_zero_iff (hX : Surface.IsOfType X g 0 0)
    (c : Fin n → C(Circle, X)) (m : Fin n → ℤ) :
    Fintype.linearCombination ℤ (fun i => curveClass (c i)) m = 0 ↔
      ∀ u : C(X, Circle), ∑ i, m i * Circle.degree (u.comp (c i)) = 0 := by
  let E := Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
  have hval : ∀ u : C(X, Circle), E ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom u)).hom
        (Fintype.linearCombination ℤ (fun i => curveClass (c i)) m)) =
        ∑ i, m i * Circle.degree (u.comp (c i)) := fun u => by
    rw [Fintype.linearCombination_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, E.map_smul, smul_eq_mul]
    congr 1
    refine (congrArg E (Published2.Homology.map_curveClass u (c i))).trans ?_
    exact circleHomologyOneEquiv_curveClass (u.comp (c i))
  refine ⟨fun h u => by rw [← hval, h, map_zero, map_zero], fun h =>
    hX.eq_zero_of_forall_map_eq_zero _ fun u => E.injective ?_⟩
  exact (hval u).trans ((h u).trans (map_zero E).symm)

/-- The first homology of a closed surface of genus `g` is free of rank `2 g`. -/
theorem nonempty_addEquiv_homology (hX : Surface.IsOfType X g 0 0) :
    Nonempty ((singularHomologyB ℤ 1).obj (TopCat.of X) ≃+ (Fin (2 * g) → ℤ)) := by
  have := hX.pathConnectedSpace
  obtain ⟨x⟩ := hX.nonempty
  obtain ⟨e⟩ := hX.nonempty_addEquiv_abelianization_of_closed x
  exact ⟨(Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) (coeffEquiv.{0} ℤ)
    x).symm.trans e⟩

/-- The first homology of a closed surface of genus `g` has rank `2 g`. -/
theorem finrank_homology (hX : Surface.IsOfType X g 0 0) :
    finrank ℤ ((singularHomologyB ℤ 1).obj (TopCat.of X)) = 2 * g := by
  obtain ⟨e⟩ := nonempty_addEquiv_homology hX
  rw [e.toIntLinearEquiv.finrank_eq, finrank_fin_fun]

end Published2.Links.AttachingCircles
