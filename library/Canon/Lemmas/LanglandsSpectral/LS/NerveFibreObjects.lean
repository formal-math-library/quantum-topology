import Canon.Lemmas.InfinityCat.NerveLiftComponents

/-!
# The points of the fibre of a nerve are the objects over its base point

The points of the fibre of the nerve of a functor over an object are the objects over it, and when
the nerve is a left fibration two of them lie in one component only with an arrow over the
identity between them.

## Main results

* `LanglandsSpectral.exists_fibrePointOfObj_eq`
* `LanglandsSpectral.exists_hom_of_fibrePointOfObj_eq`
-/

universe v u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace LanglandsSpectral

open InfinityCat

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {r : C ⥤ D} {a : D}

/-- Every point of the fibre over an object is an object over it. -/
theorem exists_fibrePointOfObj_eq
    (z : (pullback (nerveMap r) (SSet.const (X := Δ[0]) (nerveEquiv.symm a))) _⦋0⦌) :
    ∃ (y : C) (hy : r.obj y = a), SSet.yonedaEquiv (fibrePointOfObj r hy) = z := by
  obtain ⟨y, hy⟩ : ∃ y, nerveEquiv.symm y =
      (pullback.fst (nerveMap r) (SSet.const (X := Δ[0]) (nerveEquiv.symm a))).app _ z :=
    ⟨_, nerveEquiv.symm_apply_apply _⟩
  have h : (nerveMap r).app (op ⦋0⦌) (nerveEquiv.symm y) = nerveEquiv.symm a := by
    rw [hy]
    exact (congrArg (fun m => m.app (op ⦋0⦌) z) (pullback.condition
      (f := nerveMap r) (g := SSet.const (X := Δ[0]) (nerveEquiv.symm a)))).trans
        (SSet.const_app_vertex _ _)
  have h' : nerveEquiv.symm (r.obj y) = (nerveMap r).app (op ⦋0⦌) (nerveEquiv.symm y) :=
    ComposableArrows.ext₀ rfl
  refine ⟨y, nerveEquiv.symm.injective (h'.trans h), SSet.yonedaEquiv.symm.injective ?_⟩
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Equiv.symm_apply_apply, fibrePointOfObj_fst, SSet.yonedaEquiv_symm_comp, ← hy]
  exact SSet.yonedaEquiv.injective
    ((SSet.yonedaEquiv_const _).trans (Equiv.apply_symm_apply _ _).symm)

/-- **Objects in one component of the fibre have an arrow over the identity between them.** -/
theorem exists_hom_of_fibrePointOfObj_eq (hr : SSet.leftFibrations (nerveMap r)) {y y' : C}
    (hy : r.obj y = a) (hy' : r.obj y' = a)
    (h : SSet.π₀.mk (SSet.yonedaEquiv (fibrePointOfObj r hy)) =
      SSet.π₀.mk (SSet.yonedaEquiv (fibrePointOfObj r hy'))) :
    ∃ g : y ⟶ y', r.IsHomLift (𝟙 a) g := by
  have := InfinityCat.kanComplex_fibre_of_leftFibration hr (nerveEquiv.symm a)
  obtain ⟨d⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
  let p := pullback.fst (nerveMap r) (SSet.const (X := Δ[0]) (nerveEquiv.symm a))
  obtain ⟨x₀, x₁, g, hg⟩ := ComposableArrows.mk₁_surjective (p.app _ d.edge)
  have hσ : arrowMap g = SSet.yonedaEquiv.symm d.edge ≫ p := by
    rw [SSet.yonedaEquiv_symm_comp, arrowMap, hg]
  have he : ∀ (i : Fin 2) {c : C} (hc : r.obj c = a)
      (_ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ SSet.yonedaEquiv.symm d.edge =
        fibrePointOfObj r hc),
      (arrowMap g).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = nerveEquiv.symm c := by
    intro i c hc e
    have e' := congrArg (· ≫ p) e
    rw [Category.assoc, ← hσ, fibrePointOfObj_fst, SSet.const_comp] at e'
    exact (SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv e').trans (SSet.yonedaEquiv_const _))
  have h₀ : x₀ = y := nerveEquiv.symm.injective ((arrowMap_app_zero g).symm.trans (he 0 hy (by
    rw [SSet.const_comp, (SSet.yonedaEquiv_symm_edge_app d).1]
    exact HigherCat.const_yonedaEquiv _)))
  have h₁ : x₁ = y' := nerveEquiv.symm.injective ((arrowMap_app_one g).symm.trans (he 1 hy' (by
    rw [SSet.const_comp, (SSet.yonedaEquiv_symm_edge_app d).2]
    exact HigherCat.const_yonedaEquiv _)))
  subst h₀ h₁
  have key : arrowMap (r.map g) = arrowMap (𝟙 a) := by
    rw [← arrowMap_nerveMap, hσ, Category.assoc, pullback.condition, ← Category.assoc,
      arrowMap_id]
    exact SSet.comp_const _ _
  have e := arrow_eq_of_arrowMap_eq key
  exact ⟨g, IsHomLift.of_fac' _ _ _ hy hy' (by
    simpa using Arrow.mk_eq_mk_iff .. |>.1 e |>.2.2)⟩

end LanglandsSpectral

end
