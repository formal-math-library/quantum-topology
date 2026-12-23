import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.LoopCriterion

/-!
# Comparison of homotopy fibres along weak equivalences

A square of Kan complexes whose vertical maps are weak equivalences compares the homotopy fibre of
the top map over a point with that of the bottom one over a point in the component of the image:
they have the same components over the sources, and the loops of the one are weakly contractible
when those of the other are.  For Kan fibrations the same holds for strict fibres, whose components
reach the components of the source lying over that of the point.

## Main results

* `HigherCat.exists_π₀_equiv_hoPullback`
* `HigherCat.loops_and_injective_pullback_iff_of_map`
* `HigherCat.exists_mapπ₀_pullback_fst_eq_iff`
-/

universe u

open CategoryTheory Limits Simplicial CartesianMonoidalCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

variable {X X' Z Z' : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex X'] [SSet.KanComplex Z]
  [SSet.KanComplex Z'] {f : X ⟶ Z} {f' : X' ⟶ Z'} {α : X ⟶ X'} {γ : Z ⟶ Z'}

/-- **Homotopy fibres along a square of weak equivalences.** -/
theorem exists_π₀_equiv_hoPullback (hα : IsWeakEquivalence α) (hγ : IsWeakEquivalence γ)
    (w : f ≫ γ = α ≫ f') {y : Δ[0] ⟶ Z} {y' : Δ[0] ⟶ Z'}
    (hy : SSet.π₀.mk (SSet.yonedaEquiv (y ≫ γ)) = SSet.π₀.mk (SSet.yonedaEquiv y')) :
    ∃ e : SSet.π₀ (hoPullback f y) ≃ SSet.π₀ (hoPullback f' y'),
      (∀ c, SSet.mapπ₀ (hoPullback.fst f' y') (e c) =
        SSet.mapπ₀ α (SSet.mapπ₀ (hoPullback.fst f y) c)) ∧
      ((∀ z : Δ[0] ⟶ hoPullback f y, IsWeakEquivalence (toUnit (hoPullback z z))) ↔
        ∀ z : Δ[0] ⟶ hoPullback f' y', IsWeakEquivalence (toUnit (hoPullback z z))) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_pathSpace Z'
  obtain ⟨d⟩ := nonempty_edge_of_π₀_mk_eq Z' hy
  obtain ⟨η, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨d⟩
  rw [const_yonedaEquiv] at h₀ h₁
  -- both fibres receive the homotopy fibre over the path
  let g := f' ≫ pathSpace.const Z'
  have hg : ∀ j, g ≫ pathSpace.ev Z' j = 𝟙 X' ≫ f' := fun j => by
    rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp]
  let a := hoPullback.map (f := f) (g := y) (f' := f') (g' := y ≫ γ) α (𝟙 _) γ w
    (Category.id_comp _).symm
  let b₀ := hoPullback.map (f := g) (g := η) (f' := f') (g' := y ≫ γ) (𝟙 _) (𝟙 _)
    (pathSpace.ev Z' 0) (hg 0) (h₀.trans (Category.id_comp _).symm)
  let b₁ := hoPullback.map (f := g) (g := η) (f' := f') (g' := y') (𝟙 _) (𝟙 _)
    (pathSpace.ev Z' 1) (hg 1) (h₁.trans (Category.id_comp _).symm)
  have ha : IsWeakEquivalence a :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hα (isWeakEquivalence_id _) hγ w
      (Category.id_comp _).symm
  have hb₀ : IsWeakEquivalence b₀ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev Z' 0) _ _
  have hb : IsWeakEquivalence b₁ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev Z' 1) _ _
  let e₁ := Equiv.ofBijective _ ha.bijective_mapπ₀
  let e₀ := Equiv.ofBijective _ hb₀.bijective_mapπ₀
  let e₂ := Equiv.ofBijective _ hb.bijective_mapπ₀
  refine ⟨(e₁.trans e₀.symm).trans e₂, fun c => ?_, ?_⟩
  · have hc : e₀ (e₀.symm (e₁ c)) = e₁ c := e₀.apply_symm_apply _
    rw [Equiv.trans_apply, Equiv.trans_apply]
    generalize e₀.symm (e₁ c) = v at hc ⊢
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
    have k₀ := congrArg (SSet.mapπ₀ (hoPullback.fst f' (y ≫ γ))) hc
    simp only [e₀, e₁, e₂, Equiv.ofBijective_apply, SSet.mapπ₀_mk] at k₀ ⊢
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← NatTrans.comp_app] at k₀
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← NatTrans.comp_app]
    simpa [a, b₀, b₁] using k₀
  · have := kanComplex_hoPullback f y
    have := kanComplex_hoPullback f' (y ≫ γ)
    have := kanComplex_hoPullback g η
    have := kanComplex_hoPullback f' y'
    exact ⟨fun h => isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' hb
        (isWeakEquivalence_toUnit_loops_of_isWeakEquivalence hb₀
          (isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' ha h)),
      fun h => isWeakEquivalence_toUnit_loops_of_isWeakEquivalence ha
        (isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' hb₀
          (isWeakEquivalence_toUnit_loops_of_isWeakEquivalence hb h))⟩

variable [Fibration f] [Fibration f']

/-- **Strict fibres along a square of weak equivalences.** Whether their loops are weakly
contractible, and whether their components inject into those of the sources, are the same. -/
theorem loops_and_injective_pullback_iff_of_map (hα : IsWeakEquivalence α)
    (hγ : IsWeakEquivalence γ) (w : f ≫ γ = α ≫ f') {y : Δ[0] ⟶ Z} {y' : Δ[0] ⟶ Z'}
    (hy : SSet.π₀.mk (SSet.yonedaEquiv (y ≫ γ)) = SSet.π₀.mk (SSet.yonedaEquiv y')) :
    ((∀ z : Δ[0] ⟶ pullback f y, IsWeakEquivalence (toUnit (hoPullback z z))) ↔
      ∀ z : Δ[0] ⟶ pullback f' y', IsWeakEquivalence (toUnit (hoPullback z z))) ∧
    (Function.Injective (SSet.mapπ₀ (pullback.fst f y)) ↔
      Function.Injective (SSet.mapπ₀ (pullback.fst f' y'))) := by
  have := kanComplex_stdSimplex_zero.{u}
  obtain ⟨e, he, hl⟩ := exists_π₀_equiv_hoPullback hα hγ w hy
  have hc := isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback f y)
  have hc' := isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback f' y')
  have := kanComplex_hoPullback f y
  have := kanComplex_hoPullback f' y'
  have hkan : ∀ {A B : SSet.{u}} (g : A ⟶ B) (y : Δ[0] ⟶ B) [Fibration g],
      SSet.KanComplex (pullback g y) := fun g y _ => by
    have : Fibration (pullback.snd g y) :=
      fibration_of_isPullback (IsPullback.of_hasPullback g y)
    exact CobordismProgram.kanComplex_of_fibration (pullback.snd g y)
  have := hkan f y
  have := hkan f' y'
  refine ⟨⟨fun h => isWeakEquivalence_toUnit_loops_of_isWeakEquivalence hc'
      (hl.1 (isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' hc h)),
    fun h => isWeakEquivalence_toUnit_loops_of_isWeakEquivalence hc
      (hl.2 (isWeakEquivalence_toUnit_loops_of_isWeakEquivalence' hc' h))⟩, ?_⟩
  have key : ∀ {A B : SSet.{u}} {g : A ⟶ B} {y : Δ[0] ⟶ B} [Fibration g],
      SSet.mapπ₀ (pullback.fst g y) = SSet.mapπ₀ (hoPullback.fst g y) ∘
        SSet.mapπ₀ (hoPullback.lift (pullback.condition (f := g) (g := y))) := fun {A B g y} _ => by
    funext c
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
    simp only [Function.comp, SSet.mapπ₀_mk]
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hoPullback.lift_fst]
  have he' : SSet.mapπ₀ α ∘ SSet.mapπ₀ (hoPullback.fst f y) =
      SSet.mapπ₀ (hoPullback.fst f' y') ∘ e := funext fun c => (he c).symm
  rw [key, key, Function.Injective.of_comp_iff' _ hc.bijective_mapπ₀,
    Function.Injective.of_comp_iff' _ hc'.bijective_mapπ₀,
    ← Function.Injective.of_comp_iff hα.bijective_mapπ₀.injective (SSet.mapπ₀ (hoPullback.fst f y)),
    he', Equiv.injective_comp]

omit [SSet.KanComplex X] [SSet.KanComplex X'] [SSet.KanComplex Z'] [Fibration f'] in
/-- **Components in the image of a strict fibre.** For a Kan fibration they are those over the
component of the point. -/
theorem exists_mapπ₀_pullback_fst_eq_iff {y : Δ[0] ⟶ Z} {c : SSet.π₀ X} :
    (∃ d, SSet.mapπ₀ (pullback.fst f y) d = c) ↔
      SSet.mapπ₀ f c = SSet.π₀.mk (SSet.yonedaEquiv y) := by
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨fun ⟨d, hd⟩ => ?_, fun h => ?_⟩
  · rw [← hd]
    obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective d
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      pullback.condition, NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact congrArg (fun a => SSet.π₀.mk (y.app _ a))
      (SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega)))
  · rw [SSet.mapπ₀_mk] at h
    have := kanComplex_stdSimplex_zero.{u}
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq Z h
    obtain ⟨q, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
    rw [const_yonedaEquiv] at h₁
    let p : Δ[0] ⟶ hoPullback f y := hoPullback.mk (SSet.const x) (𝟙 _) q
      (by rw [h₀, SSet.const_comp]) (by rw [h₁, Category.id_comp])
    have hc := isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback f y)
    obtain ⟨d, hd⟩ := hc.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv p))
    refine ⟨d, ?_⟩
    obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective d
    rw [SSet.mapπ₀_mk] at hd ⊢
    have h' := congrArg (SSet.mapπ₀ (hoPullback.fst f y)) hd
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      hoPullback.lift_fst, ← SSet.yonedaEquiv_comp, hoPullback.mk_fst,
      SSet.yonedaEquiv_const] at h'
    exact h'

end HigherCat

end
