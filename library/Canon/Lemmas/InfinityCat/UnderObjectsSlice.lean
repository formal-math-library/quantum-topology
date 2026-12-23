import Canon.Lemmas.InfinityCat.UnderObjects

/-!
# Objects under a vertex in a full simplicial subset, and in the alternative slice

For a monomorphism `j : C' ⟶ C` whose image contains every simplex with all vertices in it, the
objects under `c` along `G` are those under `j c` along `G ≫ j`. The objects under a vertex
along `G` are also the pullback along `G` of the alternative slice under that vertex.

## Main results

* `InfinityCat.underObjects.exists_isIso_of_full`
* `InfinityCat.underObjects.exists_isIso_pullback_altSlice`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.underObjects

variable {C C' D : SSet.{u}}

/-- A map into a full simplicial subset is one whose vertices land there. -/
theorem exists_comp_eq_of_full (j : C' ⟶ C) [Mono j]
    (hj : ∀ {d : SimplexCategoryᵒᵖ} (x : C.obj d),
      (∀ i, C.map (SimplexCategory.const ⦋0⦌ d.unop i).op x ∈ Set.range (j.app (op ⦋0⦌))) →
        x ∈ Set.range (j.app d))
    {X : SSet.{u}} (f : X ⟶ C) (hf : ∀ x : X _⦋0⦌, f.app _ x ∈ Set.range (j.app (op ⦋0⦌))) :
    ∃ g : X ⟶ C', g ≫ j = f := by
  have h : ∀ d (x : X.obj d), ∃ y, j.app d y = f.app d x := fun d x => hj _ fun i => by
    rw [← NatTrans.naturality_apply f]
    exact hf _
  choose g hg using h
  have hinj : ∀ d, Function.Injective (j.app d) := fun d =>
    (CategoryTheory.mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app j).1 inferInstance d)
  refine ⟨{ app := fun d => ↾(g d), naturality := fun d d' θ => ?_ }, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun x => hinj d' ?_
    change j.app d' (g d' (X.map θ x)) = j.app d' (C'.map θ (g d x))
    rw [hg, NatTrans.naturality_apply j, hg, NatTrans.naturality_apply f]
  · exact NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ (hg d))

/-- **Objects under a vertex of a full simplicial subset.** -/
theorem exists_isIso_of_full (j : C' ⟶ C) [Mono j]
    (hj : ∀ {d : SimplexCategoryᵒᵖ} (x : C.obj d),
      (∀ i, C.map (SimplexCategory.const ⦋0⦌ d.unop i).op x ∈ Set.range (j.app (op ⦋0⦌))) →
        x ∈ Set.range (j.app d))
    {G' : D ⟶ C'} {G : D ⟶ C} (hG : G' ≫ j = G) {c' : C' _⦋0⦌} {c : C _⦋0⦌}
    (hc : j.app _ c' = c) :
    ∃ Φ : underObjects G' c' ⟶ underObjects G c, IsIso Φ ∧ Φ ≫ base G c = base G' c' := by
  subst hG hc
  let E := underObjects (G' ≫ j) (j.app _ c')
  obtain ⟨K, hK⟩ := exists_comp_eq_of_full j hj
    (homotopy (𝟙 E)) (fun y => by
      obtain ⟨e, t⟩ := y
      obtain ⟨t, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases t
      · have h := ConcreteCategory.congr_hom (NatTrans.congr_app (homotopy_ends (𝟙 E)).1 _) e
        exact ⟨c', Eq.trans (by simp) h.symm⟩
      · refine ⟨G'.app _ ((base _ _).app _ e), ?_⟩
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (homotopy_ends (𝟙 E)).2 _) e).symm)
  let Φ : underObjects G' c' ⟶ E := mk (base G' c') (homotopy (𝟙 _) ≫ j)
    (by rw [← Category.assoc, (homotopy_ends _).1, const_comp])
    (by rw [← Category.assoc, (homotopy_ends _).2, Category.id_comp, Category.assoc])
  let Ψ : E ⟶ underObjects G' c' := mk (base _ _) K
    (by rw [← cancel_mono j, Category.assoc, hK, (homotopy_ends _).1, const_comp])
    (by rw [← cancel_mono j, Category.assoc, hK, (homotopy_ends _).2, Category.id_comp,
      Category.assoc])
  refine ⟨Φ, ⟨Ψ, hom_ext ?_ ?_, hom_ext ?_ ?_⟩, mk_base _ _ _ _⟩
  · rw [Category.assoc, mk_base, mk_base, Category.id_comp]
  · rw [homotopy_comp, homotopy_mk, ← cancel_mono j, Category.assoc, hK, ← homotopy_comp,
      Category.comp_id, homotopy_mk]
  · rw [Category.assoc, mk_base, mk_base, Category.id_comp]
  · rw [homotopy_comp, homotopy_mk, ← Category.assoc, ← homotopy_comp, Category.comp_id,
      homotopy_mk, hK]

/-- **Objects under a vertex along a map are the pullback of the alternative slice.** -/
theorem exists_isIso_pullback_altSlice (G : D ⟶ C) (c : C _⦋0⦌) :
    ∃ Φ : underObjects G c ⟶
        Limits.pullback (altSlice.forget (SSet.const c : Δ[0] ⟶ C)) G,
      IsIso Φ ∧ Φ ≫ Limits.pullback.snd _ _ = base G c := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const c
  let P := Limits.pullback (altSlice.forget p) G
  let U := underObjects G c
  obtain ⟨G₁, v₁, h₀, h₁, hid⟩ := altSlice.exists_lift_eq (Limits.pullback.fst (altSlice.forget p) G)
  have hv : v₁ = Limits.pullback.snd (altSlice.forget p) G ≫ G := by
    rw [← Limits.pullback.condition, ← hid, altSlice.lift_forget']
  let r : P ⟶ Δ[0] ⊗ P := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let Φ : U ⟶ P := Limits.pullback.lift
    (altSlice.lift (((snd Δ[0] U) ▷ Δ[1]) ≫ homotopy (𝟙 U)) (base G c ≫ G)
      (by rw [ι₀_comp_assoc, (homotopy_ends _).1, comp_const, comp_const])
      (by rw [ι₁_comp_assoc, (homotopy_ends _).2, Category.id_comp]))
    (base G c) (altSlice.lift_forget' _ _ _ _)
  let Ψ : P ⟶ U := mk (Limits.pullback.snd _ _) ((r ▷ Δ[1]) ≫ G₁)
    (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const])
    (by rw [ι₁_comp_assoc, h₁, lift_snd_assoc, Category.id_comp, hv])
  refine ⟨Φ, ⟨Ψ, ?_, ?_⟩, Limits.pullback.lift_snd _ _ _⟩
  · have e : Φ ≫ Limits.pullback.fst (altSlice.forget p) G =
        Φ ≫ altSlice.lift G₁ v₁ h₀ h₁ := by rw [hid]
    rw [Limits.pullback.lift_fst, altSlice.comp_lift] at e
    obtain ⟨eG, ev⟩ := altSlice.eq_of_lift_eq e
    refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, Limits.pullback.lift_snd, Category.id_comp]
    · rw [homotopy_comp, homotopy_mk, ← comp_whiskerRight_assoc,
        show Φ ≫ r = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ (Δ[0] ◁ Φ) from
          CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by
            rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
              lift_snd_assoc, Category.id_comp]),
        comp_whiskerRight_assoc, ← eG, ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight,
        Category.id_comp]
  · refine Limits.pullback.hom_ext ?_ ?_
    · refine Eq.trans ?_ (Category.id_comp _).symm
      rw [Category.assoc, Limits.pullback.lift_fst, altSlice.comp_lift, ← hid]
      congr 1
      · rw [← comp_whiskerRight_assoc, whiskerLeft_snd, comp_whiskerRight_assoc, ← homotopy_comp,
          Category.comp_id, homotopy_mk, ← comp_whiskerRight_assoc]
        convert Category.id_comp G₁
        rw [← id_whiskerRight]
        congr 1
        exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
      · rw [hv, ← Category.assoc, mk_base]
    · rw [Category.assoc, Limits.pullback.lift_snd, mk_base, Category.id_comp]

end InfinityCat.underObjects

end
