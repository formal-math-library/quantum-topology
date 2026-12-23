import Canon.Lemmas.LanglandsTheory.Sections.UnderPoints

/-!
# Values along homotopic families of points

Two families of points along parts that start alike are homotopic over a constant base, since the
part they start from is initial.  Pullbacks of sections to the two ends of a cylinder are naturally
isomorphic over pointed sets, and equal on sections pulled back from the cylinder's base, so values
along homotopic families of points agree.

See more: Lurie, *Higher topos theory*, Proposition 2.1.2.7.

## Main results

* `LanglandsTheory.Sections.exists_cylinderIso`: the two ends of a cylinder.
* `LanglandsTheory.Sections.exists_pointsHomotopy`: the homotopy of families of points.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Sections

section Retraction

variable {C D P : Type*} [Category* C] [Category* D] [Category* P] {F : C ⥤ D} {R₀ R₁ : D ⥤ C}

/-- Two retractions of an equivalence are isomorphic, equally on its values and over any category
that both lie over. -/
theorem exists_retractionIso [F.IsEquivalence] (e₀ : F ⋙ R₀ = 𝟭 C) (e₁ : F ⋙ R₁ = 𝟭 C)
    (I : C ⥤ P) (J : D ⥤ P) (h₀ : R₀ ⋙ I = J) (h₁ : R₁ ⋙ I = J) :
    ∃ η : R₀ ≅ R₁, (∀ Y, ∃ h, η.hom.app (F.obj Y) = eqToHom h) ∧
      ∀ Z, ∃ h, I.map (η.hom.app Z) = eqToHom h := by
  let G : D ⥤ C := F.asEquivalence.inverse
  let c : G ⋙ F ≅ 𝟭 D := F.asEquivalence.counitIso
  let η : R₀ ≅ R₁ := NatIso.ofComponents
    (fun Z => R₀.mapIso (c.symm.app Z) ≪≫
      eqToIso ((Functor.congr_obj e₀ (G.obj Z)).trans (Functor.congr_obj e₁ (G.obj Z)).symm) ≪≫
        R₁.mapIso (c.app Z)) fun {Z Z'} u => by
      have h₀ := Functor.congr_hom e₀ (G.map u)
      have h₁ := Functor.congr_hom e₁ (G.map u)
      simp only [Functor.comp_map, Functor.id_map] at h₀ h₁
      have hc : c.inv.app Z ≫ F.map (G.map u) = u ≫ c.inv.app Z' := (c.inv.naturality u).symm
      have hc' : F.map (G.map u) ≫ c.hom.app Z' = c.hom.app Z ≫ u := c.hom.naturality u
      simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, eqToIso.hom,
        ← R₀.map_comp_assoc, ← hc, Category.assoc, ← R₁.map_comp, ← hc']
      simp only [R₀.map_comp, R₁.map_comp, Category.assoc, h₀, h₁, eqToHom_trans_assoc]
  refine ⟨η, fun Y => ⟨(Functor.congr_obj e₀ Y).trans (Functor.congr_obj e₁ Y).symm, ?_⟩,
    fun Z => ⟨(Functor.congr_obj h₀ Z).trans (Functor.congr_obj h₁ Z).symm, ?_⟩⟩
  · obtain ⟨v, hv⟩ := F.map_surjective (c.hom.app (F.obj Y))
    have hi : IsIso (F.map v) := by
      rw [hv]
      exact inferInstanceAs (IsIso (c.hom.app (F.obj Y)))
    have : IsIso v := isIso_of_reflects_iso v F
    have hinv : c.inv.app (F.obj Y) = F.map (inv v) := by
      refine ((cancel_mono (F.map v)).1 ?_)
      rw [← F.map_comp, IsIso.inv_hom_id, F.map_id, hv, Iso.inv_hom_id_app]
      rfl
    have h₀ := Functor.congr_hom e₀ (inv v)
    have h₁ := Functor.congr_hom e₁ v
    simp only [Functor.comp_map, Functor.id_map] at h₀ h₁
    simp only [η, NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      Iso.symm_hom, eqToIso.hom]
    rw [hinv, ← hv, h₀, h₁]
    simp
  · have a₀ := Functor.congr_hom h₀ (c.inv.app Z)
    have a₁ := Functor.congr_hom h₁ (c.hom.app Z)
    simp only [Functor.comp_map] at a₀ a₁
    simp only [η, NatIso.ofComponents_hom_app, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      Iso.symm_hom, eqToIso.hom]
    simp only [Functor.map_comp, eqToHom_map, a₀, a₁, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
    rw [← J.map_comp_assoc, Iso.inv_hom_id_app]
    simp

end Retraction

section Cylinder

variable {B E K : SSet.{w}} (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B)

/-- Sections pulled back to a cylinder and to one of its ends are the sections. -/
theorem sectionsFunctor_fst_comp (v : K ⟶ K ⊗ Δ[1]) (hv : v ≫ fst K Δ[1] = 𝟙 K) :
    sectionsFunctor p (fst K Δ[1]) (rfl : fst K Δ[1] ≫ a = _) ⋙
        sectionsFunctor p v (by rw [reassoc_of% hv]) = 𝟭 (SectionsHo p a) := by
  rw [sectionsFunctor_comp]
  simp only [hv]
  exact (congrArg (fun r => mapHomotopyCategory ((truncation 2).map r))
    (sectionsPullback_id p)).trans (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _))

/-- **Pullbacks to the two ends of a cylinder are isomorphic** over pointed sets, equally on the
sections pulled back to the cylinder. -/
theorem exists_cylinderIso [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p) :
    ∃ η : sectionsFunctor p (ι₀ : K ⟶ K ⊗ Δ[1]) (ι₀_fst_assoc (X := K) a) ≅
        sectionsFunctor p (ι₁ : K ⟶ K ⊗ Δ[1]) (ι₁_fst_assoc (X := K) a),
      (∀ Y, ∃ h, η.hom.app
          ((sectionsFunctor p (fst K Δ[1]) (rfl : fst K Δ[1] ≫ a = _)).obj Y) = eqToHom h) ∧
        ∀ Z, ∃ h, (sectionsIndex p a).map (η.hom.app Z) = eqToHom h := by
  have := isEquivalence_sectionsFunctor_ι₀ p hp a
  let F := sectionsFunctor p (fst K Δ[1]) (rfl : fst K Δ[1] ≫ a = _)
  have e₀ := sectionsFunctor_fst_comp p a ι₀ (ι₀_fst _)
  have e₁ := sectionsFunctor_fst_comp p a ι₁ (ι₁_fst _)
  have : (F ⋙ sectionsFunctor p (ι₀ : K ⟶ K ⊗ Δ[1]) (ι₀_fst_assoc (X := K) a)).IsEquivalence :=
    e₀ ▸ inferInstance
  have : F.IsEquivalence := Functor.isEquivalence_of_comp_right F
    (sectionsFunctor p (ι₀ : K ⟶ K ⊗ Δ[1]) (ι₀_fst_assoc (X := K) a))
  exact exists_retractionIso (F := F) e₀ e₁ _ _ (sectionsFunctor_index p _ _)
    (sectionsFunctor_index p _ _)

end Cylinder

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {C : Type w} [Category.{0} C]

/-- **Families of points with one start are homotopic** over a constant base. -/
theorem exists_pointsHomotopy (hW : leftFibrations (lift ω β)) {c₀ : C} (hc₀ : IsInitial c₀)
    {K : SSet.{w}} {a : K ⟶ B} (T : nerve C ⟶ nerve (Operation π)) (H₀ H₁ : K ⊗ nerve C ⟶ W)
    (hω₀ : H₀ ≫ ω = snd _ _ ≫ T) (hω₁ : H₁ ≫ ω = snd _ _ ≫ T) (hβ₀ : H₀ ≫ β = fst _ _ ≫ a)
    (hβ₁ : H₁ ≫ β = fst _ _ ≫ a)
    (h : lift (𝟙 K) (SSet.const (nerveEquiv.symm c₀)) ≫ H₀ =
      lift (𝟙 K) (SSet.const (nerveEquiv.symm c₀)) ≫ H₁) :
    ∃ L : (K ⊗ Δ[1]) ⊗ nerve C ⟶ W, L ≫ ω = snd _ _ ≫ T ∧ L ≫ β = fst _ _ ≫ fst _ _ ≫ a ∧
      ι₀ ▷ nerve C ≫ L = H₀ ∧ ι₁ ▷ nerve C ≫ L = H₁ := by
  let i : (Δ[0] : SSet.{w}) ⟶ nerve C := SSet.const (nerveEquiv.symm c₀)
  have : Mono i := (congrArg (fun f : (Δ[0] : SSet.{w}) ⟶ nerve C => Mono f)
    (SSet.yonedaEquiv_symm_zero (nerveEquiv.symm c₀))).mp (sectionArrows.mono_vertex _)
  have : Mono (i ▷ K) := by
    have : ∀ d, Mono ((i ▷ K).app d) := fun d => (CategoryTheory.mono_iff_injective _).2
      fun _ _ h => Prod.ext ((CategoryTheory.mono_iff_injective (i.app d)).1 inferInstance
        (congrArg Prod.fst h)) (congrArg Prod.snd h :)
    exact NatTrans.mono_of_mono_app _
  have hi : leftAnodyne (i ▷ K) := leftAnodyne_initial_whiskerRight hc₀ K
  have e : i ▷ K ≫ (β_ (nerve C) K).hom =
      snd _ _ ≫ lift (𝟙 K) (SSet.const (nerveEquiv.symm c₀)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, braiding_hom_fst, lift_fst, whiskerRight_snd,
        Category.comp_id]
    · rw [Category.assoc, Category.assoc, braiding_hom_snd, lift_snd, whiskerRight_fst]
      exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
  obtain ⟨L, hL₀, hL₁, hL, -⟩ := hW.exists_homotopy_of_leftAnodyne (i ▷ K) hi
    ((β_ (nerve C) K).hom ≫ H₀) ((β_ (nerve C) K).hom ≫ H₁)
    (by rw [reassoc_of% e, reassoc_of% e, h])
    (CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.assoc, lift_fst, hω₀, hω₁])
      (by simp only [Category.assoc, lift_snd, hβ₀, hβ₁]))
  let P : (K ⊗ Δ[1]) ⊗ nerve C ⟶ (nerve C ⊗ K) ⊗ Δ[1] :=
    lift (lift (snd _ _) (fst _ _ ≫ fst _ _)) (fst _ _ ≫ snd _ _)
  refine ⟨P ≫ L, ?_, ?_, ?_, ?_⟩
  · have h' := congrArg (· ≫ fst _ _) hL
    simp only [Category.assoc, lift_fst, hω₀] at h'
    rw [Category.assoc, h']
    simp [P]
  · have h' := congrArg (· ≫ snd _ _) hL
    simp only [Category.assoc, lift_snd, hβ₀] at h'
    rw [Category.assoc, h']
    simp [P]
  · have e₀ : ι₀ ▷ nerve C ≫ P = (β_ K (nerve C)).hom ≫ ι₀ := by
      ext : 1
      · simp [P]
        ext : 1 <;> simp
      · simp [P]
    rw [reassoc_of% e₀, hL₀, SymmetricCategory.symmetry_assoc]
  · have e₁ : ι₁ ▷ nerve C ≫ P = (β_ K (nerve C)).hom ≫ ι₁ := by
      ext : 1
      · simp [P]
        ext : 1 <;> simp
      · simp [P]
    rw [reassoc_of% e₁, hL₁, SymmetricCategory.symmetry_assoc]

end LanglandsTheory.Sections

end
