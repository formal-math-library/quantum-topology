import Canon.Lemmas.GeometricCanonicalBasis.RightDerivedPlus

/-!
# Compositions of right derived functors

An isomorphism `F ⋙ G ≅ H` of additive functors induces an isomorphism of right derived functors if
`F` preserves injective objects. These isomorphisms satisfy the associativity law as soon as the
given ones do, and they commute with shifts.

## Main results

* `rightDerivedFunctorPlusComp`: the isomorphism of right derived functors.
* `rightDerivedFunctorPlusComp_assoc`: the associativity law.
-/

open CategoryTheory DerivedCategory

namespace ComparisonTheorems.GeometricCanonicalBasis

section Extension

variable {C₁ C₂ C₃ C₄ D₁ D₂ D₃ D₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* C₄] [Category* D₁] [Category* D₂] [Category* D₃] [Category* D₄]
  {L₁ : C₁ ⥤ D₁} {L₂ : C₂ ⥤ D₂} {L₃ : C₃ ⥤ D₃} {L₄ : C₄ ⥤ D₄}

/-- Let `α`, `β` and `γ` make functors `F'`, `G'` and `H'` extensions of `F`, `G` and `H`. The
transformation `e' : F' ⋙ G' ⟶ H'` extends `e : F ⋙ G ⟶ H`. -/
def IsCompExtension {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₃} {H : C₁ ⥤ C₃} {F' : D₁ ⥤ D₂} {G' : D₂ ⥤ D₃}
    {H' : D₁ ⥤ D₃} (α : F ⋙ L₂ ⟶ L₁ ⋙ F') (β : G ⋙ L₃ ⟶ L₂ ⋙ G') (γ : H ⋙ L₃ ⟶ L₁ ⋙ H')
    (e : F ⋙ G ⟶ H) (e' : F' ⋙ G' ⟶ H') : Prop :=
  ∀ K, β.app (F.obj K) ≫ G'.map (α.app K) ≫ e'.app (L₁.obj K) = L₃.map (e.app K) ≫ γ.app K

/-- Extensions of transformations that satisfy the associativity law satisfy it. -/
theorem IsCompExtension.assoc {F₁ : C₁ ⥤ C₂} {F₂ : C₂ ⥤ C₃} {F₃ : C₃ ⥤ C₄} {F₁₂ : C₁ ⥤ C₃}
    {F₂₃ : C₂ ⥤ C₄} {F : C₁ ⥤ C₄} {F₁' : D₁ ⥤ D₂} {F₂' : D₂ ⥤ D₃} {F₃' : D₃ ⥤ D₄} {F₁₂' : D₁ ⥤ D₃}
    {F₂₃' : D₂ ⥤ D₄} {F' : D₁ ⥤ D₄} {α₁ : F₁ ⋙ L₂ ⟶ L₁ ⋙ F₁'} {α₂ : F₂ ⋙ L₃ ⟶ L₂ ⋙ F₂'}
    {α₃ : F₃ ⋙ L₄ ⟶ L₃ ⋙ F₃'} {α₁₂ : F₁₂ ⋙ L₃ ⟶ L₁ ⋙ F₁₂'} {α₂₃ : F₂₃ ⋙ L₄ ⟶ L₂ ⋙ F₂₃'}
    {α : F ⋙ L₄ ⟶ L₁ ⋙ F'} {e₁₂ : F₁ ⋙ F₂ ⟶ F₁₂} {e₂₃ : F₂ ⋙ F₃ ⟶ F₂₃} {e : F₁₂ ⋙ F₃ ⟶ F}
    {d : F₁ ⋙ F₂₃ ⟶ F} {e₁₂' : F₁' ⋙ F₂' ⟶ F₁₂'} {e₂₃' : F₂' ⋙ F₃' ⟶ F₂₃'}
    {e' : F₁₂' ⋙ F₃' ⟶ F'} {d' : F₁' ⋙ F₂₃' ⟶ F'} (h₁₂ : IsCompExtension α₁ α₂ α₁₂ e₁₂ e₁₂')
    (h₂₃ : IsCompExtension α₂ α₃ α₂₃ e₂₃ e₂₃') (he : IsCompExtension α₁₂ α₃ α e e')
    (hd : IsCompExtension α₁ α₂₃ α d d')
    (h : ∀ K, F₃.map (e₁₂.app K) ≫ e.app K = e₂₃.app (F₁.obj K) ≫ d.app K)
    (hL : ∀ X, ∃ K, Nonempty (L₁.obj K ≅ X) ∧ Epi (α₃.app (F₂.obj (F₁.obj K)) ≫
      F₃'.map (α₂.app (F₁.obj K) ≫ F₂'.map (α₁.app K)))) (X : D₁) :
    F₃'.map (e₁₂'.app X) ≫ e'.app X = e₂₃'.app (F₁'.obj X) ≫ d'.app X := by
  obtain ⟨K, ⟨i⟩, hK⟩ := hL X
  have key : F₃'.map (e₁₂'.app (L₁.obj K)) ≫ e'.app (L₁.obj K) =
      e₂₃'.app (F₁'.obj (L₁.obj K)) ≫ d'.app (L₁.obj K) := by
    rw [← cancel_epi (α₃.app (F₂.obj (F₁.obj K)) ≫
      F₃'.map (α₂.app (F₁.obj K) ≫ F₂'.map (α₁.app K)))]
    have h₁ := congrArg F₃'.map (h₁₂ K)
    have h₂ := α₃.naturality (e₁₂.app K)
    have h₃ := e₂₃'.naturality (α₁.app K)
    have h₄ := he K
    have h₅ := h₂₃ (F₁.obj K)
    have h₆ := hd K
    have h₇ := congrArg L₄.map (h K)
    simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, Category.assoc] at *
    rw [reassoc_of% h₁, ← reassoc_of% h₂, h₄, reassoc_of% h₇, reassoc_of% h₃, reassoc_of% h₅, h₆]
  have h₁ := e₁₂'.naturality i.hom
  have h₂ := e'.naturality i.hom
  have h₃ := e₂₃'.naturality (F₁'.map i.hom)
  have h₄ := d'.naturality i.hom
  rw [← cancel_epi ((F₁' ⋙ F₂' ⋙ F₃').map i.hom)]
  simp only [Functor.comp_obj, Functor.comp_map] at *
  rw [← F₃'.map_comp_assoc, h₁, F₃'.map_comp_assoc, h₂, reassoc_of% key, reassoc_of% h₃, h₄]

end Extension

section Derived

variable {C D E E' : Type*} [Category* C] [Category* D] [Category* E] [Category* E'] [Abelian C]
  [Abelian D] [Abelian E] [Abelian E']

/-- The composition of the isomorphisms of functors on complexes given by the identity of `F ⋙ G`
and by an isomorphism `F ⋙ G ≅ H`. -/
theorem mapHomotopyCategoryPlusCompIso_refl_comp {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} [F.Additive]
    [G.Additive] [H.Additive] (e : F ⋙ G ≅ H) (K : HomotopyCategory.Plus C) :
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom.app K ≫
      (mapHomotopyCategoryPlusCongr e).hom.app K =
    (Functor.mapHomotopyCategoryPlusCompIso e).hom.app K := by
  have h : ((mapHomotopyCategoryPlusCongr e).hom.app K).hom = (HomotopyCategory.quotient E _).map
      ((NatTrans.mapHomologicalComplex e.hom _).app K.obj.as) :=
    (HomotopyCategory.Plus.ι E).map_preimage _
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, h]
  refine ((HomotopyCategory.quotient E (.up ℤ)).map_comp _ _).symm.trans (congrArg _ ?_)
  ext n
  exact Category.id_comp _

variable [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [HasDerivedCategory E'] [EnoughInjectives C] [EnoughInjectives D]

section Comp

variable {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E} [F.Additive] [G.Additive] [H.Additive]
  [F.PreservesInjectiveObjects]

/-- An isomorphism `F ⋙ G ≅ H` induces an isomorphism of right derived functors if `F` preserves
injective objects. -/
noncomputable def rightDerivedFunctorPlusComp (e : F ⋙ G ≅ H) :
    F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ≅ H.rightDerivedFunctorPlus :=
  rightDerivedFunctorPlusCompIso F G ≪≫ rightDerivedFunctorPlusCongr e

/-- The isomorphism of right derived functors extends the given one. -/
theorem isCompExtension_rightDerivedFunctorPlusComp (e : F ⋙ G ≅ H) :
    IsCompExtension F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
      H.rightDerivedFunctorPlusUnit (Functor.mapHomotopyCategoryPlusCompIso e).hom
      (rightDerivedFunctorPlusComp e).hom := by
  intro K
  have h₁ : (rightDerivedFunctorPlusCompUnit F G).app K ≫
      (rightDerivedFunctorPlusCompIso F G).hom.app (Plus.Qh.obj K) =
        (F ⋙ G).rightDerivedFunctorPlusUnit.app K :=
    (Functor.rightDerivedNatTrans_app _ _ _ _ (HomotopyCategory.Plus.quasiIso C) _ K).trans
      (Category.id_comp _)
  have h₂ : (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedFunctorPlusCongr e).hom.app (Plus.Qh.obj K) =
        Plus.Qh.map ((mapHomotopyCategoryPlusCongr e).hom.app K) ≫
          H.rightDerivedFunctorPlusUnit.app K :=
    Functor.rightDerivedNatTrans_app _ _ _ _ (HomotopyCategory.Plus.quasiIso C) _ K
  have h₃ : Plus.Qh.map ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom.app K) ≫
      (rightDerivedFunctorPlusCompUnit F G).app K =
        G.rightDerivedFunctorPlusUnit.app (F.mapHomotopyCategoryPlus.obj K) ≫
          G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) :=
    (Functor.isoWhiskerRight (Functor.mapHomotopyCategoryPlusCompIso
      (Iso.refl (F ⋙ G))) Plus.Qh).hom_inv_id_app_assoc K _
  rw [← mapHomotopyCategoryPlusCompIso_refl_comp, Functor.map_comp, Category.assoc, ← h₂, ← h₁]
  simp only [← Category.assoc]
  rw [h₃]
  simp [rightDerivedFunctorPlusComp]

end Comp

/-- The isomorphisms of right derived functors satisfy the associativity law. -/
theorem rightDerivedFunctorPlusComp_assoc [EnoughInjectives E] {F₁ : C ⥤ D} {F₂ : D ⥤ E}
    {F₃ : E ⥤ E'} {F₁₂ : C ⥤ E} {F₂₃ : D ⥤ E'} {F : C ⥤ E'} [F₁.Additive] [F₂.Additive]
    [F₃.Additive] [F₁₂.Additive] [F₂₃.Additive] [F.Additive] [F₁.PreservesInjectiveObjects]
    [F₂.PreservesInjectiveObjects] [F₁₂.PreservesInjectiveObjects] (e₁₂ : F₁ ⋙ F₂ ≅ F₁₂)
    (e₂₃ : F₂ ⋙ F₃ ≅ F₂₃) (e : F₁₂ ⋙ F₃ ≅ F) (d : F₁ ⋙ F₂₃ ≅ F)
    (h : ∀ M, F₃.map (e₁₂.hom.app M) ≫ e.hom.app M = e₂₃.hom.app (F₁.obj M) ≫ d.hom.app M)
    (X : Plus C) :
    F₃.rightDerivedFunctorPlus.map ((rightDerivedFunctorPlusComp e₁₂).hom.app X) ≫
        (rightDerivedFunctorPlusComp e).hom.app X =
      (rightDerivedFunctorPlusComp e₂₃).hom.app (F₁.rightDerivedFunctorPlus.obj X) ≫
        (rightDerivedFunctorPlusComp d).hom.app X := by
  refine (isCompExtension_rightDerivedFunctorPlusComp e₁₂).assoc
    (isCompExtension_rightDerivedFunctorPlusComp e₂₃)
    (isCompExtension_rightDerivedFunctorPlusComp e)
    (isCompExtension_rightDerivedFunctorPlusComp d) (fun K ↦ ?_) (fun X ↦ ?_) X
  · apply ObjectProperty.hom_ext
    refine ((HomotopyCategory.quotient E' (.up ℤ)).map_comp _ _).symm.trans
      (Eq.trans (congrArg _ ?_) ((HomotopyCategory.quotient E' (.up ℤ)).map_comp _ _))
    ext n
    exact h _
  · let K := (InjectiveObject.ι C).mapHomotopyCategoryPlus.obj ((injectiveQh C).objPreimage X)
    refine ⟨K, ⟨(injectiveQh C).objObjPreimageIso X⟩, ?_⟩
    have h₁ (n : ℤ) : Injective ((F₁.mapHomotopyCategoryPlus.obj K).obj.as.X n) :=
      F₁.injective_obj (K.obj.as.X n)
    have h₂ (n : ℤ) : Injective ((F₂.mapHomotopyCategoryPlus.obj
        (F₁.mapHomotopyCategoryPlus.obj K)).obj.as.X n) :=
      F₂.injective_obj ((F₁.mapHomotopyCategoryPlus.obj K).obj.as.X n)
    have : IsIso (F₁.rightDerivedFunctorPlusUnit.app K) := inferInstance
    have : IsIso (F₂.rightDerivedFunctorPlusUnit.app (F₁.mapHomotopyCategoryPlus.obj K)) :=
      inferInstance
    have : IsIso (F₃.rightDerivedFunctorPlusUnit.app (F₂.mapHomotopyCategoryPlus.obj
      (F₁.mapHomotopyCategoryPlus.obj K))) := inferInstance
    infer_instance

end Derived

end ComparisonTheorems.GeometricCanonicalBasis
