/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TensorCat.WittGroup.SuperClassGroup

/-!
# Super Witt classes of categories with objects in any universe

The super Witt classes are defined on the braided fusion categories over super vector spaces whose
objects form a type in the universe above that of the morphisms.

* `TensorCat.IsSuperTensorProduct.swap`: the tensor product over `sVec` is symmetric.
* `TensorCat.exists_isBraidedEquivalent_of_essImage_eq`: every braided fusion category over super
  vector spaces is braided equivalent to one with objects in a given universe.
* `TensorCat.isSuperWittEquivalent_iff_superClass_eq`: two categories are super Witt equivalent
  exactly when the classes of two such models are equal.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe w v u₁ u₂ u₃ u₄ u₅

namespace TensorCat

section Swap

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

/-- A Deligne product of `C` and `D` is one of `D` and `C`. -/
theorem IsDeligneProduct.swap (h : IsDeligneProduct k T) :
    IsDeligneProduct k (CategoryTheory.Prod.swap D C ⋙ T) where
  hasFiniteBiproducts := h.hasFiniteBiproducts
  exists_homEquiv Y Y' X X' := by
    obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
    exact ⟨(TensorProduct.comm k _ _).trans e, fun g f => he f g⟩
  exists_biproduct Z := by
    obtain ⟨n, X, Y, b, hb⟩ := h.exists_biproduct Z
    exact ⟨n, Y, X, b, hb⟩

end Swap

section Product

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C₁ : Type u₁} [Category.{v} C₁] [Preadditive C₁] [Linear k C₁] [MonoidalCategory C₁]
  [BraidedCategory C₁] [IsFusion k C₁]
  {C₂ : Type u₂} [Category.{v} C₂] [Preadditive C₂] [Linear k C₂] [MonoidalCategory C₂]
  [BraidedCategory C₂] [IsFusion k C₂]
  {e₁ : (SuperVec k).1 ⥤ C₁} [e₁.Braided] [e₁.Additive] [e₁.Linear k] [e₁.Full] [e₁.Faithful]
  {e₂ : (SuperVec k).1 ⥤ C₂} [e₂.Braided] [e₂.Additive] [e₂.Linear k] [e₂.Full] [e₂.Faithful]
  {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- A tensor product over `sVec` of two categories is one of them in the other order. -/
theorem IsSuperTensorProduct.swap (h : IsSuperTensorProduct k e₁ e₂ Z) :
    IsSuperTensorProduct k e₂ e₁ Z := by
  obtain ⟨he₁, he₂, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, E, _, _, hE, hp, hH⟩ := h
  let : (CategoryTheory.Prod.swap C₂ C₁).Monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }
  refine ⟨he₂, he₁, P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    CategoryTheory.Prod.swap C₂ C₁ ⋙ T, inferInstance, hT.swap, fun Y Y' X X' => ?_, E,
    inferInstance, inferInstance, hE, hp, hH⟩
  have hμ : ∀ p q : C₂ × C₁, Functor.LaxMonoidal.μ (CategoryTheory.Prod.swap C₂ C₁ ⋙ T) p q =
      Functor.LaxMonoidal.μ T (p.2, p.1) (q.2, q.1) := fun p q =>
    (congrArg (Functor.LaxMonoidal.μ T (p.2, p.1) (q.2, q.1) ≫ ·) (T.map_id _)).trans
      (Category.comp_id _)
  rw [hμ, hμ]
  exact hb X X' Y Y'

end Product

section Models

variable {k : Type v} [Field k] [IsAlgClosed k]
  {A : Type u₁} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [IsFusion k A]
  {e : (SuperVec k).1 ⥤ A} [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

omit [IsAlgClosed k] in
/-- Every braided fusion category with `sVec` as Müger centre is braided equivalent to one with
objects in a given universe. -/
theorem exists_isBraidedEquivalent_of_essImage_eq (he : e.essImage = mugerCenter A) :
    ∃ (D : Type u₂) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
      (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : IsFusion k D)
      (e₀ : (SuperVec k).1 ⥤ D) (_ : e₀.Braided),
      (e₀.Additive ∧ e₀.Linear k ∧ e₀.Full ∧ e₀.Faithful) ∧ e₀.essImage = mugerCenter D ∧
        IsBraidedEquivalent k D A := by
  obtain ⟨D, iD, iP, iL, iM, hF, G, _, hG, _⟩ :=
    exists_small_isFusion_isTensorEquivalent.{v, v, u₂} k A
  let _ : BraidedCategory D := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  have := hG.additive
  have := hG.linear
  obtain ⟨K, _, _, _, _, hK⟩ := exists_braided_inverse k G
  refine ⟨D, iD, iP, iL, iM, inferInstance, hF, e ⋙ K, inferInstance,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, ?_,
    ⟨G, inferInstance, hG, inferInstance⟩⟩
  ext X
  constructor
  · rintro ⟨V, ⟨i⟩⟩
    exact (mugerCenter D).prop_of_iso i
      (mugerCenter_map_of_essSurj K (he ▸ e.obj_mem_essImage V))
  · intro hX
    obtain ⟨V, ⟨i⟩⟩ : e.essImage (G.obj X) := he ▸ mugerCenter_map_of_essSurj G hX
    exact ⟨V, ⟨K.mapIso i ≪≫ G.preimageIso (hK (G.obj X)).some⟩⟩

omit [IsAlgClosed k] in
/-- Every braided fusion category with `sVec` as Müger centre is braided equivalent to one with
objects in the universe above that of the morphisms. -/
theorem exists_isBraidedEquivalent_superBraidedFusionCat (he : e.essImage = mugerCenter A) :
    ∃ A₀ : SuperBraidedFusionCat.{v, v} k, IsBraidedEquivalent k A₀.Obj A := by
  obtain ⟨D, _, _, _, _, _, hF, e₀, _, ⟨_, _, _, _⟩, h₀, h⟩ :=
    exists_isBraidedEquivalent_of_essImage_eq he
  exact ⟨⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, e₀,
    inferInstance, hF, inferInstance, inferInstance, inferInstance, inferInstance, h₀⟩, h⟩

omit [IsFusion k A] [e.Linear k] [e.Faithful] in
/-- A braided equivalence of categories with `sVec` as Müger centre matches the odd lines. -/
theorem nonempty_map_fermionLine_iso_of_isEquivalence (he : e.essImage = mugerCenter A)
    {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
    [BraidedCategory B] [IsFusion k B] {e' : (SuperVec k).1 ⥤ B} [e'.Braided] [e'.Additive]
    [e'.Linear k] [e'.Full] [e'.Faithful] (he' : e'.essImage = mugerCenter B) (H : A ⥤ B)
    [H.Braided] [H.Additive] [H.Linear k] [H.IsEquivalence] :
    Nonempty (H.obj (e.obj (SuperVec.fermionLine k)) ≅ e'.obj (SuperVec.fermionLine k)) := by
  obtain ⟨t⟩ := SuperVec.nonempty_map_fermionLine_tensor_iso_unit k (e ⋙ H)
  have : Simple (H.obj (e.obj (SuperVec.fermionLine k))) := simple_of_tensor_self_iso_unit k t
  refine (iso_unit_or_iso_map_fermionLine k e' he'
    (mugerCenter_map_of_essSurj H (he ▸ e.obj_mem_essImage _))).resolve_left fun ⟨j⟩ =>
      id_nonzero (H.obj (e.obj (SuperVec.fermionLine k))) ?_
  rw [← j.hom_inv_id, SuperVec.hom_map_fermionLine_unit_eq_zero k (e ⋙ H) j.hom, zero_comp]

variable [CharZero k]
  {B : Type u₂} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion k B]
  {e' : (SuperVec k).1 ⥤ B} [e'.Braided] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful]

/-- The tensor products over `sVec` of braided equivalent categories are braided equivalent. -/
theorem IsSuperTensorProduct.isBraidedEquivalent
    {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear k Z] [MonoidalCategory Z]
    [BraidedCategory Z] [IsFusion k Z]
    {f : (SuperVec k).1 ⥤ Z} [f.Braided] [f.Additive] [f.Linear k] [f.Full] [f.Faithful]
    {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
    [BraidedCategory P] {P' : Type u₅} [Category.{v} P'] [Preadditive P'] [Linear k P']
    [MonoidalCategory P'] [BraidedCategory P']
    (he : e.essImage = mugerCenter A) (he' : e'.essImage = mugerCenter B)
    (h : IsSuperTensorProduct k e f P) (h' : IsSuperTensorProduct k e' f P')
    (hAB : IsBraidedEquivalent k A B) : IsBraidedEquivalent k P P' := by
  have := h.isFusion k
  have := h'.isFusion k
  obtain ⟨H, _, hH, _⟩ := hAB
  have := hH.additive
  have := hH.linear
  have hd : FPdimCat k A = FPdimCat k B :=
    FPdimCat_eq_of_isTensorEquivalent k ⟨H, inferInstance, hH, inferInstance⟩
  obtain ⟨i, _, _, _, _, _, j, _, _, _, _, _, hc, ⟨p⟩, -⟩ := h'.exists_pair k
  obtain ⟨Ψ, _, _, _, _, _⟩ := h.exists_fullyFaithful_of_pair k (H ⋙ i) j he
    (fun a b => hc (H.obj a) b)
    (i.mapIso (nonempty_map_fermionLine_iso_of_isEquivalence he he' H).some ≪≫ p)
  have h₁ := h.two_mul_FPdimCat k
  have h₂ := h'.two_mul_FPdimCat k
  rw [hd] at h₁
  have : Ψ.EssSurj := essSurj_of_FPdimCat_le k Ψ (by linarith)
  have : Ψ.IsEquivalence := { }
  exact ⟨Ψ, inferInstance, IsTensorFunctor.of_isEquivalence Ψ, inferInstance⟩

open SuperBraidedFusionCat in
/-- **Super Witt equivalence is equality of classes**, for categories with objects in any universe:
the classes are those of braided equivalent categories with objects in the universe above that of
the morphisms. -/
theorem isSuperWittEquivalent_iff_superClass_eq (he : e.essImage = mugerCenter A)
    (he' : e'.essImage = mugerCenter B) {A₀ B₀ : SuperBraidedFusionCat.{v, v} k}
    (hA : IsBraidedEquivalent k A₀.Obj A) (hB : IsBraidedEquivalent k B₀.Obj B) :
    IsSuperWittEquivalent k e e' ↔ superClass A₀ = superClass B₀ := by
  constructor
  · rintro ⟨-, -, Z₁, _, _, _, _, _, _, f₁, _, _, _, _, _, Z₂, _, _, _, _, _, _, f₂, _, _, _, _, _,
      P₁, _, _, _, _, _, P₂, _, _, _, _, _, hZ₁, hZ₂, h₁, h₂, h⟩
    let W₁ : SuperBraidedFusionCat.{v, v} k :=
      ⟨Z₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f₁,
        inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        hZ₁.essImage_eq_mugerCenter⟩
    let W₂ : SuperBraidedFusionCat.{v, v} k :=
      ⟨Z₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f₂,
        inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        hZ₂.essImage_eq_mugerCenter⟩
    obtain ⟨Q₁, k₁⟩ := exists_isSuperTensorProduct A₀ W₁
    obtain ⟨Q₂, k₂⟩ := exists_isSuperTensorProduct B₀ W₂
    have i₁ : IsBraidedEquivalent k Q₁.Obj P₁ :=
      IsSuperTensorProduct.isBraidedEquivalent (essImage_emb_eq_mugerCenter A₀) he k₁ h₁ hA
    have i₂ : IsBraidedEquivalent k Q₂.Obj P₂ :=
      IsSuperTensorProduct.isBraidedEquivalent (essImage_emb_eq_mugerCenter B₀) he' k₂ h₂ hB
    have hC := superClass_eq_mul k₁
    have hD := superClass_eq_mul k₂
    rw [superClass_eq_one (C := W₁) hZ₁, mul_one] at hC
    rw [superClass_eq_one (C := W₂) hZ₂, mul_one] at hD
    rw [← hC, ← hD]
    exact superClass_eq_of_isBraidedEquivalent ((i₁.trans h).trans i₂.symm)
  · intro h
    obtain ⟨-, -, Z₁, _, _, _, _, _, _, f₁, _, _, _, _, _, Z₂, _, _, _, _, _, _, f₂, _, _, _, _, _,
      P₁, _, _, _, _, _, P₂, _, _, _, _, _, hZ₁, hZ₂, h₁, h₂, h⟩ := superClass_eq_iff.1 h
    obtain ⟨Q₁, _, _, _, _, _, -, k₁⟩ := exists_isSuperTensorProduct_of_fusion k f₁ e
      hZ₁.essImage_eq_mugerCenter.le he.le
    obtain ⟨Q₂, _, _, _, _, _, -, k₂⟩ := exists_isSuperTensorProduct_of_fusion k f₂ e'
      hZ₂.essImage_eq_mugerCenter.le he'.le
    have i₁ : IsBraidedEquivalent k P₁ Q₁ := IsSuperTensorProduct.isBraidedEquivalent
      (essImage_emb_eq_mugerCenter A₀) he h₁ k₁.swap hA
    have i₂ : IsBraidedEquivalent k P₂ Q₂ := IsSuperTensorProduct.isBraidedEquivalent
      (essImage_emb_eq_mugerCenter B₀) he' h₂ k₂.swap hB
    exact ⟨he, he', Z₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, f₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Z₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, f₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Q₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      Q₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      hZ₁, hZ₂, k₁.swap, k₂.swap, (i₁.symm.trans h).trans i₂⟩

end Models

end TensorCat
