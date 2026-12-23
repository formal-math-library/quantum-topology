import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Points
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Sign

/-!
# Automorphisms of the tensor product with given signs

On the delooping of a fermion the tensor product has automorphisms that pass the fermion of either
variable with a given sign. Their components are pairs of lines. The 1-morphisms of the first
variable cross the first line with a twist and the second one by the braiding; those of the second
variable cross the first line by the inverse braiding and the second one with a twist.

## Main definitions

* `FurtherProofs.EmergentFermions.TensorCochain`: the twists.
* `FurtherProofs.EmergentFermions.FermionDelooping.tensorTrans`: the automorphism.

## Main result

* `FurtherProofs.EmergentFermions.FermionDelooping.exists_tensorSigns`: automorphisms with given
  signs.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Crossing

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]
  {X X' Y Y' W W' A A' A'' A''' B B' B'' : M}

/-- Two objects cross two lines, one object after the other or one line after the other. -/
theorem crossTensor_crossPair (s : X ⊗ A' ≅ A ⊗ X) (s' : Y ⊗ A'' ≅ A' ⊗ Y) (t : X ⊗ B' ≅ B ⊗ X)
    (t' : Y ⊗ B'' ≅ B' ⊗ Y) :
    crossTensor (crossPair s t) (crossPair s' t') =
      crossPair (crossTensor s s') (crossTensor t t') := by
  ext
  simp only [crossTensor_hom, crossPair_hom]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ s'.hom ▷ B'' ⊗≫ ((X ⊗ A') ◁ t'.hom ≫ s.hom ▷ (B' ⊗ Y)) ⊗≫
        A ◁ t.hom ▷ Y ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

theorem Slides.crossPair {η : X ⟶ Y} {s : X ⊗ A' ≅ A ⊗ X} {s' : Y ⊗ A' ≅ A ⊗ Y}
    {t : X ⊗ B' ≅ B ⊗ X} {t' : Y ⊗ B' ≅ B ⊗ Y} (h : Slides η η s s') (h' : Slides η η t t') :
    Slides η η (EmergentFermions.crossPair s t) (EmergentFermions.crossPair s' t') := by
  unfold Slides at *
  simp only [crossPair_hom]
  calc
    _ = 𝟙 _ ⊗≫ (η ▷ A' ≫ s'.hom) ▷ B' ⊗≫ A ◁ t'.hom ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ s.hom ▷ B' ⊗≫ A ◁ (η ▷ B' ≫ t'.hom) ⊗≫ 𝟙 _ := by
      rw [h]
      monoidal
    _ = _ := by
      rw [h']
      monoidal

variable [BraidedCategory M]

/-- The braiding slides when the second object crosses by the inverse braiding. -/
theorem Slides.braiding_symm (t : Y ⊗ A' ≅ A ⊗ Y') (Z : M) :
    Slides (β_ Y Z).hom (β_ Y' Z).hom (crossTensor t (β_ A' Z).symm)
      (crossTensor (β_ A Z).symm t) := by
  unfold Slides
  have h := BraidedCategory.braiding_naturality_left t.hom Z
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_hom] at h
  rw [← cancel_mono ((α_ A Z Y').inv ≫ (β_ A Z).hom ▷ Y' ≫ (α_ Z A Y').hom)]
  simp only [crossTensor_hom, Category.assoc, Iso.symm_hom, Iso.hom_inv_id_assoc] at h ⊢
  rw [h]
  simp

/-- The interchange slides when the third object crosses by the inverse braiding. -/
theorem Slides.tensorμ_symm {s : X ⊗ A' ≅ A ⊗ X'} {t : Y ⊗ A'' ≅ A' ⊗ Y'} {u : W ⊗ A''' ≅ A'' ⊗ W'}
    (Z : M) :
    Slides (MonoidalCategory.tensorμ X Y Z W) (MonoidalCategory.tensorμ X' Y' Z W')
      (crossTensor (crossTensor s t) (crossTensor (β_ A'' Z).symm u))
      (crossTensor (crossTensor s (β_ A' Z).symm) (crossTensor t u)) :=
  (Slides.associator s t (crossTensor (β_ A'' Z).symm u)).comp <|
    (Slides.whiskerLeft s (Slides.associator t (β_ A'' Z).symm u).inv).comp <|
      (Slides.whiskerLeft s ((Slides.braiding_symm t Z).whiskerRight u)).comp <|
        (Slides.whiskerLeft s (Slides.associator (β_ A' Z).symm t u)).comp
          (Slides.associator s (β_ A' Z).symm (crossTensor t u)).inv

theorem braiding_tensor_right_symm (A X Y : M) :
    (β_ A (X ⊗ Y)).symm = crossTensor (β_ A X).symm (β_ A Y).symm := by
  ext
  simp [BraidedCategory.braiding_tensor_right_inv]

end Crossing

/-- The cochains of an automorphism of the tensor product: the twists, with which its two variables
change the components, and the positions of the elements in their classes. -/
structure TensorCochain {K : Type w} [Group K] (c : CentralInvolution K) where
  /-- The twist of the first variable. -/
  fst : K → K → ZMod 2
  /-- The twist of the second variable. -/
  snd : K → K → ZMod 2
  /-- The position. -/
  position : K → ZMod 2
  fst_shift (e e' : ZMod 2) (k l : K) : fst (c.shift e k) (c.shift e' l) = fst k l
  snd_shift (e e' : ZMod 2) (k l : K) : snd (c.shift e k) (c.shift e' l) = snd k l
  position_shift (e : ZMod 2) (k : K) : position (c.shift e k) = position k + e

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K}

namespace FermionDelooping

open StepDelooping

variable (P : LineCrossing F) (x : TensorCochain c) {k k' k'' l l' l'' : FermionDelooping F c}

section Charges

variable (f : Hom k k') (g : Hom l l') (hz : ¬ IsZero (f.obj ⊗ g.obj))
include hz

theorem exists_charges :
    (∃ e, F.HasCharge e f.obj ∧ k'.elt = c.shift e k.elt) ∧
      ∃ e, F.HasCharge e g.obj ∧ l'.elt = c.shift e l.elt :=
  ⟨f.isStep.resolve_left fun h => hz (isZero_tensor_left h _),
    g.isStep.resolve_left fun h => hz (isZero_tensor_right _ h)⟩

theorem fst_eq : x.fst k'.elt l'.elt = x.fst k.elt l.elt := by
  obtain ⟨⟨e, -, h⟩, e', -, h'⟩ := exists_charges f g hz
  rw [h, h', x.fst_shift]

theorem snd_eq : x.snd k'.elt l'.elt = x.snd k.elt l.elt := by
  obtain ⟨⟨e, -, h⟩, e', -, h'⟩ := exists_charges f g hz
  rw [h, h', x.snd_shift]

theorem carries_fst : F.Carries (x.fst k.elt l.elt) f.obj (x.fst k'.elt l'.elt * x.position k'.elt)
    (x.fst k.elt l.elt * x.position k.elt) := by
  obtain ⟨⟨e, he, h⟩, -⟩ := exists_charges f g hz
  exact .inr ⟨e, he, by rw [fst_eq x f g hz, h, x.position_shift, mul_add]⟩

theorem carries_snd : F.Carries (x.snd k.elt l.elt) g.obj (x.snd k'.elt l'.elt * x.position l'.elt)
    (x.snd k.elt l.elt * x.position l.elt) := by
  obtain ⟨-, e, he, h⟩ := exists_charges f g hz
  exact .inr ⟨e, he, by rw [snd_eq x f g hz, h, x.position_shift, mul_add]⟩

end Charges

/-- The components of the automorphism. -/
abbrev pairLine (k l : FermionDelooping F c) : M :=
  F.line (x.fst k.elt l.elt * x.position k.elt) ⊗ F.line (x.snd k.elt l.elt * x.position l.elt)

theorem isStep_pairLine (k l : FermionDelooping F c) :
    (F.steps c).IsStep (k.elt * l.elt) (k.elt * l.elt) (pairLine x k l) :=
  (F.steps c).comp (isStep_line rfl _) (isStep_line rfl _)

/-- Two objects cross a pair of lines, the first one with a twist at the first line and the second
one with a twist at the second line. -/
def crossLines {b a' a b₂ a₂' a₂ : ZMod 2} (X Y : M) (h : F.Carries b X a' a)
    (h₂ : F.Carries b₂ Y a₂' a₂) :
    (X ⊗ Y) ⊗ (F.line a' ⊗ F.line a₂') ≅ (F.line a ⊗ F.line a₂) ⊗ (X ⊗ Y) :=
  crossPair (crossTensor (P.cross b X h) (β_ (F.line a') Y).symm)
    (crossTensor (β_ X (F.line a₂)) (P.cross b₂ Y h₂))

open Classical in
/-- The naturality of the automorphism. -/
noncomputable def pairSquare (f : Hom k k') (g : Hom l l') :
    (f.obj ⊗ g.obj) ⊗ pairLine x k' l' ≅ pairLine x k l ⊗ (f.obj ⊗ g.obj) :=
  if hz : IsZero (f.obj ⊗ g.obj) then (isZero_tensor_left hz _).iso (isZero_tensor_right _ hz)
  else crossLines P _ _ (carries_fst x f g hz) (carries_snd x f g hz)

theorem pairSquare_natural {f f' : Hom k k'} {g g' : Hom l l'} (η : f.obj ⟶ f'.obj)
    (θ : g.obj ⟶ g'.obj) :
    Slides (η ⊗ₘ θ) (η ⊗ₘ θ) (pairSquare P x f g) (pairSquare P x f' g') := by
  by_cases hz : IsZero (f.obj ⊗ g.obj)
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  by_cases hz' : IsZero (f'.obj ⊗ g'.obj)
  · exact (isZero_tensor_right _ hz').eq_of_tgt _ _
  rw [pairSquare, pairSquare, dif_neg hz, dif_neg hz']
  refine Slides.crossPair ((P.cross_natural η _ _).tensor ?_)
    (Slides.tensor ?_ (P.cross_natural θ _ _)) <;>
  simp [Slides]

theorem pairSquare_comp (f : Hom k k') (f' : Hom k' k'') (g : Hom l l') (g' : Hom l' l'') :
    Slides (tensorμ f.obj f'.obj g.obj g'.obj) (tensorμ f.obj f'.obj g.obj g'.obj)
      (pairSquare P x ⟨f.obj ⊗ f'.obj, (F.steps c).comp f.isStep f'.isStep⟩
        ⟨g.obj ⊗ g'.obj, (F.steps c).comp g.isStep g'.isStep⟩)
      (crossTensor (pairSquare P x f g) (pairSquare P x f' g')) := by
  by_cases hz : IsZero ((f.obj ⊗ f'.obj) ⊗ (g.obj ⊗ g'.obj))
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  have e := interchange f.obj f'.obj g.obj g'.obj
  have hf : ¬ IsZero (f.obj ⊗ g.obj) := fun hf => hz ((isZero_tensor_left hf _).of_iso e)
  have hf' : ¬ IsZero (f'.obj ⊗ g'.obj) := fun hf' => hz ((isZero_tensor_right _ hf').of_iso e)
  have h₁ := fst_eq x f g hf
  have h₂ := snd_eq x f g hf
  have c₁ := carries_fst x f' g' hf'
  have c₂ := carries_snd x f' g' hf'
  rw [pairSquare, pairSquare, pairSquare, dif_neg hz, dif_neg hf, dif_neg hf', crossLines,
    crossLines, crossLines, crossTensor_crossPair]
  refine Slides.crossPair ?_ ?_
  · rw [P.cross_tensor (carries_fst x f g hf) (h₁ ▸ c₁), braiding_tensor_right_symm,
      P.cross_congr h₁ c₁ (h₁ ▸ c₁)]
    exact Slides.tensorμ_symm _
  · rw [P.cross_tensor (carries_snd x f g hf) (h₂ ▸ c₂), braiding_tensor_left,
      P.cross_congr h₂ c₂ (h₂ ▸ c₂)]
    exact Slides.tensorμ _

theorem pairSquare_id (k l : FermionDelooping F c) :
    Slides (λ_ (𝟙_ M)).hom (λ_ (𝟙_ M)).hom
      (pairSquare P x ⟨𝟙_ M, (F.steps c).unit k.elt⟩ ⟨𝟙_ M, (F.steps c).unit l.elt⟩)
      (λ_ _ ≪≫ (ρ_ _).symm) := by
  by_cases hz : IsZero (𝟙_ M ⊗ 𝟙_ M)
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  rw [pairSquare, dif_neg hz, crossLines, P.cross_unit, P.cross_unit]
  unfold Slides
  simp only [Iso.trans_hom, crossPair_hom, crossTensor_hom, braiding_tensorUnit_left, Iso.symm_hom,
    braiding_inv_tensorUnit_right]
  monoidal

/-- **The automorphism of the tensor product.** -/
noncomputable def tensorTrans : ((Pseudofunctor.id (FermionDelooping F c)).prod
    (Pseudofunctor.id (FermionDelooping F c))).comp (tensor (F.steps c)) ⟶
      (tensor (F.steps c)).comp (Pseudofunctor.id _) where
  app k := (⟨pairLine x k.1 k.2, isStep_pairLine x k.1 k.2⟩ : Hom _ _)
  naturality f := homIso (pairSquare P x f.1 f.2)
  naturality_naturality η := pairSquare_natural P x η.1 η.2
  naturality_id k := by
    refine Eq.trans (congrArg (fun z => (pairSquare P x ⟨𝟙_ M, (F.steps c).unit k.1.elt⟩
      ⟨𝟙_ M, (F.steps c).unit k.2.elt⟩).hom ≫ _ ◁ z) (Category.comp_id (obj := M) _))
      ((pairSquare_id P x k.1 k.2).symm.trans (congrArg (· ▷ _ ≫ _) ?_))
    change _ = (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom
    simp
  naturality_comp {k k' k''} f g := by
    have h := pairSquare_comp P x f.1 g.1 f.2 g.2
    unfold Slides at h
    rw [crossTensor_hom] at h
    refine Eq.trans ?_ (h.symm.trans (congrArg (· ▷ pairLine x k''.1 k''.2 ≫ _) (Eq.symm ?_)))
    · exact congrArg (fun z => (pairSquare P x ⟨_, _⟩ ⟨_, _⟩).hom ≫ _ ◁ z)
        (Category.comp_id (obj := M) _)
    · change (𝟙 (Hom.obj f.1 ⊗ Hom.obj g.1) ⊗ₘ 𝟙 (Hom.obj f.2 ⊗ Hom.obj g.2)) ≫ tensorμ _ _ _ _ = _
      rw [id_tensorHom_id, Category.id_comp]

theorem isPseudonaturalEquivalence_tensorTrans :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (tensorTrans P x) := by
  intro k
  let i : pairLine x k.1 k.2 ⊗ pairLine x k.1 k.2 ≅ 𝟙_ M :=
    (F.mul rfl ⊗ᵢ F.mul rfl) ≪≫ F.mul (CharTwo.add_self_eq_zero _) ≪≫ F.unit.symm
  exact ⟨.mkOfAdjointifyCounit
    (g := (⟨pairLine x k.1 k.2, isStep_pairLine x k.1 k.2⟩ : Hom _ _)) (homIso i.symm) (homIso i),
    rfl⟩

/-- Objects that cross lines by the braiding up to signs cross pairs of lines in this way. -/
theorem pairSquare_hom (f : Hom k k) (g : Hom l l) {r r₂ : ℂ}
    (hf : ∀ h, (P.cross (x.fst k.elt l.elt) f.obj h).hom =
      r • (β_ f.obj (F.line (x.fst k.elt l.elt * x.position k.elt))).hom)
    (hg : ∀ h, (P.cross (x.snd k.elt l.elt) g.obj h).hom =
      r₂ • (β_ g.obj (F.line (x.snd k.elt l.elt * x.position l.elt))).hom)
    (hg' : ∀ a, (β_ (F.line a) g.obj).symm = β_ g.obj (F.line a)) :
    (pairSquare P x f g).hom = (r * r₂) • (β_ (f.obj ⊗ g.obj) (pairLine x k l)).hom := by
  by_cases hz : IsZero (f.obj ⊗ g.obj)
  · exact (isZero_tensor_left hz _).eq_of_src _ _
  have h₀ (X A B : M) : β_ X (A ⊗ B) = crossPair (β_ X A) (β_ X B) := by
    ext
    simp [BraidedCategory.braiding_tensor_right_hom]
  rw [pairSquare, dif_neg hz, h₀, braiding_tensor_left, braiding_tensor_left, crossLines, hg']
  simp only [crossPair_hom, crossTensor_hom, hf, hg, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_comm r]

theorem tensorSigns_tensorTrans : TensorSigns (tensorTrans P x) x.fst x.snd where
  first k l := by
    change (pairSquare P x ⟨F.line 1, isStep_line rfl 1⟩ ⟨𝟙_ M, (F.steps c).unit l.elt⟩).hom ≫
      pairLine x k l ◁ (ρ_ (F.line 1)).hom = sign (x.fst k.elt l.elt) •
        ((ρ_ (F.line 1)).hom ▷ pairLine x k l ≫ (β_ (F.line 1) (pairLine x k l)).hom)
    rw [pairSquare_hom P x _ _ (r := sign (x.fst k.elt l.elt * 1)) (r₂ := 1)
      (fun h => P.cross_line h) (fun h => by simp [P.cross_unit]) fun a => by ext; simp,
      mul_one, mul_one, Linear.smul_comp, BraidedCategory.braiding_naturality_left]
  second k l := by
    change (pairSquare P x ⟨𝟙_ M, (F.steps c).unit k.elt⟩ ⟨F.line 1, isStep_line rfl 1⟩).hom ≫
      pairLine x k l ◁ (λ_ (F.line 1)).hom = sign (x.snd k.elt l.elt) •
        ((λ_ (F.line 1)).hom ▷ pairLine x k l ≫ (β_ (F.line 1) (pairLine x k l)).hom)
    rw [pairSquare_hom P x _ _ (r := 1) (r₂ := sign (x.snd k.elt l.elt * 1))
      (fun h => by simp [P.cross_unit]) (fun h => P.cross_line h)
      fun a => Iso.ext (Iso.inv_ext (F.braiding_comp_braiding a 1)),
      mul_one, one_mul, Linear.smul_comp, BraidedCategory.braiding_naturality_left]

end FermionDelooping

open FermionDelooping

variable (F) in
/-- Elements have positions in their classes, which the involution changes. -/
theorem exists_position (hc : c.elt ≠ 1) : ∃ i : K → ZMod 2,
    (∀ e k, i (c.shift e k) = i k + e) ∧ ∀ γ : K ⧸ c.subgroup, i (point F γ).elt = 0 := by
  choose i hi using fun k : FermionDelooping F c =>
    exists_shift_of_cls_eq (y := k) (cls_point (F := F) (cls k))
  refine ⟨fun k => i ⟨k⟩, fun e k => c.eq_of_shift_eq hc ((hi _).symm.trans ?_), fun γ =>
    c.eq_of_shift_eq hc ((Eq.trans ?_ (hi (point F γ)).symm).trans (c.shift_zero _).symm)⟩
  · have h : cls (F := F) ⟨c.shift e k⟩ = cls (F := F) ⟨k⟩ := c.mk_shift e k
    rw [h, ← c.shift_shift]
    exact congrArg (c.shift e) (hi ⟨k⟩)
  · rw [cls_point]

open StepDelooping in
/-- **The tensor product has automorphisms with given signs.** -/
theorem FermionDelooping.exists_tensorSigns (P : LineCrossing F) (hc : c.elt ≠ 1)
    {κ₁ κ₂ : K → K → ZMod 2} (h₁ : ∀ e e' x y, κ₁ (c.shift e x) (c.shift e' y) = κ₁ x y)
    (h₂ : ∀ e e' x y, κ₂ (c.shift e x) (c.shift e' y) = κ₂ x y) :
    ∃ Λ : Bicategory.Equivalence (((Pseudofunctor.id (FermionDelooping F c)).prod
        (Pseudofunctor.id (FermionDelooping F c))).comp (tensor (F.steps c)))
          ((tensor (F.steps c)).comp (Pseudofunctor.id _)), TensorSigns Λ.hom κ₁ κ₂ := by
  obtain ⟨i, hi, -⟩ := exists_position F hc
  exact ⟨StatementNotions.equivalenceOfTrans _
    (isPseudonaturalEquivalence_tensorTrans P ⟨κ₁, κ₂, i, h₁, h₂, fun e k => hi e k⟩),
    tensorSigns_tensorTrans P _⟩

end FurtherProofs.EmergentFermions
