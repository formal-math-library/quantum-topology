import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.InverseLines
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.TwoUnitors

/-!
# Readings of squares

A square in the delooping of a fermion whose lines have charge zero compares its two other sides. We
read it as an isomorphism between their objects. Readings multiply when squares are pasted or
tensored, and the associators are read as the associators of the category.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDelooping.IsRead`

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.IsRead.squareComm_iff`: 2-morphisms of the
  lines compare two squares if the readings agree up to their values.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

section Threads

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]

/-- An isomorphism as a crossing of the unit. -/
def thread {X Y : M} (w : X ≅ Y) : X ⊗ 𝟙_ M ≅ 𝟙_ M ⊗ Y := ρ_ X ≪≫ w ≪≫ (λ_ Y).symm

/-- A crossing of a line is read as an isomorphism if the line is isomorphic to the unit. -/
def Reads {X Y A A' : M} (e' : 𝟙_ M ≅ A') (e : 𝟙_ M ≅ A) (n : X ⊗ A' ≅ A ⊗ Y) (w : X ≅ Y) : Prop :=
  Scales 1 e'.hom e.hom (thread w) n

namespace Reads

variable {X Y Z X' Y' A A' B B' : M} {e' : 𝟙_ M ≅ A'} {e : 𝟙_ M ≅ A} {f' : 𝟙_ M ≅ B'}
  {f : 𝟙_ M ≅ B} {n : X ⊗ A' ≅ A ⊗ Y} {w : X ≅ Y}

variable (e' e n) in
theorem exists_reads : ∃ w, Reads e' e n w := by
  refine ⟨(ρ_ X).symm ≪≫ whiskerLeftIso X e' ≪≫ n ≪≫ whiskerRightIso e.symm Y ≪≫ λ_ Y, ?_⟩
  simp [Reads, Scales, thread]

theorem pair [MonoidalPreadditive M] [MonoidalLinear ℂ M] {m : Y ⊗ B' ≅ B ⊗ Z} {w' : Y ≅ Z}
    (h : Reads e' e n w) (h' : Reads f' f m w') :
    Reads ((λ_ _).symm ≪≫ (e' ⊗ᵢ f')) ((λ_ _).symm ≪≫ (e ⊗ᵢ f)) (crossPair n m) (w ≪≫ w') := by
  have h₀ : Scales (M := M) 1 (λ_ (𝟙_ M)).inv (λ_ (𝟙_ M)).inv (thread (w ≪≫ w'))
      (crossPair (thread w) (thread w')) := by
    unfold Scales
    simp only [one_smul, crossPair_hom, thread, Iso.trans_hom, Iso.symm_hom]
    monoidal
  simpa [Reads] using h₀.comp (Scales.pair h h')

theorem tensor [BraidedCategory M] {m : X' ⊗ B' ≅ B ⊗ Y'} {w' : X' ≅ Y'} (h : Reads e' e n w)
    (h' : Reads f' f m w') : Reads ((λ_ _).symm ≪≫ (e' ⊗ᵢ f')) ((λ_ _).symm ≪≫ (e ⊗ᵢ f))
      (squareTensor n m) (w ⊗ᵢ w') := by
  have h₀ : Scales (M := M) 1 (λ_ (𝟙_ M)).inv (λ_ (𝟙_ M)).inv (thread (w ⊗ᵢ w'))
      (squareTensor (thread w) (thread w')) := by
    unfold Scales
    simp only [one_smul, squareTensor_hom, thread, Iso.trans_hom, Iso.symm_hom, tensorμ, tensorδ,
      braiding_tensorUnit_right, braiding_inv_tensorUnit_left, tensorIso_hom,
      MonoidalCategory.tensorHom_def]
    monoidal
  have hδ : (X ⊗ X') ◁ (e'.hom ⊗ₘ f'.hom) ≫ tensorδ X A' X' B' =
      tensorδ X (𝟙_ M) X' (𝟙_ M) ≫ (X ◁ e'.hom ⊗ₘ X' ◁ f'.hom) := by
    rw [← cancel_epi (interchange X (𝟙_ M) X' (𝟙_ M)).hom,
      ← cancel_mono (interchange X A' X' B').hom]
    simp only [interchange_hom, Category.assoc, tensorδ_tensorμ, Category.comp_id,
      tensorμ_tensorδ_assoc]
    simpa using (tensorμ_natural (𝟙 X) e'.hom (𝟙 X') f'.hom).symm
  have h₁ : Scales 1 (e'.hom ⊗ₘ f'.hom) (e.hom ⊗ₘ f.hom) (squareTensor (thread w) (thread w'))
      (squareTensor n m) := by
    unfold Reads Scales at *
    rw [one_smul] at *
    simp only [squareTensor_hom, Category.assoc]
    rw [reassoc_of% hδ, MonoidalCategory.tensorHom_comp_tensorHom_assoc, h, h',
      ← MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    congr 2
    simpa using tensorμ_natural e.hom (𝟙 Y) f.hom (𝟙 Y')
  simpa [Reads] using h₀.comp h₁

end Reads

end Threads

namespace FermionDelooping

open StepDelooping HigherFusion

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {K : Type w} [Group K] {c : CentralInvolution K} {P : LineCrossing F} {x : AssociatorCochain c}

/-- The isomorphism of a line of charge zero with the unit. -/
def IsUnitOf {A B : FermionDelooping F c} (f : A ⟶ B) [IsLine f] (e : 𝟙_ M ≅ Hom.obj f) : Prop :=
  F.HasValue F.unit (IsLine.iso (f := f)) e.hom 1

namespace IsUnitOf

variable {A B C D : FermionDelooping F c} {f : A ⟶ B} [IsLine f] {e : 𝟙_ M ≅ Hom.obj f}

theorem exists_isUnitOf (h : IsLine.charge f = 0) : ∃ e, IsUnitOf f e :=
  ⟨F.unitIso h ≪≫ IsLine.iso.symm, h.symm, by simp [FermionLines.unitIso]⟩

theorem comp {g : B ⟶ C} [IsLine g] {e₁ : 𝟙_ M ≅ Hom.obj g} (h : IsUnitOf f e)
    (h' : IsUnitOf g e₁) : IsUnitOf (f ≫ g) ((λ_ _).symm ≪≫ (e ⊗ᵢ e₁)) := by
  have := ((FermionLines.HasValue.leftUnitor F.unit).inv (one_mul 1)).comp (h.tensor h')
  rw [one_mul, one_mul] at this
  exact this

theorem tensorHom {g : C ⟶ D} [IsLine g] {e₁ : 𝟙_ M ≅ Hom.obj g} (h : IsUnitOf f e)
    (h' : IsUnitOf g e₁) :
    IsUnitOf ((tensorAssociator P x).tensorHom f g) ((λ_ _).symm ≪≫ (e ⊗ᵢ e₁)) := by
  have := ((FermionLines.HasValue.leftUnitor F.unit).inv (one_mul 1)).comp (h.tensor h')
  rw [one_mul, one_mul] at this
  exact this

theorem id (A : FermionDelooping F c) : IsUnitOf (𝟙 A) (Iso.refl (𝟙_ M)) :=
  FermionLines.HasValue.id F.unit

theorem assocApp (h : x.charge A.elt B.elt C.elt = 0) :
    IsUnitOf ((tensorAssociator P x).assocApp A B C) (F.unitIso h) :=
  ⟨h.symm, (Category.comp_id (F.unitIso h).hom).trans (by simp [FermionLines.unitIso])⟩

end IsUnitOf

/-- A square of lines of charge zero is read as an isomorphism. -/
def IsRead {A B A' B' : FermionDelooping F c} {u : A ⟶ A'} {v : B ⟶ B'} {f : A ⟶ B} {f' : A' ⟶ B'}
    [IsLine f] [IsLine f'] (n : u ≫ f' ≅ f ≫ v) (w : Hom.obj u ≅ Hom.obj v) : Prop :=
  ∃ e' e, IsUnitOf f' e' ∧ IsUnitOf f e ∧ Reads e' e (morIso n) w

namespace IsRead

variable {A B A' B' C C' D D' : FermionDelooping F c} {u : A ⟶ A'} {v : B ⟶ B'} {f : A ⟶ B}
  {f' : A' ⟶ B'} [IsLine f] [IsLine f'] {n : u ≫ f' ≅ f ≫ v} {w : Hom.obj u ≅ Hom.obj v}

theorem exists_isRead (hf : IsLine.charge f = 0) (hf' : IsLine.charge f' = 0) :
    ∃ w, IsRead n w := by
  obtain ⟨e, he⟩ := IsUnitOf.exists_isUnitOf hf
  obtain ⟨e', he'⟩ := IsUnitOf.exists_isUnitOf hf'
  obtain ⟨w, hw⟩ := Reads.exists_reads e' e (morIso n)
  exact ⟨w, e', e, he', he, hw⟩

theorem pasteNat {v' : C ⟶ C'} {g : B ⟶ C} {g' : B' ⟶ C'} [IsLine g] [IsLine g']
    {m : v ≫ g' ≅ g ≫ v'} {w' : Hom.obj v ≅ Hom.obj v'} (h : IsRead n w) (h' : IsRead m w') :
    IsRead (Bicategory.pasteNat n m) (w ≪≫ w') := by
  obtain ⟨e', e, he', he, h⟩ := h
  obtain ⟨d', d, hd', hd, h'⟩ := h'
  exact ⟨_, _, he'.comp hd', he.comp hd, h.pair h'⟩

theorem tensorNat {u' : C ⟶ C'} {v' : D ⟶ D'} {g : C ⟶ D} {g' : C' ⟶ D'} [IsLine g] [IsLine g']
    {m : u' ≫ g' ≅ g ≫ v'} {w' : Hom.obj u' ≅ Hom.obj v'} (h : IsRead n w) (h' : IsRead m w') :
    IsRead ((tensorAssociator P x).tensorNat n m) (w ⊗ᵢ w') := by
  obtain ⟨e', e, he', he, h⟩ := h
  obtain ⟨d', d, hd', hd, h'⟩ := h'
  exact ⟨_, _, he'.tensorHom hd', he.tensorHom hd, h.tensor h'⟩

theorem idNat (u : A ⟶ A') : IsRead (Bicategory.idNat u) (Iso.refl _) := by
  refine ⟨_, _, IsUnitOf.id _, IsUnitOf.id _, ?_⟩
  change _ ◁ 𝟙 (𝟙_ M) ≫ (ρ_ (Hom.obj u)).hom ≫ (λ_ (Hom.obj u)).inv = (1 : ℂ) • _ ≫ 𝟙 (𝟙_ M) ▷ _
  simp [thread]

/-- The readings of isomorphic sides. -/
theorem conj {u₁ : A ⟶ A'} {v₁ : B ⟶ B'} (h : IsRead n w) (i : u₁ ≅ u) (j : v ≅ v₁) :
    IsRead (Bicategory.whiskerRightIso i f' ≪≫ n ≪≫ Bicategory.whiskerLeftIso f j)
      (morIso i ≪≫ w ≪≫ morIso j) := by
  obtain ⟨e', e, he', he, h⟩ := h
  refine ⟨_, _, he', he, ?_⟩
  change _ ◁ e'.hom ≫ mor i.hom ▷ _ ≫ mor n.hom ≫ _ ◁ mor j.hom = (1 : ℂ) • _ ≫ e.hom ▷ _
  have h' : _ ◁ e'.hom ≫ mor n.hom = (1 : ℂ) • _ ≫ e.hom ▷ _ := h
  rw [whisker_exchange_assoc, reassoc_of% h']
  simp only [one_smul, Category.assoc, ← whisker_exchange]
  simp [thread]

/-- 2-morphisms of the lines compare two squares if the readings agree up to their values. -/
theorem squareComm_iff {g : A ⟶ B} {g' : A' ⟶ B'} [IsLine g] [IsLine g'] {m : u ≫ g' ≅ g ≫ v}
    {w' : Hom.obj u ≅ Hom.obj v} {σ : f ⟶ g} {σ' : f' ⟶ g'} {z z' : ℂ} (h : IsRead n w)
    (h' : IsRead m w') (hσ : Value σ z) (hσ' : Value σ' z') :
    Bicategory.SquareComm n m σ σ' ↔ z' • w'.hom = z • w.hom := by
  obtain ⟨e', e, he', he, h⟩ := h
  obtain ⟨d', d, hd', hd, h'⟩ := h'
  have h₁ : e.hom ≫ mor σ = z • d.hom :=
    (FermionLines.HasValue.comp he hσ).eq (by simpa only [mul_comm] using hd.smul z)
  have h₂ : e'.hom ≫ mor σ' = z' • d'.hom :=
    (FermionLines.HasValue.comp he' hσ').eq (by simpa only [mul_comm] using hd'.smul z')
  have h₃ : _ ◁ e'.hom ≫ mor n.hom = (1 : ℂ) • _ ≫ e.hom ▷ _ := h
  have h₄ : _ ◁ d'.hom ≫ mor m.hom = (1 : ℂ) • _ ≫ d.hom ▷ _ := h'
  have h₅ : (ρ_ (Hom.obj u)).hom ≫ (z' • w'.hom) ≫ (λ_ (Hom.obj v)).inv ≫ d.hom ▷ _ =
      _ ◁ e'.hom ≫ _ ◁ mor σ' ≫ mor m.hom := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h₂, MonoidalLinear.whiskerLeft_smul]
    simp only [Linear.smul_comp, h₄]
    simp [thread]
  have h₆ : (ρ_ (Hom.obj u)).hom ≫ (z • w.hom) ≫ (λ_ (Hom.obj v)).inv ≫ d.hom ▷ _ =
      _ ◁ e'.hom ≫ mor n.hom ≫ mor σ ▷ _ := by
    rw [reassoc_of% h₃, one_smul, Category.assoc, ← comp_whiskerRight, h₁,
      MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
    simp [thread]
  refine (cancel_epi (Hom.obj u ◁ e'.hom)).symm.trans ((Eq.congr h₅.symm h₆.symm).trans ?_)
  rw [cancel_epi, cancel_mono]

section Associator

variable {A₁ A₂ A₃ B₁ B₂ B₃ : FermionDelooping F c} (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (f₃ : A₃ ⟶ B₃)
  (h₁ : x.charge A₁.elt A₂.elt A₃.elt = 0) (h₂ : x.charge B₁.elt B₂.elt B₃.elt = 0)
  (hx : x.twist A₁.elt A₂.elt = 0)

include h₁ h₂ hx

theorem assocNat : IsRead ((tensorAssociator P x).assocNat f₁ f₂ f₃)
    (α_ (Hom.obj f₁) (Hom.obj f₂) (Hom.obj f₃)) :=
  ⟨_, _, .assocApp h₂, .assocApp h₁, scales_assocSquare P x f₁ f₂ f₃ h₁ h₂ fun _ =>
    scales_unitCrossing_cross P _ _ _ hx⟩

theorem assocInvNat [I : InverseLines P x] : IsRead ((tensorAssociator P x).assocInvNat f₁ f₂ f₃)
    (α_ (Hom.obj f₁) (Hom.obj f₂) (Hom.obj f₃)).symm := by
  obtain ⟨w, hw⟩ := exists_isRead (n := (tensorAssociator P x).assocInvNat f₁ f₂ f₃)
    ((charge_assocInvApp P x _ _ _).trans h₁) ((charge_assocInvApp P x _ _ _).trans h₂)
  have h := (squareComm_iff (idNat _) ((assocNat (P := P) f₁ f₂ f₃ h₁ h₂ hx).pasteNat hw)
    (I.value_unit _ _ _) (I.value_unit _ _ _)).1
      ((tensorAssociator P x).assocUnitIso_squareComm f₁ f₂ f₃)
  rw [one_smul, one_smul] at h
  have e : w.hom = (α_ (Hom.obj f₁) (Hom.obj f₂) (Hom.obj f₃)).inv :=
    ((Iso.eq_inv_comp (α_ (Hom.obj f₁) (Hom.obj f₂) (Hom.obj f₃))).mpr h).trans (Category.comp_id _)
  exact (Iso.ext e : w = (α_ (Hom.obj f₁) (Hom.obj f₂) (Hom.obj f₃)).symm) ▸ hw

end Associator

theorem unitors (f : A ⟶ B) [IsLine f] (hf : IsLine.charge f = 0) :
    IsRead (Bicategory.leftUnitor f ≪≫ (Bicategory.rightUnitor f).symm) (Iso.refl (𝟙_ M)) := by
  obtain ⟨e, he⟩ := IsUnitOf.exists_isUnitOf hf
  refine ⟨e, e, he, he, ?_⟩
  change 𝟙_ M ◁ e.hom ≫ (λ_ (Hom.obj f)).hom ≫ (ρ_ (Hom.obj f)).inv =
    (1 : ℂ) • ((ρ_ (𝟙_ M)).hom ≫ 𝟙 (𝟙_ M) ≫ (λ_ (𝟙_ M)).inv) ≫ e.hom ▷ 𝟙_ M
  simp [← MonoidalCategory.unitors_equal]

theorem interchange_right (g : A ⟶ A') (f : B ⟶ B') [IsLine f] (hf : IsLine.charge f = 0) :
    IsRead ((tensorAssociator P x).tensorInterchange g f) (Iso.refl (Hom.obj g ⊗ 𝟙_ M)) := by
  have h := (idNat g).tensorNat (P := P) (x := x) (unitors f hf)
  rwa [show (Iso.refl (Hom.obj g) ⊗ᵢ Iso.refl (𝟙_ M)) = Iso.refl _ by ext; simp] at h

theorem interchange_left (f : A ⟶ A') (g : B ⟶ B') [IsLine f] (hf : IsLine.charge f = 0) :
    IsRead ((tensorAssociator P x).tensorInterchange f g).symm (Iso.refl (𝟙_ M ⊗ Hom.obj g)) := by
  have h := (unitors f hf).tensorNat (P := P) (x := x) (idNat g)
  rw [show (Iso.refl (𝟙_ M) ⊗ᵢ Iso.refl (Hom.obj g)) = Iso.refl _ by ext; simp] at h
  have e : ((tensorAssociator P x).tensorInterchange f g).symm = (tensorAssociator P x).tensorNat
      (Bicategory.leftUnitor f ≪≫ (Bicategory.rightUnitor f).symm) (Bicategory.idNat g) := by
    ext
    exact Category.assoc _ _ _
  exact e ▸ h

end IsRead

end FermionDelooping

end FurtherProofs.EmergentFermions
