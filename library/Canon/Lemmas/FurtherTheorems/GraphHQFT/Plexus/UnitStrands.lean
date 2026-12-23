/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.DualBases
import Canon.Lemmas.FurtherTheorems.GraphHQFT.UnitGraph

/-!
# Strands coloured by the unit object

In the state sum of a plexus, a strand whose colour is the unit object does nothing: every morphism
along it is a multiple of the isomorphism that adds the strand to an object.

## Main definitions

* `FurtherTheory.GraphHQFT.pad`: the isomorphism that adds a strand to an object.
* `FurtherTheory.GraphHQFT.unitCrossing`: the crossings of a strand with the colour of the unit
  object.

## Main results

* `FurtherTheory.GraphHQFT.passFront_eq`, `FurtherTheory.GraphHQFT.passBack_eq`: at a switch the
  states of both triangles agree.
* `FurtherTheory.GraphHQFT.exists_fromMiddle`: in the middle of an arc there is one state.
* `FurtherTheory.GraphHQFT.couponWeight_pad`: the weight of a coupon.
-/

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe w v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T T' : C} (t : T ≅ 𝟙_ C)
  (t' : T' ≅ 𝟙_ C)

/-- A strand beside an object, with a colour isomorphic to the unit object. -/
def pad (X : C) : X ≅ T ⊗ X :=
  (λ_ X).symm ≪≫ whiskerRightIso t.symm X

@[reassoc]
theorem pad_naturality {X Y : C} (f : X ⟶ Y) :
    (pad t X).hom ≫ T ◁ f = f ≫ (pad t Y).hom := by
  simp [pad, ← whisker_exchange]

@[reassoc]
theorem pad_whiskerRight (X Y : C) :
    (pad t X).hom ▷ Y ≫ (α_ T X Y).hom = (pad t (X ⊗ Y)).hom := by
  simp [pad]

@[reassoc]
theorem whiskerLeft_pad (A X : C) :
    A ◁ (pad t X).hom ≫ (α_ A T X).inv ≫ (A ◁ t.hom ≫ (ρ_ A).hom ≫ (pad t' A).hom) ▷ X ≫
      (α_ T' A X).hom = (pad t' (A ⊗ X)).hom := by
  have h := pad_whiskerRight t' A X
  simp only [comp_whiskerRight, Category.assoc] at h ⊢
  rw [h]
  have h' : A ◁ (pad t X).hom ≫ (α_ A T X).inv ≫ (A ◁ t.hom) ▷ X ≫ (ρ_ A).hom ▷ X = 𝟙 _ := by
    simp [pad, ← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight]
  rw [reassoc_of% h']

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] (F : D ⥤ C) [F.Monoidal]

/-- The image of an object isomorphic to the unit object. -/
def mapUnit {A : D} (u : A ≅ 𝟙_ D) : F.obj A ≅ 𝟙_ C :=
  F.mapIso u ≪≫ (εIso F).symm

/-- Two strands with colours isomorphic to the unit object are one. -/
theorem pad_tensor {A B : D} (u : A ≅ 𝟙_ D) (v : B ≅ 𝟙_ D) (X : C) :
    (pad (mapUnit F u) X).hom ≫ F.obj A ◁ (pad (mapUnit F v) X).hom ≫ (α_ _ _ _).inv ≫
      μ F A B ▷ X = (pad (mapUnit F ((u ⊗ᵢ v) ≪≫ λ_ (𝟙_ D))) X).hom := by
  have h : (λ_ (𝟙_ C)).inv ≫ ((mapUnit F u).inv ⊗ₘ (mapUnit F v).inv) ≫ μ F A B =
      (mapUnit F ((u ⊗ᵢ v) ≪≫ λ_ (𝟙_ D))).inv := by
    have h' : (λ_ (𝟙_ C)).inv ≫ (ε F ⊗ₘ ε F) ≫ μ F (𝟙_ D) (𝟙_ D) =
        ε F ≫ F.map (λ_ (𝟙_ D)).inv := by
      rw [MonoidalCategory.tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc,
        left_unitality_inv]
    simp only [mapUnit, Iso.trans_inv, Iso.symm_inv, εIso_hom, Functor.mapIso_inv, tensorIso_inv,
      Functor.map_comp, ← tensorHom_comp_tensorHom, Category.assoc, μ_natural]
    rw [reassoc_of% h']
  rw [pad, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
  simp only [pad, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, ← h]
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- Two strands with colours isomorphic to the unit object are one. -/
theorem pad_tensor_inv {A B : D} (u : A ≅ 𝟙_ D) (v : B ≅ 𝟙_ D) (X : C) :
    δ F A B ▷ X ≫ (α_ _ _ _).hom ≫ F.obj A ◁ (pad (mapUnit F v) X).inv ≫
      (pad (mapUnit F u) X).inv = (pad (mapUnit F ((u ⊗ᵢ v) ≪≫ λ_ (𝟙_ D))) X).inv := by
  rw [← cancel_epi (pad (mapUnit F ((u ⊗ᵢ v) ≪≫ λ_ (𝟙_ D))) X).hom, Iso.hom_inv_id, ← pad_tensor]
  simp [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]

section Linear

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- A row of strands isomorphic to the unit object. -/
theorem row_pad (X : C) : ∀ {m : ℕ} {A : Fin m → D} (u : ∀ l, A l ≅ 𝟙_ D) (a : Fin m → k),
    row F A (fun _ => X) (fun l => a l • (pad (mapUnit F (u l)) X).hom) =
      (∏ l, a l) • (pad (mapUnit F (tensorUnit u)) X).hom
  | 0, _, u, a => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    change (λ_ X).inv ≫ ε F ▷ X = (λ_ X).inv ≫ (ε F ≫ F.map (𝟙 (𝟙_ D))) ▷ X
    rw [F.map_id, Category.comp_id]
  | m + 1, A, u, a => by
    change (a 0 • (pad (mapUnit F (u 0)) X).hom) ≫ F.obj (A 0) ◁ row F (fun l => A l.succ)
      (fun _ => X) (fun l => a l.succ • (pad (mapUnit F (u l.succ)) X).hom) ≫
        (α_ _ _ _).inv ≫ μ F _ _ ▷ _ = _
    rw [row_pad X (fun l => u l.succ), Fin.prod_univ_succ, mul_smul]
    simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul]
    rw [smul_comm]
    exact congrArg _ (congrArg _ (pad_tensor F (u 0) (tensorUnit fun l => u l.succ) X))

/-- A row of strands isomorphic to the unit object. -/
theorem corow_pad (X : C) : ∀ {m : ℕ} {A : Fin m → D} (u : ∀ l, A l ≅ 𝟙_ D) (a : Fin m → k),
    corow F A (fun _ => X) (fun l => a l • (pad (mapUnit F (u l)) X).inv) =
      (∏ l, a l) • (pad (mapUnit F (tensorUnit u)) X).inv
  | 0, _, u, a => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    change η F ▷ X ≫ (λ_ X).hom = (F.map (𝟙 (𝟙_ D)) ≫ η F) ▷ X ≫ (λ_ X).hom
    rw [F.map_id, Category.id_comp]
  | m + 1, A, u, a => by
    change δ F _ _ ▷ _ ≫ (α_ _ _ _).hom ≫ F.obj (A 0) ◁ corow F (fun l => A l.succ)
      (fun _ => X) (fun l => a l.succ • (pad (mapUnit F (u l.succ)) X).inv) ≫
        (a 0 • (pad (mapUnit F (u 0)) X).inv) = _
    rw [corow_pad X (fun l => u l.succ), Fin.prod_univ_succ, mul_smul]
    simp only [Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul]
    exact congrArg _ (congrArg _ (pad_tensor_inv F (u 0) (tensorUnit fun l => u l.succ) X))

end Linear

section Signed

variable [RightRigidCategory D] [PivotalCategoryB D]

/-- The evaluation of the unit object is canonical. -/
theorem cap_unit : ∀ e : Bool, cap (𝟙_ D) e =
    ((signedUnit (e != true) ⊗ᵢ signedUnit (e != false)) ≪≫ λ_ (𝟙_ D)).hom
  | true => by
    change ε_ (𝟙_ D) (StringNet.unitDual D) =
      ((StringNet.unitDualIso D).hom ⊗ₘ 𝟙 (𝟙_ D)) ≫ (λ_ (𝟙_ D)).hom
    rw [tensorHom_id, ← StringNet.unitDualIso_hom_whiskerRight_comp, unitors_equal]
  | false => by
    change StringNet.pivotalEvaluation (𝟙_ D) =
      (𝟙 (𝟙_ D) ⊗ₘ (StringNet.unitDualIso D).hom) ≫ (λ_ (𝟙_ D)).hom
    rw [id_tensorHom, StringNet.pivotalEvaluation_unit, leftUnitor_naturality]

/-- The strand of an output. -/
theorem asOutput_pad (e : Bool) (X : C) :
    asOutput F (𝟙_ D) e (pad (mapUnit F (signedUnit (e != false))) X).hom =
      (pad (mapUnit F (signedUnit (e != true))) X).inv := by
  rw [← cancel_epi (pad (mapUnit F (signedUnit (e != true))) X).hom, Iso.hom_inv_id, asOutput,
    cap_unit]
  have h := congrArg (· ≫ (pad (mapUnit F ((signedUnit (e != true) ⊗ᵢ signedUnit (e != false)) ≪≫
    λ_ (𝟙_ D))) X).inv) (pad_tensor F (signedUnit (e != true)) (signedUnit (e != false)) X)
  simp only [Iso.hom_inv_id, Category.assoc] at h
  rw [← h]
  simp [pad, mapUnit]

end Signed

end Monoidal

section Hom

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {T T' : C} (t : T ≅ 𝟙_ C) (t' : T' ≅ 𝟙_ C)

/-- A strand with the colour of the unit object passes behind a face. -/
theorem passFront_pad (a : k) {A L : C} (L' R' : C) (s : Bool → ℕ) :
    passFront k (a • (pad t L).hom) L' R' s (A ◁ t.hom ≫ (ρ_ A).hom ≫ (pad t' A).hom) =
      a • (vec k L' (A ⊗ L) (s true) ≫ covec k R' (A ⊗ L) (s false)) ≫ (pad t' R').hom := by
  have h := whiskerLeft_pad_assoc t t' A L (T' ◁ covec k R' (A ⊗ L) (s false))
  rw [pad_naturality] at h
  simp only [passFront, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    Category.assoc]
  rw [h]

/-- A strand with the colour of the unit object passes in front of a face. -/
theorem passBack_pad (a : k) (A : C) {L : C} (L' R' : C) (s : Bool → ℕ) :
    passBack k A (a • (pad t L).hom) L' R' s =
      a • (vec k L' (L ⊗ A) (s true) ≫ covec k R' (L ⊗ A) (s false)) ≫ (pad t R').hom := by
  simp only [passBack, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.assoc]
  rw [pad_whiskerRight_assoc, pad_naturality]

variable {k}

/-- The states of a rim pair to one or zero. -/
theorem sphericalTrace_vec_comp_covec (hC : IsNonDegenerate C) (X Y : C) (a b : ℕ) :
    StateSum.sphericalTrace k X (vec k X Y a ≫ covec k X Y b) =
      if a = b ∧ a < Module.finrank k (X ⟶ Y) then 1 else 0 := by
  by_cases ha : a < Module.finrank k (X ⟶ Y)
  · by_cases hb : b < Module.finrank k (X ⟶ Y)
    · rw [sphericalTrace_vec_covec hC X Y ha hb]
      simp [ha]
    · rw [covec_eq_zero (not_lt.1 hb), Limits.comp_zero, map_zero, if_neg]
      rintro ⟨rfl, -⟩
      exact hb ha
  · rw [vec_eq_zero (not_lt.1 ha), Limits.zero_comp, map_zero, if_neg fun h => ha h.2]

section Simple

variable (hC : IsNonDegenerate C) {X : C} (hX : IsSimpleObject k X)

include hC hX

/-- Simple objects have non-zero dimension. -/
theorem sphericalTrace_id_ne_zero : StateSum.sphericalTrace k X (𝟙 X) ≠ 0 := fun h0 => by
  have h := (bijective_tracePairing (k := k) hC X X).1 (a₁ := 𝟙 X) (a₂ := 0) <|
    LinearMap.ext fun g => by
      obtain ⟨a, rfl⟩ := hX.exists_smul_id_eq g
      simp [StateSum.tracePairing_apply, h0]
  exact hX.id_ne_zero h

/-- An endomorphism of a simple object is a scalar, given by its trace. -/
theorem eq_smul_id (f : X ⟶ X) :
    f = (StateSum.sphericalTrace k X f / StateSum.sphericalTrace k X (𝟙 X)) • 𝟙 X := by
  obtain ⟨a, rfl⟩ := hX.exists_smul_id_eq f
  rw [map_smul, smul_eq_mul, mul_div_cancel_right₀ _ (sphericalTrace_id_ne_zero hC hX)]

/-- The composite of two states at a rim of a simple object. -/
theorem vec_comp_covec (Y : C) (a b : ℕ) : vec k X Y a ≫ covec k X Y b =
    (if a = b ∧ a < Module.finrank k (X ⟶ Y) then (StateSum.sphericalTrace k X (𝟙 X))⁻¹ else 0) •
      𝟙 X := by
  rw [eq_smul_id hC hX (vec k X Y a ≫ covec k X Y b), sphericalTrace_vec_comp_covec hC]
  split_ifs <;> simp

/-- At a switch both states agree. -/
theorem passFront_eq {T' : C} (t' : T' ≅ 𝟙_ C) (a : k) (A L : C) (s : Bool → ℕ) :
    passFront k (a • (pad t L).hom) X X s (A ◁ t.hom ≫ (ρ_ A).hom ≫ (pad t' A).hom) =
      (a * if s true = s false ∧ s true < Module.finrank k (X ⟶ A ⊗ L)
        then (StateSum.sphericalTrace k X (𝟙 X))⁻¹ else 0) • (pad t' X).hom := by
  rw [passFront_pad, vec_comp_covec hC hX, Linear.smul_comp, Category.id_comp, smul_smul]

/-- At a switch both states agree. -/
theorem passBack_eq (a : k) (A L : C) (s : Bool → ℕ) :
    passBack k A (a • (pad t L).hom) X X s =
      (a * if s true = s false ∧ s true < Module.finrank k (X ⟶ L ⊗ A)
        then (StateSum.sphericalTrace k X (𝟙 X))⁻¹ else 0) • (pad t X).hom := by
  rw [passBack_pad, vec_comp_covec hC hX, Linear.smul_comp, Category.id_comp, smul_smul]

/-- A strand with the colour of the unit object beside a simple object has one state. -/
theorem exists_coefficient : ∃ a : k, a ≠ 0 ∧
    (∀ n, vec k X (T ⊗ X) n = if n = 0 then a • (pad t X).hom else 0) ∧
    ∀ n, covec k X (T ⊗ X) n =
      if n = 0 then (a * StateSum.sphericalTrace k X (𝟙 X))⁻¹ • (pad t X).inv else 0 := by
  have := IsAdditiveSpherical.finite_hom (k := k) X (T ⊗ X)
  have hr : Module.finrank k (X ⟶ T ⊗ X) = 1 := by
    rw [← (Linear.homCongr k (Iso.refl X) (pad t X)).finrank_eq]
    exact (LinearEquiv.ofBijective (Algebra.linearMap k (End X)) hX).finrank_eq.symm.trans
      (Module.finrank_self k)
  obtain ⟨a, ha⟩ := hX.exists_smul_id_eq (vec k X (T ⊗ X) 0 ≫ (pad t X).inv)
  obtain ⟨b, hb⟩ := hX.exists_smul_id_eq ((pad t X).hom ≫ covec k X (T ⊗ X) 0)
  replace ha : vec k X (T ⊗ X) 0 = a • (pad t X).hom := by
    rw [← cancel_mono (pad t X).inv, Linear.smul_comp, Iso.hom_inv_id, ha]
  replace hb : covec k X (T ⊗ X) 0 = b • (pad t X).inv := by
    rw [← cancel_epi (pad t X).hom, Linear.comp_smul, Iso.hom_inv_id, hb]
  have h := sphericalTrace_vec_comp_covec (k := k) hC X (T ⊗ X) 0 0
  rw [if_pos ⟨rfl, by simp [hr]⟩, ha, hb, Linear.smul_comp, Linear.comp_smul, Iso.hom_inv_id,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (h ▸ one_ne_zero)
  refine ⟨a, ha0, fun n => ?_, fun n => ?_⟩
  · split_ifs with hn
    · rw [hn, ha]
    · exact vec_eq_zero (by omega)
  · split_ifs with hn
    · rw [hn, hb, ← eq_inv_of_mul_eq_one_right (a := a * StateSum.sphericalTrace k X (𝟙 X))
        (b := b) (by rw [← h]; ring)]
    · exact covec_eq_zero (by omega)

end Simple

include t

omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- Between objects without morphisms there are none along a strand. -/
theorem eq_zero_of_pad {X Y : C} (h : ∀ f : X ⟶ Y, f = 0) (f : X ⟶ T ⊗ Y) : f = 0 := by
  rw [← cancel_mono (pad t Y).inv, h (_ ≫ _), Limits.zero_comp]

omit t

section Functor

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal]

omit [IsAdditiveSpherical k C] [RightRigidCategory C] [PivotalCategoryB C]
  [RightRigidCategory D] [PivotalCategoryB D] in
/-- Two strands with colours isomorphic to the unit object, one of which ends, are one. -/
theorem turn_pad {A B : D} (u : A ≅ 𝟙_ D) (v : B ≅ 𝟙_ D) {X : C} {a : k} {w : 𝟙_ D ⟶ A ⊗ B}
    (hw : w = ((u ⊗ᵢ v) ≪≫ λ_ (𝟙_ D)).inv) {g : F.obj B ⊗ X ⟶ X}
    (hg : g = a • (pad (mapUnit F v) X).inv) :
    (λ_ X).inv ≫ (ε F ≫ F.map w ≫ δ F A B) ▷ X ≫ (α_ _ _ _).hom ≫ F.obj A ◁ g =
      a • (pad (mapUnit F u) X).hom := by
  rw [hg, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul]
  refine congrArg _ ?_
  have h : (λ_ X).inv ≫ (ε F ≫ F.map w) ▷ X ≫
      (pad (mapUnit F ((u ⊗ᵢ v) ≪≫ λ_ (𝟙_ D))) X).inv = 𝟙 X := by
    rw [hw, ← Iso.hom_inv_id (pad (mapUnit F ((u ⊗ᵢ v) ≪≫ λ_ (𝟙_ D))) X), ← Category.assoc]
    rfl
  rw [← cancel_mono (pad (mapUnit F u) X).inv, Iso.hom_inv_id, ← h, ← pad_tensor_inv]
  simp

/-- A strand with the colour of the unit object that leaves the middle of an arc. -/
theorem fromMiddle_false {X : C} {n : ℕ} {a : k}
    (h : covec k X (F.obj (𝟙_ D) ⊗ X) n = a • (pad (mapUnit F (signedUnit true)) X).inv) :
    fromMiddle k F (𝟙_ D) n X X false = a • (pad (mapUnit F (signedUnit false)) X).hom := by
  refine turn_pad F (signedUnit (D := D) false) (signedUnit true)
    (w := StringNet.pivotalCoevaluation (𝟙_ D)) ?_ h
  change _ = (λ_ (𝟙_ D)).inv ≫ ((StringNet.unitDualIso D).inv ⊗ₘ 𝟙 (𝟙_ D))
  rw [tensorHom_id, unitors_inv_equal, ← StringNet.pivotalCoevaluation_unit, Category.assoc,
    ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

/-- The states in the middle of an arc with the colour of the unit object. -/
theorem exists_fromMiddle (hC : IsNonDegenerate C) {X : C} (hX : IsSimpleObject k X) :
    ∃ a : Bool → k, a true * a false = (StateSum.sphericalTrace k X (𝟙 X))⁻¹ ∧
      ∀ n e, fromMiddle k F (𝟙_ D) n X X e =
        if n = 0 then a e • (pad (mapUnit F (signedUnit (e != false))) X).hom else 0 := by
  obtain ⟨a, ha, h, h'⟩ := exists_coefficient (mapUnit F (signedUnit (D := D) true)) hC hX
  refine ⟨fun e => if e then a else (a * StateSum.sphericalTrace k X (𝟙 X))⁻¹, ?_, fun n e => ?_⟩
  · exact (congrArg _ (mul_inv ..)).trans (mul_inv_cancel_left₀ ha _)
  · cases e
    · refine (fromMiddle_false F
        (a := if n = 0 then (a * StateSum.sphericalTrace k X (𝟙 X))⁻¹ else 0)
        ((h' n).trans ?_)).trans ?_ <;> rw [ite_smul, zero_smul]
      rfl
    · exact h n

variable (D) in
/-- A strand with the colour of the unit object goes behind a face. -/
def unitCrossing (b : Bool) (A : C) :
    A ⊗ F.obj (signed b (𝟙_ D)) ⟶ F.obj (signed b (𝟙_ D)) ⊗ A :=
  A ◁ (mapUnit F (signedUnit b)).hom ≫ (ρ_ A).hom ≫ (pad (mapUnit F (signedUnit b)) A).hom

omit [RightRigidCategory D] [PivotalCategoryB D] in
/-- The weight of a coupon with strands isomorphic to the unit object. -/
theorem couponWeight_pad {m n : ℕ} {A : Fin m → D} {B : Fin n → D} (u : ∀ l, A l ≅ 𝟙_ D)
    (u' : ∀ l, B l ≅ 𝟙_ D) (X : C) (a : Fin m → k) (b : Fin n → k) :
    couponWeight k F ((tensorUnit u).hom ≫ (tensorUnit u').inv) (fun _ => X) (fun _ => X)
        (fun l => a l • (pad (mapUnit F (u l)) X).hom)
        (fun l => b l • (pad (mapUnit F (u' l)) X).inv) =
      (∏ l, a l) * (∏ l, b l) * StateSum.sphericalTrace k X (𝟙 X) := by
  have h : (pad (mapUnit F (tensorUnit u)) X).hom ≫
      F.map ((tensorUnit u).hom ≫ (tensorUnit u').inv) ▷ X =
        (pad (mapUnit F (tensorUnit u')) X).hom := by
    simp [pad, mapUnit, ← Functor.map_comp, ← comp_whiskerRight]
  refine (dif_pos ⟨rfl, rfl⟩).trans ?_
  rw [row_pad, corow_pad, mul_assoc, ← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul,
    eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id]
  beta_reduce
  rw [Linear.smul_comp, reassoc_of% h, Linear.comp_smul, Iso.hom_inv_id]

end Functor

end Hom

end FurtherTheory.GraphHQFT
