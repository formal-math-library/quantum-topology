/-
Unit squares between trivialised 1-morphisms.
-/
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.TensorMonoidalityCore

/-!
# Unit squares between trivialised 1-morphisms

A square `S : t ≫ w ≅ u ≫ t'` between trivialised 1-morphisms `t`, `t'` is the inverse of a unit
square along a 2-morphism `u ⟶ w`. These squares are closed under the pastings by which the cells of
the Drinfeld centre of the endofunctors of a module 2-category are read, and trivialised 2-morphisms
commute with two of them along the same 2-morphism.

* `FurtherProofs.EmergentFermions.core_legsComm_of_isUnitSquare`: trivialised 2-morphisms.
* `FurtherProofs.EmergentFermions.core_isUnitSquare_compOver`: composites.
* `FurtherProofs.EmergentFermions.core_isUnitSquare_tensor`: tensor products.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

section Sides

variable {o o' : Q} {u w x : o ⟶ o'} {t s : o ⟶ o} {t' s' : o' ⟶ o'} {S : t ≫ w ≅ u ≫ t'}
  {κ : u ⟶ w} {e : t ≅ 𝟙 o} {e' : t' ≅ 𝟙 o'}

/-- Trivialised 2-morphisms commute with unit squares along the same 2-morphism. -/
theorem core_legsComm_of_isUnitSquare {T : s ≫ w ≅ u ≫ s'} {f : s ≅ 𝟙 o} {f' : s' ≅ 𝟙 o'}
    {η : t ⟶ s} {θ : t' ⟶ s'} (hS : IsUnitSquare S.inv κ e e') (hT : IsUnitSquare T.inv κ f f')
    (hη : IsTriv η e f) (hθ : IsTriv θ e' f') : LegsComm S T η θ := by
  have hη' : η = (e ≪≫ f.symm).hom := (Iso.eq_comp_inv _).2 hη
  have hθ' : θ = (e' ≪≫ f'.symm).hom := (Iso.eq_comp_inv _).2 hθ
  have hn := hS.natural hT
  rw [← hη', ← hθ', Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq] at hn
  exact hn.symm

/-- Unit squares on top of each other. -/
theorem core_isUnitSquare_sqVPaste {T : s ≫ x ≅ w ≫ s'} {κ₂ : w ⟶ x} {f : s ≅ 𝟙 o} {f' : s' ≅ 𝟙 o'}
    (hS : IsUnitSquare S.inv κ e e') (hT : IsUnitSquare T.inv κ₂ f f') :
    IsUnitSquare (sqVPaste S T).inv (κ ≫ κ₂) (trivComp e f) (trivComp e' f') :=
  (IsUnitSquare.paste (n := S.symm) (n₂ := T.symm) hS hT).of_eq
    (congrArg Iso.hom (sqVPaste_symm S T)) rfl

/-- Unit squares next to each other. -/
theorem core_isUnitSquare_pasteNat {o₂ : Q} {u₂ w₂ : o' ⟶ o₂} {t'' : o₂ ⟶ o₂}
    {T : t' ≫ w₂ ≅ u₂ ≫ t''} {κ₂ : u₂ ⟶ w₂} {e'' : t'' ≅ 𝟙 o₂} (hS : IsUnitSquare S.inv κ e e')
    (hT : IsUnitSquare T.inv κ₂ e' e'') :
    IsUnitSquare (pasteNat S T).inv (κ ▷ u₂ ≫ w ◁ κ₂) e e'' := by
  unfold IsUnitSquare at *
  have hI : (pasteNat S T).inv = 𝟙 _ ⊗≫ u ◁ T.inv ⊗≫ S.inv ▷ w₂ ⊗≫ 𝟙 _ := by
    simp only [pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
    bicategory
  rw [hI]
  calc
    _ = 𝟙 _ ⊗≫ u ◁ T.inv ⊗≫ (S.inv ≫ e.hom ▷ w ≫ (λ_ w).hom) ▷ w₂ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ u ◁ (T.inv ≫ e'.hom ▷ w₂ ≫ (λ_ w₂).hom) ⊗≫ κ ▷ w₂ ⊗≫ 𝟙 _ := by
      rw [hS]
      bicategory
    _ = 𝟙 _ ⊗≫ u ◁ u₂ ◁ e''.hom ⊗≫ (u ◁ κ₂ ≫ κ ▷ w₂) ⊗≫ 𝟙 _ := by
      rw [hT]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- A side of a unit square replaced along a trivialised isomorphism. -/
theorem core_isUnitSquare_side {μ : s' ≅ t'} {f' : s' ≅ 𝟙 o'} (hS : IsUnitSquare S.inv κ e e')
    (hμ : IsTriv μ.hom f' e') : IsUnitSquare (S ≪≫ whiskerLeftIso u μ.symm).inv κ e f' := by
  have hμ' : μ.hom ≫ e'.hom = f'.hom := hμ
  unfold IsUnitSquare at *
  simp only [Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv, Category.assoc]
  rw [hS, ← hμ', whiskerLeft_comp_assoc]

/-- The ends of a unit square replaced along isomorphisms. -/
theorem core_isUnitSquare_ends {F F' : o ⟶ o'} (hS : IsUnitSquare S.inv κ e e') (R : F ≅ u)
    (R' : F' ≅ w) :
    IsUnitSquare (whiskerLeftIso t R' ≪≫ S ≪≫ whiskerRightIso R.symm t').inv
      (R.hom ≫ κ ≫ R'.inv) e e' := by
  unfold IsUnitSquare at *
  have h := congrArg (fun z => R.hom ▷ t' ≫ z ≫ R'.inv) hS
  simp only [Category.assoc] at h
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv, Category.assoc,
    whisker_exchange_assoc, leftUnitor_naturality]
  rw [h, ← whisker_exchange_assoc, rightUnitor_naturality_assoc]

end Sides

section Images

variable (K : P ⥤ᵖ Q)

/-- The image of a unit square. -/
theorem core_isUnitSquare_mapSquare {p q : P} {u w : p ⟶ q} {t : p ⟶ p} {t' : q ⟶ q}
    {S : t ≫ w ≅ u ≫ t'} {κ : u ⟶ w} {e : t ≅ 𝟙 p} {e' : t' ≅ 𝟙 q} (h : IsUnitSquare S.inv κ e e') :
    IsUnitSquare (K.mapSquare S).inv (K.map₂ κ) (trivMap K e) (trivMap K e') :=
  (IsUnitSquare.map K (n := S.symm) h).of_eq
    (congrArg Iso.hom (Pseudofunctor.mapSquare_symm K S).symm) rfl

variable {o : Q} {c : P}

/-- The image of an identity is trivialised by the unit constraint. -/
theorem core_trivMap_refl (c : P) : trivMap K (Iso.refl (𝟙 c)) = K.mapId c :=
  Iso.ext ((congrArg (· ≫ (K.mapId c).hom) (K.map₂_id (𝟙 c))).trans (Category.id_comp _))

/-- An identity square is a unit square. -/
theorem core_isUnitSquare_idOver (E : o ⟶ K.obj c) :
    IsUnitSquare (K.idOver E).inv (𝟙 E) (Iso.refl (𝟙 o)) (trivMap K (Iso.refl (𝟙 c))) := by
  rw [IsUnitSquare, core_trivMap_refl]
  simp [Pseudofunctor.idOver]

/-- An identity square with replaced ends is a unit square. -/
theorem core_isUnitSquare_conj {E F F' : o ⟶ K.obj c} (L : F ≅ E) (R : F' ≅ E) :
    IsUnitSquare (conjSquare (K.idOver E) L.symm R.symm).inv (L.hom ≫ R.inv) (Iso.refl (𝟙 o))
      (trivMap K (Iso.refl (𝟙 c))) :=
  (core_isUnitSquare_ends (core_isUnitSquare_idOver K E) L R).of_eq rfl (by rw [Category.id_comp])

/-- Composites of unit squares. -/
theorem core_isUnitSquare_compOver {E E' E'' : o ⟶ K.obj c} {p q : o ⟶ o} {p' q' : c ⟶ c}
    {S : p ≫ E' ≅ E ≫ K.map p'} {T : q ≫ E'' ≅ E' ≫ K.map q'} {κ : E ⟶ E'} {κ₂ : E' ⟶ E''}
    {e : p ≅ 𝟙 o} {f : q ≅ 𝟙 o} {e' : p' ≅ 𝟙 c} {f' : q' ≅ 𝟙 c}
    (hS : IsUnitSquare S.inv κ e (trivMap K e')) (hT : IsUnitSquare T.inv κ₂ f (trivMap K f')) :
    IsUnitSquare (K.compOver S T).inv (κ ≫ κ₂) (trivComp e f) (trivMap K (trivComp e' f')) :=
  core_isUnitSquare_side (core_isUnitSquare_sqVPaste hS hT) (IsTriv.mapComp_hom K)

end Images

/-- The inverse naturality of a transformation of composites at a trivialised 1-morphism. -/
theorem core_isUnitSquare_naturality {F G F' G' : P ⥤ᵖ P} (ξ : F.comp G ⟶ F'.comp G') {p : P}
    {t : p ⟶ p} (e : t ≅ 𝟙 p) :
    IsUnitSquare (ξ.naturality t).inv (𝟙 (ξ.app p)) (trivMap G (trivMap F e))
      (trivMap G' (trivMap F' e)) := by
  rw [← trivMap_comp, ← trivMap_comp]
  exact (Iso.inv_comp_eq _).2 ((naturality_trivMap ξ e).symm.trans
    (congrArg (fun z => _ ≫ _ ◁ _ ≫ z) (Category.comp_id _).symm))

/-- The square over a tensor product of two trivialised 1-morphisms. -/
theorem core_isUnitSquare_tensor {o o₁ o₂ : Q} {E E' : o ⟶ o₁} {H H' : o₁ ⟶ o₂} {F F' : o ⟶ o₂}
    {t₁ t₃ : o ⟶ o} {t₂ t₄ : o₁ ⟶ o₁} {t₅ t₆ t₇ : o₂ ⟶ o₂} {S₁ : t₁ ≫ E' ≅ E ≫ t₂}
    {N : E' ≫ t₄ ≅ t₃ ≫ E'} {N' : t₂ ≫ H ≅ H ≫ t₅} {S₂ : t₄ ≫ H' ≅ H ≫ t₆} {μ : t₇ ≅ t₅ ≫ t₆}
    {κ₁ : E ⟶ E'} {κ₂ : H ⟶ H'} {e₁ : t₁ ≅ 𝟙 o} {e₂ : t₂ ≅ 𝟙 o₁} {e₃ : t₃ ≅ 𝟙 o} {e₄ : t₄ ≅ 𝟙 o₁}
    {e₅ : t₅ ≅ 𝟙 o₂} {e₆ : t₆ ≅ 𝟙 o₂} {e₇ : t₇ ≅ 𝟙 o₂} (R : F ≅ E ≫ H) (R' : F' ≅ E' ≫ H')
    (h₁ : IsUnitSquare S₁.inv κ₁ e₁ e₂) (hN : IsUnitSquare N.hom (𝟙 E') e₃ e₄)
    (hN' : IsUnitSquare N'.inv (𝟙 H) e₂ e₅) (h₂ : IsUnitSquare S₂.inv κ₂ e₄ e₆)
    (hμ : IsTriv μ.hom e₇ (trivComp e₅ e₆)) :
    IsUnitSquare (whiskerLeftIso _ R' ≪≫ (pasteNat (sqVPaste S₁ N.symm) (sqVPaste N' S₂) ≪≫
        whiskerLeftIso _ μ.symm) ≪≫ whiskerRightIso R.symm _).inv
      (R.hom ≫ (κ₁ ▷ H ≫ E' ◁ κ₂) ≫ R'.inv) (trivComp e₁ e₃) e₇ := by
  have h := core_isUnitSquare_pasteNat (core_isUnitSquare_sqVPaste (T := N.symm) h₁ hN)
    (core_isUnitSquare_sqVPaste hN' h₂)
  rw [Category.comp_id, Category.id_comp] at h
  exact core_isUnitSquare_ends (core_isUnitSquare_side h hμ) R R'

end FurtherProofs.EmergentFermions
