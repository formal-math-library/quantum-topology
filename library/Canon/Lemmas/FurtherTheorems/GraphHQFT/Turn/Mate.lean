/-
Mates of morphisms between duals, for coupons turned by half a turn.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.LeftDual

/-!
# Mates of morphisms between right duals

A coupon with one arc on each base that passes upwards carries a morphism `Xᘁ ⟶ Yᘁ`.  Turned by half
a turn it carries the mate `Y ⟶ X` of this morphism.

## Main definitions

* `FurtherTheorems.GraphHQFT.mate`: the mate `Y ⟶ X` of a morphism `Xᘁ ⟶ Yᘁ`.
* `FurtherTheorems.GraphHQFT.soleIso`: a product of one factor is this factor.

## Main results

* `FurtherTheorems.GraphHQFT.mate_natural`: mates are compatible with monoidal functors.
* `FurtherTheorems.GraphHQFT.mate_signedIso`: the mate of the isomorphism of duals given by an
  isomorphism is its inverse.
-/

open CategoryTheory MonoidalCategory FurtherTheory.GraphHQFT
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Sole

/-- A product of one factor is this factor. -/
def soleIso : {n : ℕ} → (h : n = 1) → (X : Fin n → C) →
    (FurtherTheory.GraphHQFT.tensorObj X ≅ X ⟨0, h ▸ Nat.one_pos⟩)
  | 1, _, X => ρ_ (X 0)

theorem tensorIso_soleIso (F : C ⥤ C) [F.Monoidal] {m n : ℕ} (hm : m = 1) (hn : n = 1)
    (h : m = n) {X : Fin m → C} {Y : Fin n → C} (f : ∀ i, X i ≅ F.obj (Y (i.cast h))) :
    (tensorIso F h f).hom ≫ F.map (soleIso hn Y).hom = (soleIso hm X).hom ≫ (f ⟨0, _⟩).hom := by
  subst hm hn
  exact tensorIso_one F f

end Sole

variable [RightRigidCategory C]

section Signed

variable (F : C ⥤ C) [F.Monoidal] {m n : ℕ}

/-- The tensor product of objects with signs. -/
abbrev signedTensor (ε : Fin n → Bool) (X : Fin n → C) : C :=
  FurtherTheory.GraphHQFT.tensorObj fun i => signed (ε i) (X i)

/-- The isomorphism of products with signs that is given by isomorphisms of the factors. -/
abbrev signedTensorIso (h : m = n) {ε' : Fin m → Bool} {ε : Fin n → Bool}
    (hε : ∀ i, ε' i = ε (i.cast h)) {Y : Fin m → C} {X : Fin n → C}
    (f : ∀ i, Y i ≅ F.obj (X (i.cast h))) : signedTensor ε' Y ≅ F.obj (signedTensor ε X) :=
  FurtherTheory.GraphHQFT.tensorIso F h fun i => signedIso F (f i) (hε i)

/-- A product with signs of one factor. -/
def soleSigned (hn : n = 1) {ε : Fin n → Bool} {e : Bool} (he : ∀ i, ε i = e) (X : Fin n → C) :
    signedTensor ε X ≅ signed e (X ⟨0, hn ▸ Nat.one_pos⟩) :=
  soleIso hn _ ≪≫ eqToIso (congrArg (signed · _) (he _))

theorem signedIso_eqToHom {X Y : C} (f : X ≅ F.obj Y) {ε' ε e : Bool} (h' : ε' = ε) (h : ε = e)
    (h'' : ε' = e) : (signedIso F f h').hom ≫ F.map (eqToHom (congrArg (signed · Y) h)) =
      eqToHom (congrArg (signed · X) h'') ≫ (signedIso F f (rfl : e = e)).hom := by
  subst h h'
  simp

theorem signedTensorIso_soleSigned (hm : m = 1) (hn : n = 1) (h : m = n) {ε' : Fin m → Bool}
    {ε : Fin n → Bool} (hε : ∀ i, ε' i = ε (i.cast h)) {e : Bool} (he' : ∀ i, ε' i = e)
    (he : ∀ i, ε i = e) {Y : Fin m → C} {X : Fin n → C} (f : ∀ i, Y i ≅ F.obj (X (i.cast h))) :
    (signedTensorIso F h hε f).hom ≫ F.map (soleSigned hn he X).hom =
      (soleSigned hm he' Y).hom ≫ (signedIso F (f ⟨0, hm ▸ Nat.one_pos⟩) (rfl : e = e)).hom := by
  have key := tensorIso_soleIso F (X := fun i => signed (ε' i) (Y i))
    (Y := fun i => signed (ε i) (X i)) hm hn h fun i => signedIso F (f i) (hε i)
  rw [soleSigned, soleSigned, Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Category.assoc,
    eqToIso.hom, eqToIso.hom]
  refine ((reassoc_of% key) _).trans (congrArg _ ?_)
  exact signedIso_eqToHom F _ _ (he _) (he' _)

end Signed

/-- The mate `Y ⟶ X` of a morphism `Xᘁ ⟶ Yᘁ` between right duals. -/
def mate {X Y : C} (f : (Xᘁ : C) ⟶ (Yᘁ : C)) : Y ⟶ X :=
  leftAdjointMate (X := (Xᘁ : C)) (Y := (Yᘁ : C)) f

theorem mate_comp_evaluation {X Y : C} (f : (Xᘁ : C) ⟶ (Yᘁ : C)) :
    (Xᘁ : C) ◁ mate f ≫ ε_ X (Xᘁ : C) = f ▷ Y ≫ ε_ Y (Yᘁ : C) :=
  leftAdjointMate_comp_evaluation (X := (Xᘁ : C)) (Y := (Yᘁ : C)) f

@[simp]
theorem mate_id (X : C) : mate (𝟙 (Xᘁ : C)) = 𝟙 X :=
  leftAdjointMate_id (X := (Xᘁ : C))

theorem mate_comp {X Y Z : C} (f : (Xᘁ : C) ⟶ (Yᘁ : C)) (g : (Yᘁ : C) ⟶ (Zᘁ : C)) :
    mate (f ≫ g) = mate g ≫ mate f :=
  comp_leftAdjointMate (X := (Xᘁ : C)) (Y := (Yᘁ : C)) (Z := (Zᘁ : C))

theorem mate_natural_of_evaluation (F : C ⥤ C) [F.Monoidal] {X Y X' Y' : C} (f : X' ≅ F.obj X)
    (g : Y' ⟶ F.obj Y) {θ : (X'ᘁ : C) ⟶ F.obj (Xᘁ : C)} {θ' : (Y'ᘁ : C) ⟶ F.obj (Yᘁ : C)}
    (hf : (θ ⊗ₘ f.hom) ≫ μ F (Xᘁ : C) X ≫ F.map (ε_ X (Xᘁ : C)) ≫ η F = ε_ X' (X'ᘁ : C))
    (hg : (θ' ⊗ₘ g) ≫ μ F (Yᘁ : C) Y ≫ F.map (ε_ Y (Yᘁ : C)) ≫ η F = ε_ Y' (Y'ᘁ : C))
    {a : (X'ᘁ : C) ⟶ (Y'ᘁ : C)} {b : (Xᘁ : C) ⟶ (Yᘁ : C)} (h : a ≫ θ' = θ ≫ F.map b) :
    mate a ≫ f.hom = g ≫ F.map (mate b) := by
  rw [← Iso.eq_comp_inv]
  refine (whiskerLeft_evaluation_inj (X := X') (Y := (X'ᘁ : C))).1 ?_
  have hb := congrArg F.map (mate_comp_evaluation b)
  rw [F.map_comp, F.map_comp] at hb
  rw [mate_comp_evaluation, ← hg, ← hf]
  calc a ▷ Y' ≫ (θ' ⊗ₘ g) ≫ μ F (Yᘁ : C) Y ≫ F.map (ε_ Y (Yᘁ : C)) ≫ η F
      = (θ ⊗ₘ g) ≫ F.map b ▷ F.obj Y ≫ μ F (Yᘁ : C) Y ≫ F.map (ε_ Y (Yᘁ : C)) ≫ η F := by
        rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, h, Category.id_comp, Category.comp_id]
    _ = (θ ⊗ₘ g) ≫ F.obj (Xᘁ : C) ◁ F.map (mate b) ≫ μ F (Xᘁ : C) X ≫
          F.map (ε_ X (Xᘁ : C)) ≫ η F := by
        rw [μ_natural_left_assoc, μ_natural_right_assoc, reassoc_of% hb]
    _ = _ := by
        rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.comp_id, Category.id_comp]

/-- Mates are compatible with monoidal functors. -/
theorem mate_natural (F : C ⥤ C) [F.Monoidal] {X Y X' Y' : C} (f : X' ≅ F.obj X)
    (g : Y' ≅ F.obj Y) {a : (X'ᘁ : C) ⟶ (Y'ᘁ : C)} {b : (Xᘁ : C) ⟶ (Yᘁ : C)}
    (h : a ≫ (signedIso F g (ε := false) (ε' := false) rfl).hom =
      (signedIso F f (ε := false) (ε' := false) rfl).hom ≫ F.map b) :
    mate a ≫ f.hom = g.hom ≫ F.map (mate b) :=
  mate_natural_of_evaluation F f g.hom (signedIso_false F f rfl) (signedIso_false F g rfl) h

theorem mate_eq_inv {X Y : C} (f : X ≅ Y) {θ : (Xᘁ : C) ⟶ (Yᘁ : C)}
    (h : (θ ⊗ₘ f.hom) ≫ ε_ Y (Yᘁ : C) = ε_ X (Xᘁ : C)) : mate θ = f.inv := by
  refine (whiskerLeft_evaluation_inj (X := X) (Y := (Xᘁ : C))).1 ?_
  rw [mate_comp_evaluation, ← h, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id,
    Category.id_comp, tensorHom_id]

/-- The mate of the isomorphism of duals given by an isomorphism is the inverse of this. -/
theorem mate_signedIso {X Y : C} (f : X ≅ (𝟭 C).obj Y) :
    mate (signedIso (𝟭 C) f (ε := false) (ε' := false) rfl).hom = f.inv := by
  have h : μ (𝟭 C) (Yᘁ : C) Y ≫ (𝟭 C).map (ε_ Y (Yᘁ : C)) ≫ η (𝟭 C) = ε_ Y (Yᘁ : C) := by simp
  exact mate_eq_inv f ((congrArg (_ ≫ ·) h.symm).trans (signedIso_false (𝟭 C) f rfl))

end FurtherTheorems.GraphHQFT
