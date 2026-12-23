/-
Coupons coloured by pairs of an object and a retract of it, in words.
-/
import Canon.Bridge.Proofs.CGP.GraphLabelling
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Category
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.WordValue

/-!
# Coupons coloured by pairs of an object and a retract of it, in words

The product of the colours at a base of a coupon is a pair.  Its two places are the products of the
colours in the two places, and its inclusion is the product of the inclusions.
-/

open CategoryTheory MonoidalCategory RibbonGraphB
open Canon (TangleEnd endObject endsObject endsObject_map_comp)

noncomputable section

universe v u w

namespace FurtherTheorems.GeneralisedOrbifolds.RetractPair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {κ : Type w}
  (X : κ → RetractPair C)

/-- The retract of a product of colours is the product of the retracts. -/
def fstIso : ∀ L : List (TangleEnd κ),
    (tensorList (L.map (endObject X))).fst ≅ endsObject (fun c => (X c).fst) L
  | [] => Iso.refl _
  | [(_, true)] => (ρ_ _).symm
  | [(_, false)] => (ρ_ _).symm
  | (c, true) :: b :: L => whiskerLeftIso (X c).fst (fstIso (b :: L))
  | (c, false) :: b :: L => whiskerLeftIso ((X c).fstᘁ) (fstIso (b :: L))

/-- The object of a product of colours is the product of the objects. -/
def sndIso : ∀ L : List (TangleEnd κ),
    (tensorList (L.map (endObject X))).snd ≅ endsObject (fun c => (X c).snd) L
  | [] => Iso.refl _
  | [(_, true)] => (ρ_ _).symm
  | [(_, false)] => (ρ_ _).symm
  | (c, true) :: b :: L => whiskerLeftIso (X c).snd (sndIso (b :: L))
  | (c, false) :: b :: L => whiskerLeftIso ((X c).sndᘁ) (sndIso (b :: L))

omit [RightRigidCategory C] in
private theorem whiskerLeft_conj (Z : C) {A A' B B' : C} (h : A = A') (h' : B' = B) (f : A' ⟶ B')
    (p : Z ⊗ A = Z ⊗ A') (q : Z ⊗ B' = Z ⊗ B) :
    Z ◁ (eqToHom h ≫ f ≫ eqToHom h') = eqToHom p ≫ Z ◁ f ≫ eqToHom q := by
  subst h h'
  simp

theorem fst_tensorList : ∀ L : List (TangleEnd κ), (tensorList (L.map (endObject X))).fst =
    tensorList ((L.map (Prod.map (fun c => (X c).fst) _root_.id)).map (endObject _root_.id))
  | [] => rfl
  | [(_, true)] => rfl
  | [(_, false)] => rfl
  | (c, true) :: b :: L => congrArg ((X c).fst ⊗ ·) (fst_tensorList (b :: L))
  | (c, false) :: b :: L => congrArg ((X c).fstᘁ ⊗ ·) (fst_tensorList (b :: L))

theorem snd_tensorList : ∀ L : List (TangleEnd κ), (tensorList (L.map (endObject X))).snd =
    tensorList ((L.map (Prod.map (fun c => (X c).snd) _root_.id)).map (endObject _root_.id))
  | [] => rfl
  | [(_, true)] => rfl
  | [(_, false)] => rfl
  | (c, true) :: b :: L => congrArg ((X c).snd ⊗ ·) (snd_tensorList (b :: L))
  | (c, false) :: b :: L => congrArg ((X c).sndᘁ ⊗ ·) (snd_tensorList (b :: L))

theorem fstIso_hom : ∀ L : List (TangleEnd κ), (fstIso X L).hom = eqToHom (fst_tensorList X L) ≫
    (endsTensorIso _).hom ≫ eqToHom (endsObject_map_comp _root_.id (fun c => (X c).fst) L)
  | [] => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | [(_, true)] => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | [(_, false)] => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | (c, true) :: b :: L => (congrArg ((X c).fst ◁ ·) (fstIso_hom (b :: L))).trans
      (whiskerLeft_conj _ _ _ _ _ _)
  | (c, false) :: b :: L => (congrArg ((X c).fstᘁ ◁ ·) (fstIso_hom (b :: L))).trans
      (whiskerLeft_conj _ _ _ _ _ _)

theorem sndIso_hom : ∀ L : List (TangleEnd κ), (sndIso X L).hom = eqToHom (snd_tensorList X L) ≫
    (endsTensorIso _).hom ≫ eqToHom (endsObject_map_comp _root_.id (fun c => (X c).snd) L)
  | [] => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | [(_, true)] => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | [(_, false)] => ((Category.id_comp _).trans (Category.comp_id _)).symm
  | (c, true) :: b :: L => (congrArg ((X c).snd ◁ ·) (sndIso_hom (b :: L))).trans
      (whiskerLeft_conj _ _ _ _ _ _)
  | (c, false) :: b :: L => (congrArg ((X c).sndᘁ ◁ ·) (sndIso_hom (b :: L))).trans
      (whiskerLeft_conj _ _ _ _ _ _)

/-- The inclusion of a product of colours is the product of the inclusions. -/
theorem incl_sndIso : ∀ L : List (TangleEnd κ),
    (tensorList (L.map (endObject X))).retract.i ≫ (sndIso X L).hom = (fstIso X L).hom ≫
      Canon.endsHom (Canon.endHom (fun c => (X c).retract.i) fun c => (X c).retract.r) L
  | [] => rfl
  | [(c, true)] => by
    show (X c).retract.i ≫ (ρ_ _).inv = (ρ_ _).inv ≫ ((X c).retract.i ⊗ₘ 𝟙 _)
    simp
  | [(c, false)] => by
    show ((X c).retract.r)ᘁ ≫ (ρ_ _).inv = (ρ_ _).inv ≫ (((X c).retract.r)ᘁ ⊗ₘ 𝟙 _)
    simp
  | (c, true) :: b :: L => by
    show ((X c).retract.i ⊗ₘ (tensorList ((b :: L).map (endObject X))).retract.i) ≫
        (X c).snd ◁ (sndIso X (b :: L)).hom =
      (X c).fst ◁ (fstIso X (b :: L)).hom ≫ ((X c).retract.i ⊗ₘ Canon.endsHom _ (b :: L))
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      incl_sndIso (b :: L), Category.comp_id, Category.id_comp]
  | (c, false) :: b :: L => by
    show (((X c).retract.r)ᘁ ⊗ₘ (tensorList ((b :: L).map (endObject X))).retract.i) ≫
        (X c).sndᘁ ◁ (sndIso X (b :: L)).hom =
      (X c).fstᘁ ◁ (fstIso X (b :: L)).hom ≫ (((X c).retract.r)ᘁ ⊗ₘ Canon.endsHom _ (b :: L))
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      incl_sndIso (b :: L), Category.comp_id, Category.id_comp]

/-- The projection of a product of colours is the product of the projections. -/
theorem proj_fstIso : ∀ L : List (TangleEnd κ),
    (tensorList (L.map (endObject X))).retract.r ≫ (fstIso X L).hom = (sndIso X L).hom ≫
      Canon.endsHom (Canon.endHom (fun c => (X c).retract.r) fun c => (X c).retract.i) L
  | [] => rfl
  | [(c, true)] => by
    show (X c).retract.r ≫ (ρ_ _).inv = (ρ_ _).inv ≫ ((X c).retract.r ⊗ₘ 𝟙 _)
    simp
  | [(c, false)] => by
    show ((X c).retract.i)ᘁ ≫ (ρ_ _).inv = (ρ_ _).inv ≫ (((X c).retract.i)ᘁ ⊗ₘ 𝟙 _)
    simp
  | (c, true) :: b :: L => by
    show ((X c).retract.r ⊗ₘ (tensorList ((b :: L).map (endObject X))).retract.r) ≫
        (X c).fst ◁ (fstIso X (b :: L)).hom =
      (X c).snd ◁ (sndIso X (b :: L)).hom ≫ ((X c).retract.r ⊗ₘ Canon.endsHom _ (b :: L))
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      proj_fstIso (b :: L), Category.comp_id, Category.id_comp]
  | (c, false) :: b :: L => by
    show (((X c).retract.i)ᘁ ⊗ₘ (tensorList ((b :: L).map (endObject X))).retract.r) ≫
        (X c).fstᘁ ◁ (fstIso X (b :: L)).hom =
      (X c).sndᘁ ◁ (sndIso X (b :: L)).hom ≫ (((X c).retract.i)ᘁ ⊗ₘ Canon.endsHom _ (b :: L))
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      proj_fstIso (b :: L), Category.comp_id, Category.id_comp]

end FurtherTheorems.GeneralisedOrbifolds.RetractPair

end
