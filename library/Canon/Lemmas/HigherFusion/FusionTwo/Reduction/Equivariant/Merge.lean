/-
Merging three 1-morphisms into one, next to moves.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Ways
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Words

/-!
# Merging three 1-morphisms

A 2-morphism from a composite of three 1-morphisms to one is applied to the first three factors of
a longer composite and carried along pseudofunctors and strong transformations.  The two ways of
merging three equivariance cells are composites of these operations and of moves.

* `HigherFusion.Reduction.mergeHead`, `HigherFusion.Reduction.mapMerge`: the two operations.
* `HigherFusion.Reduction.mergeHead_natural`: strong transformations pass the image of a merging.
* `HigherFusion.Reduction.wayFirst_hom`, `HigherFusion.Reduction.waySecond_hom`: the two ways.
-/

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

section

variable {B : Type u} [Bicategory.{w, v} B] {o p q r s : B}

/-- A merging of three factors, made at the head of a composite. -/
def mergeHead {a : o ⟶ p} {b : p ⟶ q} {c : q ⟶ r} {e : o ⟶ r} (β : a ≫ b ≫ c ⟶ e) (d : r ⟶ s) :
    a ≫ b ≫ c ≫ d ⟶ e ≫ d :=
  a ◁ (α_ b c d).inv ≫ (α_ a (b ≫ c) d).inv ≫ β ▷ d

/-- A merging commutes with what happens behind it. -/
theorem mergeHead_exchange {a : o ⟶ p} {b : p ⟶ q} {c : q ⟶ r} {e : o ⟶ r}
    (β : a ≫ b ≫ c ⟶ e) {d d' : r ⟶ s} (γ : d ⟶ d') :
    a ◁ b ◁ c ◁ γ ≫ mergeHead β d' = mergeHead β d ≫ e ◁ γ := by
  unfold mergeHead
  calc _ = 𝟙 _ ⊗≫ ((a ≫ b ≫ c) ◁ γ ≫ β ▷ d') ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- An equation between two composites of mergings, at the head of a longer composite. -/
theorem mergeHead_eq {p' q' t' n : B} {a : o ⟶ p} {b : p ⟶ q} {c₁ : q ⟶ r} {c₂ : r ⟶ s}
    {t : s ⟶ n} {m : q ⟶ p'} {E : p' ⟶ q'} {z : q' ⟶ n} {X : c₁ ≫ c₂ ≫ t ⟶ m ≫ E ≫ z}
    {ev : o ⟶ p'} {en : o ⟶ n} {μ : a ≫ b ≫ m ⟶ ev} {β : ev ≫ E ≫ z ⟶ en} {e : p ⟶ s}
    {β₁ : b ≫ c₁ ≫ c₂ ⟶ e} {β₂ : a ≫ e ≫ t ⟶ en}
    (h : a ◁ b ◁ X ≫ mergeHead μ (E ≫ z) ≫ β = a ◁ mergeHead β₁ t ≫ β₂) (d : n ⟶ t') :
    a ◁ b ◁ moveHead X d ≫ mergeHead μ (E ≫ z ≫ d) ≫ mergeHead β d =
      a ◁ mergeHead β₁ (t ≫ d) ≫ mergeHead β₂ d := by
  calc _ = 𝟙 _ ⊗≫ (a ◁ b ◁ X ≫ mergeHead μ (E ≫ z) ≫ β) ▷ d ⊗≫ 𝟙 _ := by
        simp only [mergeHead, moveHead]
        bicategory
    _ = _ := by
      rw [h]
      simp only [mergeHead]
      bicategory

variable {B₁ : Type u₁} [Bicategory.{w₁, v₁} B₁] (P : B ⥤ᵖ B₁)

/-- The image of a merging. -/
def mapMerge {a : o ⟶ p} {b : p ⟶ q} {c : q ⟶ r} {e : o ⟶ r} (β : a ≫ b ≫ c ⟶ e) :
    P.map a ≫ P.map b ≫ P.map c ⟶ P.map e :=
  P.map a ◁ (P.mapComp b c).inv ≫ (P.mapComp a (b ≫ c)).inv ≫ P.map₂ β

/-- Images along a composite of pseudofunctors. -/
theorem mapMerge_comp {B₂ : Type u₂} [Bicategory.{w₂, v₂} B₂] (Q : B₁ ⥤ᵖ B₂) {a : o ⟶ p}
    {b : p ⟶ q} {c : q ⟶ r} {e : o ⟶ r} (β : a ≫ b ≫ c ⟶ e) :
    mapMerge (P.comp Q) β = mapMerge Q (mapMerge P β) := by
  change Q.map (P.map a) ◁ ((Q.mapComp _ _).inv ≫ Q.map₂ (P.mapComp b c).inv) ≫
    ((Q.mapComp _ _).inv ≫ Q.map₂ (P.mapComp a (b ≫ c)).inv) ≫ Q.map₂ (P.map₂ β) = _
  simp [mapMerge, Q.map₂_comp, Q.map₂_whisker_left]

/-- **The image of an equation between two composites of mergings.** -/
theorem mapMerge_eq {p' q' n : B} {a : o ⟶ p} {b : p ⟶ q} {c₁ : q ⟶ r} {c₂ : r ⟶ s}
    {t : s ⟶ n} {m : q ⟶ p'} {E : p' ⟶ q'} {z : q' ⟶ n} {X : c₁ ≫ c₂ ≫ t ⟶ m ≫ E ≫ z}
    {ev : o ⟶ p'} {en : o ⟶ n} {μ : a ≫ b ≫ m ⟶ ev} {β : ev ≫ E ≫ z ⟶ en} {e : p ⟶ s}
    {β₁ : b ≫ c₁ ≫ c₂ ⟶ e} {β₂ : a ≫ e ≫ t ⟶ en}
    (h : a ◁ b ◁ X ≫ mergeHead μ (E ≫ z) ≫ β = a ◁ mergeHead β₁ t ≫ β₂) :
    P.map a ◁ P.map b ◁ mapThree P X ≫ mergeHead (mapMerge P μ) (P.map E ≫ P.map z) ≫
        mapMerge P β =
      P.map a ◁ mergeHead (mapMerge P β₁) (P.map t) ≫ mapMerge P β₂ := by
  have h' := congrArg (fun x => P.map a ◁ P.map b ◁ P.map c₁ ◁ (P.mapComp c₂ t).inv ≫
    P.map a ◁ P.map b ◁ (P.mapComp c₁ (c₂ ≫ t)).inv ≫
      P.map a ◁ (P.mapComp b (c₁ ≫ c₂ ≫ t)).inv ≫ (P.mapComp a _).inv ≫ P.map₂ x) h
  simp only [mapThree, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (mergeHead_exchange (mapMerge P μ) (P.mapComp E z).hom)]
  simp [mergeHead, mapMerge, mapTwo, P.map₂_comp, P.map₂_whisker_left,
    P.map₂_whisker_right, P.map₂_associator, P.map₂_iso_inv] at h' ⊢
  have hx : P.map (a ≫ b ≫ m) ◁ (P.mapComp E z).hom ≫ (α_ _ _ _).inv ≫
      P.map₂ μ ▷ P.map E ▷ P.map z ≫ (α_ _ _ _).hom ≫ P.map ev ◁ (P.mapComp E z).inv =
        P.map₂ μ ▷ P.map (E ≫ z) := by
    rw [← whiskerRight_comp_assoc, whisker_exchange_assoc, whiskerLeft_hom_inv, Category.comp_id]
  rw [← reassoc_of% hx]
  exact h'

/-- **A strong transformation passes the image of a merging.** -/
theorem mergeHead_natural {Q : B ⥤ᵖ B₁} (θ : P ⟶ Q) {a : o ⟶ p} {b : p ⟶ q} {c : q ⟶ r}
    {e : o ⟶ r} (β : a ≫ b ≫ c ⟶ e) :
    P.map a ◁ P.map b ◁ (θ.naturality c).hom ≫
        P.map a ◁ moveFst (θ.naturality b).hom (Q.map c) ≫
        moveFst (θ.naturality a).hom (Q.map b ≫ Q.map c) ≫ θ.app o ◁ mapMerge Q β =
      mergeHead (mapMerge P β) (θ.app r) ≫ (θ.naturality e).hom := by
  have h := θ.naturality_naturality β
  rw [θ.naturality_comp_hom, θ.naturality_comp_hom] at h
  have h' := congrArg (fun z => P.map a ◁ (α_ (P.map b) (P.map c) (θ.app r)).inv ≫
    P.map a ◁ (P.mapComp b c).inv ▷ θ.app r ≫ (α_ (P.map a) (P.map (b ≫ c)) (θ.app r)).inv ≫
      (P.mapComp a (b ≫ c)).inv ▷ θ.app r ≫ z) h
  simp only [mergeHead, mapMerge, moveFst, whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id_assoc, inv_hom_whiskerRight_assoc] at h' ⊢
  simp only [← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp] at h' ⊢
  simp at h' ⊢
  refine Eq.trans ?_ h'.symm
  calc _ = 𝟙 _ ⊗≫ P.map a ◁ P.map b ◁ (θ.naturality c).hom ⊗≫
        P.map a ◁ (θ.naturality b).hom ▷ Q.map c ⊗≫
        ((θ.naturality a).hom ▷ (Q.map b ≫ Q.map c) ≫
          (θ.app o ≫ Q.map a) ◁ (Q.mapComp b c).inv) ⊗≫
        θ.app o ◁ (Q.mapComp a (b ≫ c)).inv ≫ θ.app o ◁ Q.map₂ β := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A strong transformation passes the image of a merging, at the head of a longer
composite. -/
theorem mergeHead_natural' {Q : B ⥤ᵖ B₁} (θ : P ⟶ Q) {a : o ⟶ p} {b : p ⟶ q} {c : q ⟶ r}
    {e : o ⟶ r} (β : a ≫ b ≫ c ⟶ e) {s' : B₁} (d : Q.obj r ⟶ s') :
    P.map a ◁ P.map b ◁ moveFst (θ.naturality c).hom d ≫
        P.map a ◁ moveFst (θ.naturality b).hom (Q.map c ≫ d) ≫
        moveFst (θ.naturality a).hom (Q.map b ≫ Q.map c ≫ d) ≫
        θ.app o ◁ mergeHead (mapMerge Q β) d =
      mergeHead (mapMerge P β) (θ.app r ≫ d) ≫ moveFst (θ.naturality e).hom d := by
  calc _ = 𝟙 _ ⊗≫ (P.map a ◁ P.map b ◁ (θ.naturality c).hom ≫
        P.map a ◁ moveFst (θ.naturality b).hom (Q.map c) ≫
        moveFst (θ.naturality a).hom (Q.map b ≫ Q.map c) ≫ θ.app o ◁ mapMerge Q β) ▷ d ⊗≫
        𝟙 _ := by
        simp only [mergeHead, moveFst]
        bicategory
    _ = _ := by
      rw [mergeHead_natural]
      simp only [mergeHead, moveFst]
      bicategory

/-- Merging the inner pair first, as two mergings. -/
theorem wayFirst_hom {W : B₁} {X X₁ X₂ X₃ : B} {Y : B₁} {a : X ⟶ X₁} {b : X₁ ⟶ X₂}
    {c : X₂ ⟶ X₃} {e : X ⟶ X₃} (μ₁ : (a ≫ b) ≫ c ≅ e) {e₀ : W ⟶ P.obj X} {r' : P.obj X₃ ⟶ Y}
    {en : W ⟶ Y} (μ₂ : (e₀ ≫ P.map e) ≫ r' ≅ en) :
    e₀ ◁ mergeHead (mapMerge P ((α_ a b c).inv ≫ μ₁.hom)) r' ≫
        (α_ e₀ (P.map e) r').inv ≫ μ₂.hom =
      e₀ ◁ (P.map a ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ r') ≫
        (α_ _ _ _).inv ≫ (wayFirst P μ₁ μ₂).hom := by
  simp [wayFirst, mergeHead, mapMerge, P.map₂_comp, P.map₂_associator, P.map₂_iso_inv]

/-- The part of merging through an associativity cell that comes before the two cells. -/
def waySource {W P₀ P₁ P₂ P₃ Q Q' Y : B} (e₀ : W ⟶ P₀) (a : P₀ ⟶ P₁) {b : P₁ ⟶ P₂}
    {c : P₂ ⟶ P₃} {r' : P₃ ⟶ Y} {q' : P₂ ⟶ Q'} {s' : Q' ⟶ Y} (α : c ≫ r' ≅ q' ≫ s')
    {q : P₁ ⟶ Q} {E : Q ⟶ Q'} (N : b ≫ q' ≅ q ≫ E) :
    (e₀ ≫ (a ≫ b) ≫ c) ≫ r' ≅ ((e₀ ≫ a) ≫ q) ≫ (E ≫ s') :=
  α_ e₀ ((a ≫ b) ≫ c) r' ≪≫ whiskerLeftIso e₀ (α_ (a ≫ b) c r' ≪≫ α_ a b (c ≫ r')) ≪≫
    (α_ e₀ a _).symm ≪≫
    whiskerLeftIso (e₀ ≫ a)
      (whiskerLeftIso b α ≪≫ (α_ b q' s').symm ≪≫ whiskerRightIso N s' ≪≫ α_ q E s') ≪≫
    (α_ (e₀ ≫ a) q (E ≫ s')).symm

/-- Merging through an associativity cell, by its parts. -/
theorem waySecond_eq {W P₀ P₁ P₂ P₃ Q Q' Y : B} {e₀ : W ⟶ P₀} {a : P₀ ⟶ P₁} {b : P₁ ⟶ P₂}
    {c : P₂ ⟶ P₃} {r' : P₃ ⟶ Y} {q' : P₂ ⟶ Q'} {s' : Q' ⟶ Y} (α : c ≫ r' ≅ q' ≫ s')
    {q : P₁ ⟶ Q} {E : Q ⟶ Q'} (N : b ≫ q' ≅ q ≫ E) {ev : W ⟶ Q} (μ₁ : (e₀ ≫ a) ≫ q ≅ ev)
    {en : W ⟶ Y} (μ₂ : (ev ≫ E) ≫ s' ≅ en) :
    waySecond α N μ₁ μ₂ =
      waySource e₀ a α N ≪≫ whiskerRightIso μ₁ (E ≫ s') ≪≫ (α_ ev E s').symm ≪≫ μ₂ := by
  simp [waySecond, waySource, Iso.trans_assoc]

/-- Merging through an associativity cell, as a move and two mergings. -/
theorem waySecond_hom {W P₀ P₁ P₂ P₃ Q Q' Y : B} {e₀ : W ⟶ P₀} {a : P₀ ⟶ P₁} {b : P₁ ⟶ P₂}
    {c : P₂ ⟶ P₃} {r' : P₃ ⟶ Y} {q' : P₂ ⟶ Q'} {s' : Q' ⟶ Y} (α : c ≫ r' ≅ q' ≫ s')
    {q : P₁ ⟶ Q} {E : Q ⟶ Q'} (N : b ≫ q' ≅ q ≫ E) {ev : W ⟶ Q} (μ₁ : (e₀ ≫ a) ≫ q ≅ ev)
    {en : W ⟶ Y} (μ₂ : (ev ≫ E) ≫ s' ≅ en) :
    e₀ ◁ a ◁ b ◁ α.hom ≫ e₀ ◁ a ◁ moveFst N.hom s' ≫
        mergeHead ((α_ e₀ a q).inv ≫ μ₁.hom) (E ≫ s') ≫ (α_ ev E s').inv ≫ μ₂.hom =
      e₀ ◁ (a ◁ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ r') ≫
        (α_ _ _ _).inv ≫ (waySecond α N μ₁ μ₂).hom := by
  simp [waySecond, mergeHead, moveFst]
  bicategory

end

end HigherFusion.Reduction
