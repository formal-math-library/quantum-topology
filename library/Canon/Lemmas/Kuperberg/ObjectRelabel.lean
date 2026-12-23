/-
Kuperberg's rule for a Hopf object does not depend on the names of the crossings.
-/
import Canon.Kuperberg.HopfObject
import Mathlib.CategoryTheory.EqToHom
import Mathlib.Data.List.Perm.Basic

/-!
# Renaming the crossings of a code

The contraction `Kuperberg.Integrals.IsDiagramValue.contraction` takes the crossings of a code
as labels in a type. An injective map `e` of the labels renames them, in the lists of the
circles and in the exponents of the crossings. The contraction of the renamed code is the
contraction of the code (`Kuperberg.Integrals.contraction_map`): every piece of the composite is
the same morphism up to the identification of tensor powers of equal length.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe w w' v u

namespace Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Casts

/-- The tensor product with an endomorphism conjugated by an identification of objects. -/
theorem tensorHom_eqToHom_conj {H A B : C} (p : A = B) (f : H ⟶ H) (g : B ⟶ B) :
    f ⊗ₘ (eqToHom p ≫ g ≫ eqToHom p.symm) =
      eqToHom (congrArg (fun Z => H ⊗ Z) p) ≫ (f ⊗ₘ g) ≫
        eqToHom (congrArg (fun Z => H ⊗ Z) p.symm) := by
  subst p
  simp

/-- The left unitor at an object, seen at an equal object. -/
theorem leftUnitor_hom_eqToHom {A A' : C} (p : 𝟙_ C = 𝟙_ C) (q : A = A') (r : A' = A) :
    (λ_ A).hom = (eqToHom p ⊗ₘ eqToHom q) ≫ (λ_ A').hom ≫ eqToHom r := by
  subst q
  simp

/-- The associator followed by a whiskered morphism, seen at equal objects. -/
theorem associator_hom_eqToHom {H A A' B B' D D' : C} (p : A = A') (q : B = B') (r : D' = D)
    (φ : A' ⊗ B' ⟶ D') :
    (α_ H A B).hom ≫ H ◁ ((eqToHom p ⊗ₘ eqToHom q) ≫ φ ≫ eqToHom r) =
      (eqToHom (congrArg (fun Z => H ⊗ Z) p) ⊗ₘ eqToHom q) ≫ ((α_ H A' B').hom ≫ H ◁ φ) ≫
        eqToHom (congrArg (fun Z => H ⊗ Z) r) := by
  subst p q r
  simp

/-- The iterated coproduct to a tensor power of equal length. -/
@[reassoc]
theorem comulPow_eqToHom (H : C) [ComonObj H] {m m' : ℕ} (h : m = m') :
    comulPow H m ≫ eqToHom (congrArg (tensorPow H) h) = comulPow H m' := by
  subst h
  simp

/-- The iterated product from a tensor power of equal length. -/
theorem eqToHom_mulPow (H : C) [MonObj H] {m m' : ℕ} (h : m = m') :
    eqToHom (congrArg (tensorPow H) h) ≫ mulPow H m' = mulPow H m := by
  subst h
  simp

/-- The tensor product of the endomorphisms of a renamed list is that of the list. -/
theorem tensorMap_map {X : Type w} {Y : Type w'} (H : C) (e : X → Y) (f : Y → (H ⟶ H))
    (l : List X) :
    tensorMap H f (l.map e) =
      eqToHom (congrArg (tensorPow H) (List.length_map e)) ≫ tensorMap H (fun x => f (e x)) l ≫
        eqToHom (congrArg (tensorPow H) (List.length_map e).symm) := by
  induction l with
  | nil =>
    change 𝟙 (𝟙_ C) = eqToHom _ ≫ 𝟙 (𝟙_ C) ≫ eqToHom _
    rw [Category.id_comp]
    exact ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm
  | cons x l ih =>
    change f (e x) ⊗ₘ tensorMap H f (l.map e) = _
    rw [ih]
    exact tensorHom_eqToHom_conj _ _ _

/-- The isomorphism which joins two tensor powers depends on the lengths of the lists only. -/
theorem tensorPowAppend_hom_congr {X : Type w} {Y : Type w'} (H : C) (l₁ l₂ : List X)
    (l₁' l₂' : List Y) (h₁ : l₁'.length = l₁.length) (h₂ : l₂'.length = l₂.length) :
    (tensorPowAppend H l₁' l₂').hom =
      (eqToHom (congrArg (tensorPow H) h₁) ⊗ₘ eqToHom (congrArg (tensorPow H) h₂)) ≫
        (tensorPowAppend H l₁ l₂).hom ≫
        eqToHom (congrArg (tensorPow H)
          (show (l₁ ++ l₂).length = (l₁' ++ l₂').length by
            rw [List.length_append, List.length_append, h₁, h₂])) := by
  induction l₁ generalizing l₁' with
  | nil =>
    cases l₁' with
    | nil =>
      exact leftUnitor_hom_eqToHom _ _ _
    | cons y l₁' => simp at h₁
  | cons x l₁ ih =>
    cases l₁' with
    | nil => simp at h₁
    | cons y l₁' =>
      have h₁' : l₁'.length = l₁.length := by simpa using h₁
      change (α_ H (tensorPow H l₁'.length) (tensorPow H l₂'.length)).hom ≫
        H ◁ (tensorPowAppend H l₁' l₂').hom = _
      rw [ih l₁' h₁']
      exact associator_hom_eqToHom _ _ _ _

/-- The inverse of the isomorphism which joins two tensor powers depends on the lengths of the
lists only. -/
theorem tensorPowAppend_inv_congr {X : Type w} {Y : Type w'} (H : C) (l₁ l₂ : List X)
    (l₁' l₂' : List Y) (h₁ : l₁'.length = l₁.length) (h₂ : l₂'.length = l₂.length) :
    (tensorPowAppend H l₁' l₂').inv =
      eqToHom (congrArg (tensorPow H)
          (show (l₁' ++ l₂').length = (l₁ ++ l₂).length by
            rw [List.length_append, List.length_append, h₁, h₂])) ≫
        (tensorPowAppend H l₁ l₂).inv ≫
        (eqToHom (congrArg (tensorPow H) h₁.symm) ⊗ₘ eqToHom (congrArg (tensorPow H) h₂.symm)) := by
  rw [← cancel_epi (tensorPowAppend H l₁' l₂').hom, Iso.hom_inv_id,
    tensorPowAppend_hom_congr H l₁ l₂ l₁' l₂' h₁ h₂]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, eqToHom_trans, tensorHom_id,
    id_whiskerRight]

/-- The exchanges of neighbours commute with the identification of tensor powers of equal
length. -/
@[reassoc]
theorem eqToHom_swapWord [SymmetricCategory C] (H : C) {m m' : ℕ} (h : m = m') (w : List ℕ) :
    eqToHom (congrArg (tensorPow H) h) ≫ swapWord H m' w =
      swapWord H m w ≫ eqToHom (congrArg (tensorPow H) h) := by
  subst h
  simp

end Casts

section Lists

variable {X : Type w} {Y : Type w'}

/-- The crossings of a renamed code, read circle after circle, are the renamed crossings of the
code. -/
theorem flatMap_snd_map (e : X → Y) (code : List (ℤ × List X)) :
    (code.map (Prod.map id (List.map e))).flatMap Prod.snd =
      (code.flatMap Prod.snd).map e := by
  induction code with
  | nil => rfl
  | cons c cs ih => simp [List.flatMap_cons, ih]

/-- An injective map keeps the place of an entry in a list. -/
theorem idxOf_map_of_injective [DecidableEq X] [DecidableEq Y] {e : X → Y}
    (he : Function.Injective e) (l : List X) (y : X) : (l.map e).idxOf (e y) = l.idxOf y := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hb : (e x == e y) = (x == y) := by
      by_cases h : x = y <;> simp [h, he.eq_iff]
    simp [List.idxOf_cons, ih, hb]

/-- The exchanges which rearrange one list into another are the same after an injective
renaming. -/
theorem sortWord_map [DecidableEq X] [DecidableEq Y] {e : X → Y} (he : Function.Injective e)
    (cur target : List X) (j : ℕ) :
    sortWord (cur.map e) (target.map e) j = sortWord cur target j := by
  induction target generalizing cur j with
  | nil => simp [sortWord]
  | cons y target ih =>
    simp only [List.map_cons, sortWord]
    rw [idxOf_map_of_injective he, ← List.map_erase he, ih]

end Lists

namespace Integrals

variable [SymmetricCategory C] {H : C} [HopfObj H] (P : Integrals H)
  {X : Type w} {Y : Type w'}

/-- The morphism of the lower circles of a renamed code. -/
theorem lowerHom_map (e : X → Y) (f : Y → (H ⟶ H)) (lower : List (ℤ × List X)) :
    P.lowerHom f (lower.map (Prod.map id (List.map e))) =
      P.lowerHom (fun x => f (e x)) lower ≫
        eqToHom (congrArg (tensorPow H)
          (show (lower.flatMap Prod.snd).length =
              ((lower.map (Prod.map id (List.map e))).flatMap Prod.snd).length by
            rw [flatMap_snd_map, List.length_map])) := by
  induction lower with
  | nil =>
    change 𝟙 (𝟙_ C) = 𝟙 (𝟙_ C) ≫ eqToHom _
    rw [Category.id_comp]
    exact (eqToHom_refl _ _).symm
  | cons c cs ih =>
    change (λ_ (𝟙_ C)).inv ≫
        ((P.twistedCointegral c.1 ≫ comulPow H (c.2.map e).length ≫ tensorMap H f (c.2.map e)) ⊗ₘ
          P.lowerHom f (cs.map (Prod.map id (List.map e)))) ≫
        (tensorPowAppend H (c.2.map e)
          ((cs.map (Prod.map id (List.map e))).flatMap Prod.snd)).hom =
      ((λ_ (𝟙_ C)).inv ≫
        ((P.twistedCointegral c.1 ≫ comulPow H c.2.length ≫ tensorMap H (fun x => f (e x)) c.2) ⊗ₘ
          P.lowerHom (fun x => f (e x)) cs) ≫
        (tensorPowAppend H c.2 (cs.flatMap Prod.snd)).hom) ≫ eqToHom _
    rw [ih, tensorMap_map, comulPow_eqToHom_assoc H (List.length_map (as := c.2) e),
      tensorPowAppend_hom_congr H c.2 (cs.flatMap Prod.snd) (c.2.map e)
        ((cs.map (Prod.map id (List.map e))).flatMap Prod.snd) (List.length_map e)
        (by rw [flatMap_snd_map, List.length_map])]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]

/-- The morphism of the upper circles of a renamed code. -/
theorem upperHom_map (e : X → Y) (upper : List (ℤ × List X)) :
    P.upperHom (upper.map (Prod.map id (List.map e))) =
      eqToHom (congrArg (tensorPow H)
          (show ((upper.map (Prod.map id (List.map e))).flatMap Prod.snd).length =
              (upper.flatMap Prod.snd).length by
            rw [flatMap_snd_map, List.length_map])) ≫
        P.upperHom upper := by
  induction upper with
  | nil =>
    change 𝟙 (𝟙_ C) = eqToHom _ ≫ 𝟙 (𝟙_ C)
    rw [Category.comp_id]
    exact (eqToHom_refl _ _).symm
  | cons c cs ih =>
    change (tensorPowAppend H (c.2.map e)
          ((cs.map (Prod.map id (List.map e))).flatMap Prod.snd)).inv ≫
        ((mulPow H (c.2.map e).length ≫ P.twistedIntegral c.1) ⊗ₘ
          P.upperHom (cs.map (Prod.map id (List.map e)))) ≫ (λ_ (𝟙_ C)).hom =
      eqToHom _ ≫ (tensorPowAppend H c.2 (cs.flatMap Prod.snd)).inv ≫
        ((mulPow H c.2.length ≫ P.twistedIntegral c.1) ⊗ₘ P.upperHom cs) ≫ (λ_ (𝟙_ C)).hom
    rw [ih, ← eqToHom_mulPow H (List.length_map (as := c.2) e),
      tensorPowAppend_inv_congr H c.2 (cs.flatMap Prod.snd) (c.2.map e)
        ((cs.map (Prod.map id (List.map e))).flatMap Prod.snd) (List.length_map e)
        (by rw [flatMap_snd_map, List.length_map])]
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]

variable [Preadditive C]

/-- **The names of the crossings do not matter.** Renaming the crossings of a code by an
injective map `e`, in the lists of the circles and in the exponents, does not change its
contraction. -/
theorem contraction_map [DecidableEq X] [DecidableEq Y] {e : X → Y}
    (he : Function.Injective e) (lower upper : List (ℤ × List X)) (n t : Y → ℤ) :
    Integrals.IsDiagramValue.contraction P (lower.map (Prod.map id (List.map e)))
        (upper.map (Prod.map id (List.map e)))
        n t =
      Integrals.IsDiagramValue.contraction P lower upper (fun x => n (e x)) (fun x => t (e x)) := by
  have hiff : ((lower.map (Prod.map id (List.map e))).flatMap Prod.snd).Perm
      ((upper.map (Prod.map id (List.map e))).flatMap Prod.snd) ↔
      (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd) := by
    rw [flatMap_snd_map, flatMap_snd_map, List.map_perm_map_iff he]
  by_cases h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)
  · have hs : sortWord ((lower.map (Prod.map id (List.map e))).flatMap Prod.snd)
        ((upper.map (Prod.map id (List.map e))).flatMap Prod.snd) 0 =
        sortWord (lower.flatMap Prod.snd) (upper.flatMap Prod.snd) 0 := by
      rw [flatMap_snd_map, flatMap_snd_map, sortWord_map he]
    rw
        [IsDiagramValue.contraction, IsDiagramValue.contraction, dif_pos h, dif_pos (hiff.2 h), hs,
        P.lowerHom_map,
      P.upperHom_map]
    simp only [Category.assoc]
    rw [eqToHom_swapWord_assoc H
      (show (lower.flatMap Prod.snd).length =
          ((lower.map (Prod.map id (List.map e))).flatMap Prod.snd).length by
        rw [flatMap_snd_map, List.length_map])]
    simp only [eqToHom_trans_assoc]
  · rw
      [IsDiagramValue.contraction, IsDiagramValue.contraction, dif_neg h, dif_neg fun h' => h
      (hiff.1 h')]

end Integrals

end Kuperberg
