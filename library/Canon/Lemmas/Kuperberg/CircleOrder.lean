/-
Kuperberg's rule for a Hopf object does not depend on the order of the circles.
-/
import Canon.Lemmas.Kuperberg.CircleOrderUpper

/-!
# The order of the circles in Kuperberg's rule for a Hopf object

Kuperberg's contraction for a Hopf object places the lower circles of a diagram side by side,
then the crossings, then the upper circles, and between them the symmetry of the category which
sorts the crossings from the order of the lower circles into the order of the upper circles. The
order in which the circles are listed is a choice. This file shows that it has no effect.

* `Kuperberg.Integrals.lowerHom_swap`: two lower circles which follow each other, in the other
  order, are the same morphism followed by the symmetry of their two blocks of factors.
* `Kuperberg.Integrals.exists_lowerHom_perm`: the morphism of the lower circles in another order
  is the first followed by a word of exchanges of neighbours, which sorts the crossings from the
  one order into the other.
* `Kuperberg.Integrals.contraction_perm`: the contraction does not depend on the order of the
  lower circles and of the upper circles, when no crossing stands twice on the lower circles.

The upper circles are treated in `Canon.Lemmas.Kuperberg.CircleOrderUpper`
(`Kuperberg.Integrals.exists_upperHom_perm`). The word which sorts the crossings is determined,
as a morphism, by what it does to a list without repetitions
(`Kuperberg.swapWord_eq_of_applyWord_eq`).
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

universe w v u

namespace Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {X : Type w}

/-- The symmetry of the unit object with itself does nothing. -/
@[reassoc]
theorem braiding_unit_unit_aux :
    (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
        (β_ (𝟙_ C) (𝟙_ C)).hom ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv := by
  rw [braiding_tensorUnit_left]
  monoidal

/-- Three morphisms side by side pass the symmetry of the first two targets. -/
@[reassoc]
theorem tensorHom_braiding_aux {A A' B B' R R' : C} (g₁ : A' ⟶ A) (g₂ : B' ⟶ B) (ρ : R' ⟶ R) :
    (g₁ ⊗ₘ (g₂ ⊗ₘ ρ)) ≫ (α_ A B R).inv ≫ (β_ A B).hom ▷ R ≫ (α_ B A R).hom =
      (α_ A' B' R').inv ≫ (β_ A' B').hom ▷ R' ≫ (α_ B' A' R').hom ≫ (g₂ ⊗ₘ (g₁ ⊗ₘ ρ)) := by
  rw [associator_inv_naturality_assoc, ← associator_naturality, ← tensorHom_id, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    BraidedCategory.braiding_naturality, Category.comp_id, Category.id_comp]

/-- Two blocks made from the unit object, side by side before a third morphism, followed by the
symmetry of the two blocks: the blocks in the other order. -/
theorem lower_block_aux {A B R V₁ W₁ V₂ W₂ : C} (g₁ : 𝟙_ C ⟶ A) (g₂ : 𝟙_ C ⟶ B)
    (ρ : 𝟙_ C ⟶ R) (q₁ : B ⊗ R ≅ V₁) (q₂ : A ⊗ V₁ ≅ W₁) (q₃ : A ⊗ R ⟶ V₂) (q₄ : B ⊗ V₂ ⟶ W₂) :
    ((λ_ (𝟙_ C)).inv ≫ (g₁ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (g₂ ⊗ₘ ρ) ≫ q₁.hom)) ≫ q₂.hom) ≫
        (q₂.inv ≫ A ◁ q₁.inv ≫ (α_ A B R).inv ≫ (β_ A B).hom ▷ R ≫ (α_ B A R).hom ≫
          B ◁ q₃ ≫ q₄) =
      (λ_ (𝟙_ C)).inv ≫ (g₂ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (g₁ ⊗ₘ ρ) ≫ q₃)) ≫ q₄ := by
  have e₁ : (g₁ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (g₂ ⊗ₘ ρ) ≫ q₁.hom)) =
      𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (g₁ ⊗ₘ (g₂ ⊗ₘ ρ)) ≫ A ◁ q₁.hom := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  have e₂ : (g₂ ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (g₁ ⊗ₘ ρ) ≫ q₃)) =
      𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (g₂ ⊗ₘ (g₁ ⊗ₘ ρ)) ≫ B ◁ q₃ := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  rw [e₁, e₂]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc A q₁.hom, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
    tensorHom_braiding_aux_assoc, braiding_unit_unit_aux_assoc]

section Integrals

variable {H : C} [HopfObj H] (P : Integrals H)

/-- Two lower circles which follow each other, in the other order: the morphism of the lower
circles followed by the symmetry of the two blocks of factors. -/
theorem Integrals.lowerHom_swap (f : X → (H ⟶ H)) (c₁ c₂ : ℤ × List X)
    (cs : List (ℤ × List X)) :
    P.lowerHom f (c₂ :: c₁ :: cs) =
      P.lowerHom f (c₁ :: c₂ :: cs) ≫ blockHom H c₁.2 c₂.2 (cs.flatMap Prod.snd) :=
  (lower_block_aux _ _ (P.lowerHom f cs) (tensorPowAppend H c₂.2 (cs.flatMap Prod.snd))
    (tensorPowAppend H c₁.2 (c₂.2 ++ cs.flatMap Prod.snd))
    (tensorPowAppend H c₁.2 (cs.flatMap Prod.snd)).hom
    (tensorPowAppend H c₂.2 (c₁.2 ++ cs.flatMap Prod.snd)).hom).symm

/-- A block of factors before a morphism which changes by a word of exchanges: the whole changes
by the shifted word. -/
theorem lower_cons_aux (H : C) (l r r' : List X) (G : 𝟙_ C ⟶ tensorPow H l.length)
    (L : 𝟙_ C ⟶ tensorPow H r.length) (w : List ℕ) (e : r.length = r'.length) :
    (λ_ (𝟙_ C)).inv ≫
        (G ⊗ₘ (L ≫ swapWord H r.length w ≫ eqToHom (congrArg (tensorPow H) e))) ≫
        (tensorPowAppend H l r').hom =
      ((λ_ (𝟙_ C)).inv ≫ (G ⊗ₘ L) ≫ (tensorPowAppend H l r).hom) ≫
        swapWord H (l ++ r).length (w.map (· + l.length)) ≫
        eqToHom (congrArg (tensorPow H)
          (show (l ++ r).length = (l ++ r').length by
            rw [List.length_append, List.length_append, e])) := by
  rw [swapWord_map_add, tensorPowAppend_hom_congr H l r l r' rfl e.symm]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, eqToHom_refl, tensorHom_comp_tensorHom_assoc,
    Category.comp_id, eqToHom_trans]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- Renumbering the lower circles changes the morphism of the lower circles by a word of
exchanges of neighbours which rearranges the crossings accordingly. -/
theorem Integrals.exists_lowerHom_perm (f : X → (H ⟶ H)) {lower lower' : List (ℤ × List X)}
    (h : lower.Perm lower') :
    ∃ (w : List ℕ) (e : (lower.flatMap Prod.snd).length = (lower'.flatMap Prod.snd).length),
      applyWord w (lower.flatMap Prod.snd) = lower'.flatMap Prod.snd ∧
      P.lowerHom f lower' =
        P.lowerHom f lower ≫ swapWord H _ w ≫ eqToHom (congrArg (tensorPow H) e) := by
  induction h with
  | nil =>
    refine ⟨[], rfl, rfl, ?_⟩
    change _ = P.lowerHom f [] ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
  | @cons c cs cs' _ ih =>
    obtain ⟨w, e, hw, hl⟩ := ih
    refine ⟨w.map (· + c.2.length), ?_, ?_, ?_⟩
    · change (c.2 ++ cs.flatMap Prod.snd).length = (c.2 ++ cs'.flatMap Prod.snd).length
      rw [List.length_append, List.length_append, e]
    · change applyWord _ (c.2 ++ cs.flatMap Prod.snd) = c.2 ++ cs'.flatMap Prod.snd
      rw [applyWord_map_add, hw]
    · change (λ_ (𝟙_ C)).inv ≫ (_ ⊗ₘ P.lowerHom f cs') ≫ _ = _
      rw [hl]
      exact lower_cons_aux H c.2 _ _ _ _ w e
  | swap c₁ c₂ cs =>
    refine ⟨blockWord c₂.2.length c₁.2.length, ?_, ?_, ?_⟩
    · change (c₂.2 ++ (c₁.2 ++ cs.flatMap Prod.snd)).length =
        (c₁.2 ++ (c₂.2 ++ cs.flatMap Prod.snd)).length
      simp only [List.length_append]
      omega
    · exact applyWord_blockWord c₂.2 c₁.2 (cs.flatMap Prod.snd)
    · rw [Integrals.lowerHom_swap P f c₂ c₁ cs, ← swapWord_blockWord]
      rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨w₁, e₁, hw₁, hl₁⟩ := ih₁
    obtain ⟨w₂, e₂, hw₂, hl₂⟩ := ih₂
    refine ⟨w₁ ++ w₂, e₁.trans e₂, ?_, ?_⟩
    · rw [applyWord_append, hw₁, hw₂]
    · rw [hl₂, hl₁, swapWord_append]
      simp only [Category.assoc]
      rw [eqToHom_swapWord_assoc H e₁ w₂, eqToHom_trans]

/-- Three words of exchanges between tensor powers of equal lengths are one word. -/
@[reassoc]
theorem swapWord_eqToHom_three (H : C) {a b c d : ℕ} (e₁ : a = b) (e₂ : b = c) (e₃ : c = d)
    (v₁ v₂ v₃ : List ℕ) :
    swapWord H a v₁ ≫ eqToHom (congrArg (tensorPow H) e₁) ≫ swapWord H b v₂ ≫
        eqToHom (congrArg (tensorPow H) e₂) ≫ swapWord H c v₃ ≫
        eqToHom (congrArg (tensorPow H) e₃) =
      swapWord H a (v₁ ++ (v₂ ++ v₃)) ≫
        eqToHom (congrArg (tensorPow H) (e₁.trans (e₂.trans e₃))) := by
  subst e₁ e₂ e₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, swapWord_append]

variable [Preadditive C]

/-- **The order of the circles does not matter.** Kuperberg's contraction for a Hopf object does
not change when the lower circles and the upper circles of a code are listed in another order,
if no crossing stands twice on the lower circles. -/
theorem Integrals.contraction_perm [DecidableEq X] {lower lower' upper upper' : List (ℤ × List X)}
    (hl : lower.Perm lower') (hu : upper.Perm upper')
    (hnd : (lower.flatMap Prod.snd).Nodup) (n t : X → ℤ) :
    IsDiagramValue.contraction P lower' upper' n t =
      IsDiagramValue.contraction P lower upper n t := by
  have hL : (lower.flatMap Prod.snd).Perm (lower'.flatMap Prod.snd) := hl.flatMap_right _
  have hU : (upper.flatMap Prod.snd).Perm (upper'.flatMap Prod.snd) := hu.flatMap_right _
  by_cases h : (lower.flatMap Prod.snd).Perm (upper.flatMap Prod.snd)
  · have h' : (lower'.flatMap Prod.snd).Perm (upper'.flatMap Prod.snd) :=
      hL.symm.trans (h.trans hU)
    obtain ⟨w₁, e₁, hw₁, hl₁⟩ :=
      P.exists_lowerHom_perm (fun x => P.crossing (n x) (t x)) hl
    obtain ⟨w₂, e₂, hw₂, hu₂⟩ := P.exists_upperHom_perm hu
    have hs₁ := applyWord_sortWord h' []
    have hs₂ := applyWord_sortWord h []
    simp only [List.length_nil, List.nil_append] at hs₁ hs₂
    have hw : applyWord (w₁ ++ (sortWord (lower'.flatMap Prod.snd) (upper'.flatMap Prod.snd) 0 ++
        w₂)) (lower.flatMap Prod.snd) =
        applyWord (sortWord (lower.flatMap Prod.snd) (upper.flatMap Prod.snd) 0)
          (lower.flatMap Prod.snd) := by
      rw [applyWord_append, applyWord_append, hw₁, hs₁, hw₂, hs₂]
    rw [IsDiagramValue.contraction, dif_pos h', IsDiagramValue.contraction, dif_pos h, hl₁, hu₂]
    simp only [Category.assoc]
    rw [swapWord_eqToHom_three_assoc H e₁ h'.length_eq e₂,
      swapWord_eq_of_applyWord_eq H hnd hw]
  · have h' : ¬ (lower'.flatMap Prod.snd).Perm (upper'.flatMap Prod.snd) := fun h' =>
      h (hL.trans (h'.trans hU.symm))
    rw [IsDiagramValue.contraction, dif_neg h', IsDiagramValue.contraction, dif_neg h]

end Integrals

end Kuperberg
