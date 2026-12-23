/-
Renumbering the upper circles in Kuperberg's rule for a Hopf object.
-/
import Canon.Lemmas.Kuperberg.BlockSwap

/-!
# The order of the upper circles

Kuperberg's rule for a Hopf object places the upper circles of a diagram side by side, each on
its block of factors of the tensor power of `H`. This file shows what a renumbering of the
upper circles does to their morphism:

* `Kuperberg.Integrals.upperHom_swap`: exchanging the first two upper circles changes the
  morphism of the upper circles by the symmetry of their two blocks of factors.
* `Kuperberg.Integrals.exists_upperHom_perm`: the morphism of a rearranged list of upper
  circles is the morphism of the list, after a word of exchanges of neighbours which rearranges
  the crossings accordingly.

The integrals are morphisms to the unit object, on which the symmetry is the identity; so no
sign appears.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace Kuperberg

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {X : Type w} {H : C} [HopfObj H] (P : Integrals H)

/-- Two morphisms to the unit object, tensored in either order, differ by the symmetry. -/
theorem braiding_comp_tensorHom_unit {A B : C} (h₁ : A ⟶ 𝟙_ C) (h₂ : B ⟶ 𝟙_ C) :
    (β_ A B).hom ≫ (h₂ ⊗ₘ h₁) = h₁ ⊗ₘ h₂ := by
  rw [← BraidedCategory.braiding_naturality, braiding_tensorUnit_left, unitors_equal,
    Iso.hom_inv_id, Category.comp_id]

/-- Two morphisms to the unit object on two blocks which follow each other, with a third on the
rest, may be applied in either order after the symmetry of the two blocks; `p`, `c`, `d` and
`e` stand for the splittings of the tensor power into the blocks and the rest. -/
theorem upper_swap_aux {A B R U V Z Y : C} (h₁ : A ⟶ 𝟙_ C) (h₂ : B ⟶ 𝟙_ C) (u : R ⟶ 𝟙_ C)
    (p : U ⟶ A ⊗ V) (c : V ⟶ B ⊗ R) (d : A ⊗ R ≅ Z) (e : B ⊗ Z ≅ Y) :
    p ≫ (h₁ ⊗ₘ (c ≫ (h₂ ⊗ₘ u) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom =
      (p ≫ A ◁ c ≫ (α_ A B R).inv ≫ (β_ A B).hom ▷ R ≫ (α_ B A R).hom ≫ B ◁ d.hom ≫ e.hom) ≫
        e.inv ≫ (h₂ ⊗ₘ (d.inv ≫ (h₁ ⊗ₘ u) ≫ (λ_ (𝟙_ C)).hom)) ≫ (λ_ (𝟙_ C)).hom := by
  have key : (β_ A B).hom ▷ R ≫ (α_ B A R).hom ≫ (h₂ ⊗ₘ (h₁ ⊗ₘ u)) =
      (α_ A B R).hom ≫ (h₁ ⊗ₘ (h₂ ⊗ₘ u)) := by
    rw [← associator_naturality, ← associator_naturality, ← braiding_comp_tensorHom_unit h₁ h₂]
    simp [tensorHom_def]
  have e1 : B ◁ d.hom ≫ (h₂ ⊗ₘ (d.inv ≫ (h₁ ⊗ₘ u) ≫ (λ_ (𝟙_ C)).hom)) =
      (h₂ ⊗ₘ (h₁ ⊗ₘ u)) ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Iso.hom_inv_id_assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  have e2 : h₁ ⊗ₘ (c ≫ (h₂ ⊗ₘ u) ≫ (λ_ (𝟙_ C)).hom) =
      A ◁ c ≫ (h₁ ⊗ₘ (h₂ ⊗ₘ u)) ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [e2, reassoc_of% e1, reassoc_of% key, Iso.inv_hom_id_assoc]
  simp only [Category.assoc]

/-- Exchanging the first two upper circles: the morphism of the upper circles changes by the
symmetry of the two blocks of factors. -/
theorem Integrals.upperHom_swap (x y : ℤ × List X) (l : List (ℤ × List X)) :
    P.upperHom (x :: y :: l) =
      blockHom H x.2 y.2 (l.flatMap Prod.snd) ≫ P.upperHom (y :: x :: l) :=
  upper_swap_aux (mulPow H x.2.length ≫ P.twistedIntegral x.1)
    (mulPow H y.2.length ≫ P.twistedIntegral y.1) (P.upperHom l)
    (tensorPowAppend H x.2 (y.2 ++ l.flatMap Prod.snd)).inv
    (tensorPowAppend H y.2 (l.flatMap Prod.snd)).inv
    (tensorPowAppend H x.2 (l.flatMap Prod.snd))
    (tensorPowAppend H y.2 (x.2 ++ l.flatMap Prod.snd))

omit [SymmetricCategory C] in
/-- A morphism behind a block of factors, between the splittings of two tensor powers of equal
lengths. -/
theorem upper_cons_aux (H : C) (l₁ l₂ l₂' : List X) (e : l₂'.length = l₂.length)
    (f : tensorPow H l₂'.length ⟶ tensorPow H l₂'.length) {A : C}
    (h₁ : tensorPow H l₁.length ⟶ A) (g : tensorPow H l₂.length ⟶ A) :
    (tensorPowAppend H l₁ l₂').inv ≫ (h₁ ⊗ₘ (f ≫ eqToHom (congrArg (tensorPow H) e) ≫ g)) =
      ((tensorPowAppend H l₁ l₂').inv ≫ tensorPow H l₁.length ◁ f ≫
          (tensorPowAppend H l₁ l₂').hom) ≫
        eqToHom (congrArg (tensorPow H)
          (show (l₁ ++ l₂').length = (l₁ ++ l₂).length by
            rw [List.length_append, List.length_append, e])) ≫
        (tensorPowAppend H l₁ l₂).inv ≫ (h₁ ⊗ₘ g) := by
  rw [tensorPowAppend_inv_congr H l₁ l₂' l₁ l₂ rfl e.symm]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

/-- Renumbering the upper circles changes the morphism of the upper circles by a word of
exchanges of neighbours which rearranges the crossings accordingly. -/
theorem Integrals.exists_upperHom_perm {upper upper' : List (ℤ × List X)}
    (h : upper.Perm upper') :
    ∃ (w : List ℕ) (e : (upper'.flatMap Prod.snd).length = (upper.flatMap Prod.snd).length),
      applyWord w (upper'.flatMap Prod.snd) = upper.flatMap Prod.snd ∧
      P.upperHom upper' =
        swapWord H _ w ≫ eqToHom (congrArg (tensorPow H) e) ≫ P.upperHom upper := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, by simp [swapWord]⟩
  | @cons c l₁ l₂ _ ih =>
    obtain ⟨w, e, hw, hu⟩ := ih
    have e' : (c.2 ++ l₂.flatMap Prod.snd).length = (c.2 ++ l₁.flatMap Prod.snd).length := by
      rw [List.length_append, List.length_append, e]
    refine ⟨w.map (· + c.2.length), e', ?_, ?_⟩
    · change applyWord (w.map (· + c.2.length)) (c.2 ++ l₂.flatMap Prod.snd) =
        c.2 ++ l₁.flatMap Prod.snd
      rw [applyWord_map_add, hw]
    · change (tensorPowAppend H c.2 (l₂.flatMap Prod.snd)).inv ≫
          ((mulPow H c.2.length ≫ P.twistedIntegral c.1) ⊗ₘ P.upperHom l₂) ≫ (λ_ (𝟙_ C)).hom =
        swapWord H (c.2 ++ l₂.flatMap Prod.snd).length (w.map (· + c.2.length)) ≫
          eqToHom (congrArg (tensorPow H) e') ≫
          (tensorPowAppend H c.2 (l₁.flatMap Prod.snd)).inv ≫
          ((mulPow H c.2.length ≫ P.twistedIntegral c.1) ⊗ₘ P.upperHom l₁) ≫ (λ_ (𝟙_ C)).hom
      rw [hu, swapWord_map_add, ← Category.assoc, upper_cons_aux H c.2 _ _ e]
      simp only [Category.assoc]
  | swap x y l =>
    have e : (x.2 ++ (y.2 ++ l.flatMap Prod.snd)).length =
        (y.2 ++ (x.2 ++ l.flatMap Prod.snd)).length := by
      simp only [List.length_append]
      omega
    refine ⟨blockWord x.2.length y.2.length, e,
      applyWord_blockWord x.2 y.2 (l.flatMap Prod.snd), ?_⟩
    rw [P.upperHom_swap, ← swapWord_blockWord, Category.assoc]
    rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨w₁, e₁, hw₁, hu₁⟩ := ih₁
    obtain ⟨w₂, e₂, hw₂, hu₂⟩ := ih₂
    refine ⟨w₂ ++ w₁, e₂.trans e₁, ?_, ?_⟩
    · rw [applyWord_append, hw₂, hw₁]
    · rw [hu₂, hu₁, swapWord_append, Category.assoc, eqToHom_swapWord_assoc H e₂,
        eqToHom_trans_assoc]

end Kuperberg
