/-
The commutator of a monoid in a preadditive symmetric monoidal category.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PrimitivePart

/-!
# Commutators in a symmetric monoidal category

The commutator of a monoid `A` in a preadditive symmetric monoidal category is a Lie bracket.  The
commutators of `A ⊗ A` with the elements `x ⊗ 1` and `1 ⊗ x` are commutators in one factor, so that
the commutator of two primitive elements of a bimonoid is primitive.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.commutator`: the commutator `x y - y x`.

## Main results

* `FurtherTheorems.EtingofKazhdan.commutator_leibniz`: the Jacobi identity.
* `FurtherTheorems.EtingofKazhdan.inl_commutator`, `FurtherTheorems.EtingofKazhdan.inr_commutator`:
  commutators with `x ⊗ 1` and `1 ⊗ x`.
* `FurtherTheorems.EtingofKazhdan.commutator_primitiveDefect`: commutators of primitive elements.
-/

universe v u

open CategoryTheory MonoidalCategory Limits
open scoped ComonObj MonObj

namespace FurtherTheorems.EtingofKazhdan

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Braided

variable [BraidedCategory C] (A : C) [MonObj A]

/-- `(x ⊗ 1)(a ⊗ b) = x a ⊗ b`. -/
theorem inl_mul : inl A ▷ (A ⊗ A) ≫ μ[A ⊗ A] = (α_ A A A).inv ≫ μ[A] ▷ A := by
  have h : η[A] ▷ A ≫ (β_ A A).hom = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ η[A] := by
    rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (η[A] ▷ A ≫ (β_ A A).hom) ▷ A ⊗≫ (A ⊗ A) ◁ μ[A] ≫ μ[A] ▷ A := by
      rw [inl, MonObj.tensorObj.mul_def, tensorHom_def', tensorμ]
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ A ◁ (η[A] ▷ A ≫ μ[A]) ⊗≫ μ[A] ▷ A := by
      rw [h]
      monoidal
    _ = _ := by
      rw [MonObj.one_mul]
      monoidal

/-- `(1 ⊗ x)(a ⊗ b) = a ⊗ x b`. -/
theorem inr_mul : inr A ▷ (A ⊗ A) ≫ μ[A ⊗ A] = swapLeft A A A ≫ A ◁ μ[A] :=
  calc
    _ = 𝟙 _ ⊗≫ (η[A] ▷ ((A ⊗ A) ⊗ A) ≫ A ◁ ((β_ A A).hom ▷ A)) ⊗≫
        μ[A] ▷ (A ⊗ A) ≫ A ◁ μ[A] := by
      rw [inr, MonObj.tensorObj.mul_def, tensorHom_def, tensorμ]
      monoidal
    _ = 𝟙 _ ⊗≫ (β_ A A).hom ▷ A ⊗≫ (η[A] ▷ A ≫ μ[A]) ▷ (A ⊗ A) ⊗≫ A ◁ μ[A] := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [MonObj.one_mul, swapLeft]
      monoidal

/-- `(a ⊗ b)(x ⊗ 1) = a x ⊗ b`. -/
theorem mul_inl : (A ⊗ A) ◁ inl A ≫ μ[A ⊗ A] =
    (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫ μ[A] ▷ A :=
  calc
    _ = 𝟙 _ ⊗≫ ((A ⊗ A ⊗ A) ◁ η[A] ≫ (A ◁ (β_ A A).hom) ▷ A) ⊗≫
        (A ⊗ A) ◁ μ[A] ≫ μ[A] ▷ A := by
      rw [inl, MonObj.tensorObj.mul_def, tensorHom_def', tensorμ]
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ A A).hom ⊗≫ A ◁ A ◁ (A ◁ η[A] ≫ μ[A]) ⊗≫ μ[A] ▷ A := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [MonObj.mul_one]
      monoidal

/-- `(a ⊗ b)(1 ⊗ x) = a ⊗ b x`. -/
theorem mul_inr : (A ⊗ A) ◁ inr A ≫ μ[A ⊗ A] = (α_ A A A).hom ≫ A ◁ μ[A] := by
  have h : A ◁ η[A] ≫ (β_ A A).hom = (ρ_ A).hom ≫ (λ_ A).inv ≫ η[A] ▷ A := by
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (A ◁ η[A] ≫ (β_ A A).hom) ▷ A ⊗≫ μ[A] ▷ (A ⊗ A) ≫ A ◁ μ[A] := by
      rw [inr, MonObj.tensorObj.mul_def, tensorHom_def, tensorμ]
      monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ η[A] ≫ μ[A]) ▷ (A ⊗ A) ⊗≫ A ◁ μ[A] := by
      rw [h]
      monoidal
    _ = _ := by
      rw [MonObj.mul_one]
      monoidal

end Braided

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C] {X Y : C}

/-- Tensoring on the left respects differences. -/
theorem whiskerLeft_sub (Z : C) (f g : X ⟶ Y) : Z ◁ (f - g) = Z ◁ f - Z ◁ g :=
  (tensorLeft Z).map_sub

/-- Tensoring on the right respects differences. -/
theorem sub_whiskerRight (f g : X ⟶ Y) (Z : C) : (f - g) ▷ Z = f ▷ Z - g ▷ Z :=
  (tensorRight Z).map_sub

/-- Tensoring on the left respects opposites. -/
theorem whiskerLeft_neg (Z : C) (f : X ⟶ Y) : Z ◁ (-f) = -(Z ◁ f) :=
  (tensorLeft Z).map_neg

/-- Tensoring on the right respects opposites. -/
theorem neg_whiskerRight (f : X ⟶ Y) (Z : C) : (-f) ▷ Z = -(f ▷ Z) :=
  (tensorRight Z).map_neg

end Preadditive

section Symmetric

variable [SymmetricCategory C] (X Y Z : C)

/-- Exchanging the last two of three factors twice. -/
theorem whiskerLeft_symmetry : X ◁ (β_ Y Z).hom ≫ X ◁ (β_ Z Y).hom = 𝟙 (X ⊗ Y ⊗ Z) := by
  rw [← MonoidalCategory.whiskerLeft_comp, SymmetricCategory.symmetry,
    MonoidalCategory.whiskerLeft_id]

/-- The two ways to reverse the order of three factors agree. -/
theorem swapLeft_braiding_swapLeft :
    swapLeft X Y Z ≫ Y ◁ (β_ X Z).hom ≫ swapLeft Y Z X =
      X ◁ (β_ Y Z).hom ≫ swapLeft X Z Y ≫ Z ◁ (β_ X Y).hom := by
  simp only [swapLeft, Category.assoc]
  exact BraidedCategory.yang_baxter X Y Z

end Symmetric

variable [SymmetricCategory C] [Preadditive C] (A : C) [MonObj A]

/-- The commutator `x y - y x` of a monoid. -/
def commutator : A ⊗ A ⟶ A :=
  μ[A] - (β_ A A).hom ≫ μ[A]

/-- The commutator is antisymmetric. -/
theorem braiding_commutator : (β_ A A).hom ≫ commutator A = -commutator A := by
  rw [commutator, Preadditive.comp_sub, SymmetricCategory.symmetry_assoc, neg_sub]

variable {A} in
/-- A morphism of monoids respects commutators. -/
theorem commutator_comp {A' : C} [MonObj A'] (f : A ⟶ A') [IsMonHom f] :
    commutator A ≫ f = (f ⊗ₘ f) ≫ commutator A' := by
  rw [commutator, commutator, Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc,
    IsMonHom.mul_hom, BraidedCategory.braiding_naturality_assoc]

/-- The unit commutes with everything. -/
theorem one_commutator : A ◁ η[A] ≫ commutator A = 0 := by
  rw [commutator, Preadditive.comp_sub, BraidedCategory.braiding_naturality_right_assoc,
    MonObj.one_mul, MonObj.mul_one]
  simp

variable [MonoidalPreadditive C]

/-- The Jacobi identity `⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆` for commutators. -/
theorem commutator_leibniz : A ◁ commutator A ≫ commutator A =
    (α_ A A A).inv ≫ commutator A ▷ A ≫ commutator A +
      swapLeft A A A ≫ A ◁ commutator A ≫ commutator A := by
  -- all products as products in the order `x (y z)` after a permutation
  obtain ⟨m, hm⟩ : ∃ m, m = A ◁ μ[A] ≫ μ[A] := ⟨_, rfl⟩
  have h1 : (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] = m := by simp [hm]
  have h2 : A ◁ μ[A] ≫ (β_ A A).hom ≫ μ[A] = swapLeft A A A ≫ A ◁ (β_ A A).hom ≫ m := by
    rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_tensor_right_hom,
      swapLeft, hm]
    simp
  have h3 : (α_ A A A).inv ≫ μ[A] ▷ A ≫ (β_ A A).hom ≫ μ[A] =
      A ◁ (β_ A A).hom ≫ swapLeft A A A ≫ m := by
    rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_tensor_left_hom,
      swapLeft, hm]
    simp
  have h4 : ∀ {Z : C} (f : (A ⊗ A) ⊗ A ⟶ Z),
      (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ f = swapLeft A A A ≫ (α_ A A A).inv ≫ f := by
    simp [swapLeft]
  have h5 : A ◁ commutator A ≫ commutator A = m - swapLeft A A A ≫ A ◁ (β_ A A).hom ≫ m -
      (A ◁ (β_ A A).hom ≫ m - A ◁ (β_ A A).hom ≫ swapLeft A A A ≫ A ◁ (β_ A A).hom ≫ m) := by
    simp only [commutator, whiskerLeft_sub, Preadditive.sub_comp, Preadditive.comp_sub,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, h2, ← hm]
    abel
  have h6 : (α_ A A A).inv ≫ commutator A ▷ A ≫ commutator A =
      m - A ◁ (β_ A A).hom ≫ swapLeft A A A ≫ m - (swapLeft A A A ≫ m -
        swapLeft A A A ≫ A ◁ (β_ A A).hom ≫ swapLeft A A A ≫ m) := by
    simp only [commutator, sub_whiskerRight, Preadditive.sub_comp, Preadditive.comp_sub,
      comp_whiskerRight, Category.assoc, h4, h1, h3]
    abel
  rw [h6, h5]
  simp only [Preadditive.comp_sub, reassoc_of% swapLeft_swapLeft]
  have h7 := congrArg (· ≫ A ◁ (β_ A A).hom ≫ m) (swapLeft_braiding_swapLeft A A A)
  simp only [Category.assoc, reassoc_of% whiskerLeft_symmetry] at h7
  have h8 := congrArg (· ≫ m) (swapLeft_braiding_swapLeft A A A)
  simp only [Category.assoc] at h8
  rw [h7, h8]
  abel

/-- `⁅x ⊗ 1, a ⊗ b⁆ = ⁅x, a⁆ ⊗ b`. -/
theorem inl_commutator :
    inl A ▷ (A ⊗ A) ≫ commutator (A ⊗ A) = (α_ A A A).inv ≫ commutator A ▷ A := by
  have h : inl A ▷ (A ⊗ A) ≫ (β_ (A ⊗ A) (A ⊗ A)).hom ≫ μ[A ⊗ A] =
      (α_ A A A).inv ≫ (β_ A A).hom ▷ A ≫ μ[A] ▷ A := by
    rw [BraidedCategory.braiding_naturality_left_assoc, mul_inl,
      BraidedCategory.braiding_tensor_right_hom]
    simp [reassoc_of% whiskerLeft_symmetry]
  rw [commutator, Preadditive.comp_sub, inl_mul, h, commutator, sub_whiskerRight,
    Preadditive.comp_sub, comp_whiskerRight]

/-- `⁅1 ⊗ x, a ⊗ b⁆ = a ⊗ ⁅x, b⁆`. -/
theorem inr_commutator :
    inr A ▷ (A ⊗ A) ≫ commutator (A ⊗ A) = swapLeft A A A ≫ A ◁ commutator A := by
  have h : inr A ▷ (A ⊗ A) ≫ (β_ (A ⊗ A) (A ⊗ A)).hom ≫ μ[A ⊗ A] =
      swapLeft A A A ≫ A ◁ (β_ A A).hom ≫ A ◁ μ[A] := by
    rw [BraidedCategory.braiding_naturality_left_assoc, mul_inr,
      BraidedCategory.braiding_tensor_right_hom]
    simp [swapLeft]
  rw [commutator, Preadditive.comp_sub, inr_mul, h, commutator, whiskerLeft_sub,
    Preadditive.comp_sub, MonoidalCategory.whiskerLeft_comp]

/-- The commutator of `x ⊗ 1 + 1 ⊗ x` and `y ⊗ 1 + 1 ⊗ y`. -/
theorem inl_add_inr_commutator :
    ((inl A + inr A) ⊗ₘ (inl A + inr A)) ≫ commutator (A ⊗ A) =
      commutator A ≫ (inl A + inr A) := by
  have h1 : A ◁ inl A ≫ (α_ A A A).inv ≫ commutator A ▷ A = commutator A ≫ inl A :=
    calc
      _ = 𝟙 _ ⊗≫ ((A ⊗ A) ◁ η[A] ≫ commutator A ▷ A) ⊗≫ 𝟙 _ := by
        rw [inl]
        monoidal
      _ = _ := by
        rw [whisker_exchange, inl]
        monoidal
  have h2 : A ◁ inr A ≫ (α_ A A A).inv ≫ commutator A ▷ A = 0 :=
    calc
      _ = 𝟙 _ ⊗≫ (A ◁ η[A] ≫ commutator A) ▷ A ⊗≫ 𝟙 _ := by
        rw [inr]
        monoidal
      _ = _ := by
        rw [one_commutator]
        simp [monoidalComp]
  have h3 : A ◁ inl A ≫ swapLeft A A A ≫ A ◁ commutator A = 0 :=
    calc
      _ = 𝟙 _ ⊗≫ ((A ⊗ A) ◁ η[A] ≫ (β_ A A).hom ▷ A) ⊗≫ A ◁ commutator A := by
        rw [inl, swapLeft]
        monoidal
      _ = 𝟙 _ ⊗≫ (β_ A A).hom ⊗≫ A ◁ (A ◁ η[A] ≫ commutator A) := by
        rw [whisker_exchange]
        monoidal
      _ = _ := by
        rw [one_commutator]
        simp [monoidalComp]
  have h4 : A ◁ inr A ≫ swapLeft A A A ≫ A ◁ commutator A = commutator A ≫ inr A := by
    have h : A ◁ η[A] ≫ (β_ A A).hom = (ρ_ A).hom ≫ (λ_ A).inv ≫ η[A] ▷ A := by
      rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right, Category.assoc]
    calc
      _ = 𝟙 _ ⊗≫ (A ◁ η[A] ≫ (β_ A A).hom) ▷ A ⊗≫ A ◁ commutator A := by
        rw [inr, swapLeft]
        monoidal
      _ = 𝟙 _ ⊗≫ (η[A] ▷ (A ⊗ A) ≫ A ◁ commutator A) := by
        rw [h]
        monoidal
      _ = _ := by
        rw [← whisker_exchange, inr]
        monoidal
  rw [tensorHom_def', Category.assoc, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
    inl_commutator, inr_commutator, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.comp_add, h1, h2, h3, h4, Preadditive.comp_add, add_zero,
    zero_add]

/-- The commutator of two primitive elements of a bimonoid is primitive. -/
theorem commutator_primitiveDefect {B X Y : C} [BimonObj B] {f : X ⟶ B} {g : Y ⟶ B}
    (hf : f ≫ primitiveDefect B = 0) (hg : g ≫ primitiveDefect B = 0) :
    (f ⊗ₘ g) ≫ commutator B ≫ primitiveDefect B = 0 := by
  have h : ∀ {Z : C} {f : Z ⟶ B}, f ≫ primitiveDefect B = 0 → f ≫ Δ[B] = f ≫ (inl B + inr B) :=
    fun h => by
      rw [primitiveDefect, sub_sub, Preadditive.comp_sub] at h
      exact sub_eq_zero.mp h
  have : IsMonHom Δ[B] := ⟨BimonObj.one_comul B, BimonObj.mul_comul B⟩
  rw [primitiveDefect, sub_sub, Preadditive.comp_sub, Preadditive.comp_sub, sub_eq_zero,
    commutator_comp, ← inl_add_inr_commutator, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, h hf, h hg]

end FurtherTheorems.EtingofKazhdan
