/-
Separability and uniqueness of an algebra on a direct sum of the unit object and a boson.
-/
import Canon.Lemmas.TensorCat.SeparableCopairing
import Canon.Lemmas.TensorCat.Unitary.BosonAlgebra

/-!
# Algebras on a direct sum of the unit object and an object of order two

Let `A` be an algebra on a direct sum `𝟙 ⊕ X` in which the product of the summand `X` with itself
is an isomorphism `ε : X ⊗ X ≅ 𝟙` (`TensorCat.IsBosonSum`).

* `TensorCat.IsBosonSum.isSeparableAlgebra`: the algebra is separable when `2` is invertible.
* `TensorCat.IsBosonSum.exists_iso`: two such algebras whose isomorphisms `X ⊗ X ≅ 𝟙` differ by a
  square are isomorphic.
-/

open CategoryTheory MonoidalCategory MonObj

universe w v u

namespace TensorCat.IsBosonSum

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The product of a morphism `y` to an algebra with the first factor of a copairing
`n ≫ (x₁ ⊗ x₂)`. -/
theorem comp_whiskerLeft_comp_mul_whiskerRight {X₁ X₂ Y : C} (n : 𝟙_ C ⟶ X₁ ⊗ X₂) (x₁ : X₁ ⟶ A)
    (x₂ : X₂ ⟶ A) (y : Y ⟶ A) :
    y ≫ (ρ_ A).inv ≫ A ◁ (n ≫ (x₁ ⊗ₘ x₂)) ≫ (α_ A A A).inv ≫ μ[A] ▷ A =
      (ρ_ Y).inv ≫ Y ◁ n ≫ (α_ Y X₁ X₂).inv ≫ (((y ⊗ₘ x₁) ≫ μ[A]) ⊗ₘ x₂) := by
  have h1 : y ▷ 𝟙_ C ≫ A ◁ (n ≫ (x₁ ⊗ₘ x₂)) = Y ◁ n ≫ (y ⊗ₘ (x₁ ⊗ₘ x₂)) := by
    rw [← tensorHom_id, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, Category.id_comp]
  have h2 : ((y ⊗ₘ x₁) ⊗ₘ x₂) ≫ μ[A] ▷ A = ((y ⊗ₘ x₁) ≫ μ[A]) ⊗ₘ x₂ := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  rw [rightUnitor_inv_naturality_assoc, reassoc_of% h1, associator_inv_naturality_assoc, h2]

end Monoidal

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
  {A : C} [MonObj A] {X : C} {r : X ⟶ A} {p : A ⟶ 𝟙_ C} {q : A ⟶ X} {ε : X ⊗ X ≅ 𝟙_ C}

/-- The comultiplication of the algebra `𝟙 ⊕ X` is the left multiplication on the first factor of
its value at the unit. -/
theorem whiskerLeft_one_comul (h : IsBosonSum A r p q ε) :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ comul A r p q ε) ≫ (α_ A A A).inv ≫ μ[A] ▷ A = comul A r p q ε := by
  have hε : (ρ_ X).inv ≫ X ◁ ε.inv ≫ (α_ X X X).inv ≫ ε.hom ▷ X = (λ_ X).inv := by
    rw [← cancel_mono (λ_ X).hom]
    simp only [Category.assoc, h.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.inv_hom_id]
  have ht : ∀ {U V W : C} (f : U ⟶ V) (x : V ⟶ A) (y : W ⟶ A),
      (f ≫ x) ⊗ₘ y = f ▷ W ≫ (x ⊗ₘ y) := fun f x y => by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have ext : ∀ {f g : A ⟶ A ⊗ A}, η[A] ≫ f = η[A] ≫ g → r ≫ f = r ≫ g → f = g := by
    intro f g h₀ h₁
    rw [← Category.id_comp f, ← Category.id_comp g, ← h.total]
    simp only [Preadditive.add_comp, Category.assoc, h₀, h₁]
  refine ext ?_ ?_
  · rw [h.one_comp_comul, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      Preadditive.comp_add, Preadditive.comp_add, comp_whiskerLeft_comp_mul_whiskerRight,
      comp_whiskerLeft_comp_mul_whiskerRight, one_tensorHom_one_comp_mul, one_tensorHom_comp_mul,
      ht, ht]
    congr 1
    · monoidal
    · have : (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ ε.inv ≫ (α_ (𝟙_ C) X X).inv ≫ (λ_ X).hom ▷ X = ε.inv := by
        rw [← unitors_inv_equal, ← leftUnitor_inv_naturality_assoc]
        monoidal
      simpa only [Category.assoc] using congrArg (· ≫ (r ⊗ₘ r)) this
  · rw [h.one_comp_comul, h.r_comp_comul, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
      comp_whiskerLeft_comp_mul_whiskerRight, comp_whiskerLeft_comp_mul_whiskerRight,
      tensorHom_one_comp_mul, h.mul, ht, ht, reassoc_of% hε, add_comm]
    congr 1
    monoidal

variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

/-- The algebra `𝟙 ⊕ X` is separable when `2` is invertible: half of the comultiplication is a
section of the multiplication. -/
theorem isSeparableAlgebra (h2 : (2 : k) ≠ 0) (h : IsBosonSum A r p q ε) :
    IsSeparableAlgebra A := by
  refine isSeparableAlgebra_of_copairing ((2 : k)⁻¹ • (η[A] ≫ comul A r p q ε)) ?_ ?_
  · have h1 : (λ_ A).inv ≫ (η[A] ≫ comul A r p q ε) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
        comul A r p q ε := by
      rw [comp_whiskerRight, Category.assoc, h.frobenius, MonObj.one_mul_assoc,
        Iso.inv_hom_id_assoc]
    rw [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, h1, whiskerLeft_one_comul h]
  · rw [Linear.smul_comp, Category.assoc, h.comul_comp_mul, Preadditive.comp_add,
      Category.comp_id, ← two_smul k, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Two algebras on a direct sum of the unit object and `X` whose multiplications `X ⊗ X ≅ 𝟙` differ
by the square of a scalar are isomorphic. -/
theorem exists_iso {B : C} [MonObj B] {r' : X ⟶ B} {p' : B ⟶ 𝟙_ C} {q' : B ⟶ X} {ε' : X ⊗ X ≅ 𝟙_ C}
    (hA : IsBosonSum A r p q ε) (hB : IsBosonSum B r' p' q' ε') {d : k} (hd : d ≠ 0)
    (h : ε'.hom = (d * d) • ε.hom) : ∃ e : B ≅ A, IsMonHom e.hom := by
  have h₀ : η[B] ≫ (p' ≫ η[A] + d • q' ≫ r) = η[A] := by
    rw [Preadditive.comp_add, Linear.comp_smul, reassoc_of% hB.one_comp_p,
      reassoc_of% hB.one_comp_q, Limits.zero_comp, smul_zero, add_zero]
  have h₁ : r' ≫ (p' ≫ η[A] + d • q' ≫ r) = d • r := by
    rw [Preadditive.comp_add, Linear.comp_smul, reassoc_of% hB.r_comp_p, reassoc_of% hB.r_comp_q,
      Limits.zero_comp, zero_add]
  refine ⟨⟨p' ≫ η[A] + d • q' ≫ r, p ≫ η[B] + d⁻¹ • q ≫ r', ?_, ?_⟩, ⟨h₀, hB.hom_ext ?_ ?_ ?_ ?_⟩⟩
  · rw [← hB.total]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Linear.smul_comp,
      Linear.comp_smul, reassoc_of% hA.one_comp_p, reassoc_of% hA.one_comp_q,
      reassoc_of% hA.r_comp_p, reassoc_of% hA.r_comp_q, Limits.zero_comp, Limits.comp_zero,
      smul_zero, add_zero, zero_add, smul_smul]
    rw [inv_mul_cancel₀ hd, one_smul]
  · rw [← hA.total]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Linear.smul_comp,
      Linear.comp_smul, reassoc_of% hB.one_comp_p, reassoc_of% hB.one_comp_q,
      reassoc_of% hB.r_comp_p, reassoc_of% hB.r_comp_q, Limits.zero_comp, Limits.comp_zero,
      smul_zero, add_zero, zero_add, smul_smul]
    rw [mul_inv_cancel₀ hd, one_smul]
  · dsimp only
    rw [tensorHom_comp_tensorHom_assoc, h₀, reassoc_of% one_tensorHom_one_comp_mul, h₀,
      one_tensorHom_one_comp_mul]
  · dsimp only
    rw [tensorHom_comp_tensorHom_assoc, h₀, h₁, reassoc_of% one_tensorHom_comp_mul, h₁,
      one_tensorHom_comp_mul, Linear.comp_smul]
  · dsimp only
    rw [tensorHom_comp_tensorHom_assoc, h₀, h₁, reassoc_of% tensorHom_one_comp_mul, h₁,
      tensorHom_one_comp_mul, Linear.comp_smul]
  · dsimp only
    have h₂ : ((d • r) ⊗ₘ (d • r)) ≫ μ[A] = (d * d) • (r ⊗ₘ r) ≫ μ[A] := by
      rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
        Linear.smul_comp]
    rw [tensorHom_comp_tensorHom_assoc, h₁, reassoc_of% hB.mul, h₀, h₂, hA.mul, h, Linear.smul_comp]

end TensorCat.IsBosonSum
