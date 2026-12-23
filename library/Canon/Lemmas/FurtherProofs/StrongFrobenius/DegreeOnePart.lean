/-
The part of degree one of a connected special Frobenius algebra of a graded fusion category.
-/
import Canon.Lemmas.GaloisPresentation.DegreeOneFrobenius
import Canon.Lemmas.FurtherProofs.StrongFrobenius.GradedSupport

/-!
# The part of degree one of a connected special Frobenius algebra

Let `D` be a fusion category graded by a finite group `G` and `B` a connected special Frobenius
algebra of `D`.  A subalgebra of `B` that is its part of degree `1` is again a connected special
Frobenius algebra (`isSpecialFrobenius_of_proj_one`): for the copairing `b` of `B` and the subgroup
`H` of the degrees of `B`, the part of bidegree `(1, 1)` of `|H| • b` is a central copairing of the
subalgebra whose product is the unit.
-/

universe w x v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj Module TensorCat

namespace FurtherProofs.StrongFrobenius

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] {G : Type x} [Group G]
  [DecidableEq G] [Finite G] (γ : Grading G D)

/-- The part of degree `1` of a connected algebra with a central copairing whose product is the
unit, in a category graded by a finite group, is separable. -/
theorem isSeparableAlgebra_of_proj_one {B : Mon D} (hconn : finrank k (𝟙_ D ⟶ B.X) = 1)
    {b : 𝟙_ D ⟶ B.X ⊗ B.X}
    (hb : (λ_ B.X).inv ≫ b ▷ B.X ≫ (α_ B.X B.X B.X).hom ≫ B.X ◁ μ[B.X] =
      (ρ_ B.X).inv ≫ B.X ◁ b ≫ (α_ B.X B.X B.X).inv ≫ μ[B.X] ▷ B.X)
    (hμ : b ≫ μ[B.X] = η[B.X]) {B₀ : Mon D} (ι : B₀ ⟶ B) (π : B.X ⟶ B₀.X)
    (hιπ : ι.hom ≫ π = 𝟙 B₀.X) (hπι : π ≫ ι.hom = γ.proj 1 B.X) : IsSeparableAlgebra B₀.X := by
  obtain ⟨H, -, hH, h1⟩ := exists_subgroup_copairing γ hconn hb hμ
  have hB₀ : γ.component 1 B₀.X := γ.of_splitting_proj ι.hom π hιπ hπι
  have hl : ι.hom ▷ B.X ≫ μ[B.X] ≫ π = B₀.X ◁ π ≫ μ[B₀.X] := by
    rw [← Category.assoc, γ.retraction_mul_left ι π hB₀ hιπ hπι]
  have hr : B.X ◁ ι.hom ≫ μ[B.X] ≫ π = π ▷ B₀.X ≫ μ[B₀.X] := by
    rw [← Category.assoc, γ.retraction_mul_right ι π hB₀ hιπ hπι]
  have hη₀ : η[B.X] ≫ π = η[B₀.X] := by
    rw [← IsMonHom.one_hom ι.hom, Category.assoc, hιπ, Category.comp_id]
  have hkey : b ≫ γ.proj 1 B.X ▷ B.X ≫ μ[B.X] ≫ π = (Nat.card H : k)⁻¹ • η[B₀.X] := by
    rw [← hη₀, ← Linear.smul_comp, ← h1 1 H.one_mem]
    simp only [Category.assoc]
  refine isSeparableAlgebra_of_central_copairing ((Nat.card H : k) • (b ≫ (π ⊗ₘ π))) ?_ ?_
  · have h := copairing_of_retract_central ι.hom π hl hr b hb
    simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, Linear.comp_smul]
    rw [h]
  · rw [Linear.smul_comp, copairing_of_retract_mul ι.hom π hl b, hπι, hkey, smul_smul,
      mul_inv_cancel₀ hH, one_smul]

/-- The part of degree `1` of a connected special Frobenius algebra of a fusion category graded by a
finite group is a connected special Frobenius algebra. -/
theorem isSpecialFrobenius_of_proj_one [IsFusion k D] {B : Mon D} (hB : IsSpecialFrobenius B.X)
    (hconn : finrank k (𝟙_ D ⟶ B.X) = 1) {B₀ : Mon D} (ι : B₀ ⟶ B) (π : B.X ⟶ B₀.X)
    (hιπ : ι.hom ≫ π = 𝟙 B₀.X) (hπι : π ≫ ι.hom = γ.proj 1 B.X) :
    IsSpecialFrobenius B₀.X ∧ finrank k (𝟙_ D ⟶ B₀.X) = 1 := by
  obtain ⟨ε, b, -, -, hb, hμ⟩ := hB
  have hconn' : finrank k (𝟙_ D ⟶ B₀.X) = 1 := by
    rw [Grading.finrank_unit_retract γ ι.hom π hιπ hπι, hconn]
  exact ⟨isSpecialFrobenius_of_isSeparableAlgebra k B₀
    (isSeparableAlgebra_of_proj_one k γ hconn hb hμ ι π hιπ hπι) hconn', hconn'⟩

end FurtherProofs.StrongFrobenius
