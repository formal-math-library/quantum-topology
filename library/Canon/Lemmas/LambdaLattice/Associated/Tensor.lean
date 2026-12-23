import Canon.Lemmas.LambdaLattice.Associated.OfSelf
import Canon.Lemmas.LambdaLattice.Tensor
import Canon.Lemmas.TensorCat.SelfSolution
import Canon.Lemmas.TensorCat.VecG.MatrixConjugateLaws
import Canon.Lemmas.TensorTower.MatHilbInterval
import Canon.Lemmas.TensorTower.MatHilbTower

/-!
# The λ-lattice of `ℂⁿ`

In the matrix model of the unitary fusion category of finite-dimensional Hilbert spaces, acting
on itself, the object `ℂⁿ` is its own dual, with the solution `R̄ = R : 1 ↦ ∑ eₐ ⊗ eₐ` of the
conjugate equations, of dimension `n`. The λ-lattice associated with it is the tensor
λ-lattice of modulus `n`: the algebras of intervals of sites in the infinite tensor power of
`M_n(ℂ)`.

* `TensorCat.isStandardSolution_self`: in a unitary fusion category acting on itself, a
  solution of the conjugate equations with equal left and right traces is a standard solution
  in the sense of `TensorCat.IsStandardSolution`.
* `LambdaLattice.isAssociated_tensorLattice`: the λ-lattice associated with `ℂⁿ`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

/-- In a unitary fusion category acting on itself, morphisms `R̄ : 𝟙 ⟶ X ⊗ Y` and
`R : 𝟙 ⟶ Y ⊗ X` that satisfy the two conjugate equations, with `R̄† ∘ R̄ = d` and with equal
left and right traces on the endomorphisms of `X`, give a standard solution for the functor
`c ↦ c ⊗ Y`. -/
theorem isStandardSolution_self {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] {X Y : C}
    (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X) (d : ℝ)
    (h₁ : (ρ_ X).inv ≫ X ◁ R ≫ (α_ X Y X).inv ≫ dagger Rbar ▷ X ≫ (λ_ X).hom = 𝟙 X)
    (h₂ : (ρ_ Y).inv ≫ Y ◁ Rbar ≫ (α_ Y X Y).inv ≫ dagger R ▷ Y ≫ (λ_ Y).hom = 𝟙 Y)
    (hd : Rbar ≫ dagger Rbar = (d : ℂ) • 𝟙 (𝟙_ C))
    (hbal : ∀ f : X ⟶ X, ∃ t : ℂ, Rbar ≫ f ▷ Y ≫ dagger Rbar = t • 𝟙 (𝟙_ C) ∧
      R ≫ Y ◁ f ≫ dagger R = t • 𝟙 (𝟙_ C)) :
    IsStandardSolution C X (selfConj C Y) (selfCup Rbar) (selfCap R) d := by
  refine ⟨fun _ _ f => selfConj_map_dagger Y f, dagger_μₗ_selfConj Y, selfCup_app_tensor Rbar,
    selfCap_app_action R, selfCap_comp_dagger_selfCup Rbar R h₁,
    selfCup_comp_dagger_selfCap Rbar R h₂, selfCup_comp_dagger Rbar d hd, fun f => ?_⟩
  obtain ⟨t, ht, ht'⟩ := hbal f
  exact ⟨t, selfCup_comp_map_comp_dagger Rbar f t ht, selfCap_comp_action_comp_dagger R f t ht'⟩

end TensorCat

namespace LambdaLattice

open TensorCat TensorCat.MatHilb

/-- The λ-lattice associated with the object `ℂⁿ` of the matrix model of Hilbert spaces, which
acts on itself, is the tensor λ-lattice of modulus `n`. -/
theorem isAssociated_tensorLattice (n : ℕ) [NeZero n] :
    (tensorLattice n).IsAssociated (std n) (selfConj MatHilb (std n)) (selfCup (coev n))
      (selfCap (coev n)) :=
  IsAssociated.of_self (tensorLattice n) (coev n) (coev n)
    (isStandardSolution_self (coev n) (coev n) n (coev_zigzag n) (coev_zigzag n)
      (coev_comp_dagger n)
      fun f => ⟨_, coev_whiskerRight_dagger n f, coev_whiskerLeft_dagger n f⟩)
    (towerHom n) (towerHom_injective n) (towerHom_dagger n) (towerHom_whiskerRight n)
    (interval_eq_image_towerHom n) (selfTrace_eq n) (jones_succ_eq n)

end LambdaLattice
