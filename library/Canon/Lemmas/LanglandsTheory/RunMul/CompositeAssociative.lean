import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint

/-!
# Composites of runs associate where roots exist

Where composing the relative determinants of runs is given by maps and the chain carries roots,
composites of three runs do not depend on the bracketing, as the isomorphisms `γ₁₂₃` of relative
determinants of lattices.

## Main results

* `LanglandsTheory.RunMul.compositeMap_assoc`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement TensorProduct

namespace LanglandsTheory.RunMul

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (A : RootedChainPoint.{u, w} k H X)

/-- Composing the relative determinants of three runs is associative, for any group. -/
theorem compositeMap_assoc {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet A.chain.operation}
    (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂) (h : RootSet.IsSplit D₁₂ D₃ D)
    (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃) (h' : RootSet.IsSplit D₁ D₂₃ D)
    {c₁₂ : A.chain.RunDet D₁ ⊗[A.chain.algebra] A.chain.RunDet D₂ →ₗ[A.chain.algebra]
      A.chain.RunDet D₁₂}
    {c : A.chain.RunDet D₁₂ ⊗[A.chain.algebra] A.chain.RunDet D₃ →ₗ[A.chain.algebra]
      A.chain.RunDet D}
    {c₂₃ : A.chain.RunDet D₂ ⊗[A.chain.algebra] A.chain.RunDet D₃ →ₗ[A.chain.algebra]
      A.chain.RunDet D₂₃}
    {c' : A.chain.RunDet D₁ ⊗[A.chain.algebra] A.chain.RunDet D₂₃ →ₗ[A.chain.algebra]
      A.chain.RunDet D}
    (hc₁₂ : ∀ ω₁ ω₂ ω₃, A.chain.IsRunComposite h₁₂ ω₁ ω₂ ω₃ → ω₃ = c₁₂ (ω₁ ⊗ₜ ω₂))
    (hc : ∀ ω₁ ω₂ ω₃, A.chain.IsRunComposite h ω₁ ω₂ ω₃ → ω₃ = c (ω₁ ⊗ₜ ω₂))
    (hc₂₃ : ∀ ω₁ ω₂ ω₃, A.chain.IsRunComposite h₂₃ ω₁ ω₂ ω₃ → ω₃ = c₂₃ (ω₁ ⊗ₜ ω₂))
    (hc' : ∀ ω₁ ω₂ ω₃, A.chain.IsRunComposite h' ω₁ ω₂ ω₃ → ω₃ = c' (ω₁ ⊗ₜ ω₂))
    (ω₁ : A.chain.RunDet D₁) (ω₂ : A.chain.RunDet D₂) (ω₃ : A.chain.RunDet D₃) :
    c (c₁₂ (ω₁ ⊗ₜ ω₂) ⊗ₜ ω₃) = c' (ω₁ ⊗ₜ c₂₃ (ω₂ ⊗ₜ ω₃)) := by
  obtain ⟨t₁, rfl⟩ := (A.square_bijective D₁).2 ω₁
  obtain ⟨t₂, rfl⟩ := (A.square_bijective D₂).2 ω₂
  obtain ⟨t₃, rfl⟩ := (A.square_bijective D₃).2 ω₃
  induction t₁ using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
  | tmul x₁ y₁ =>
    induction t₂ using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, tmul_add, add_tmul, ha, hb]
    | tmul x₂ y₂ =>
      induction t₃ using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, tmul_add, ha, hb]
      | tmul x₃ y₃ =>
        rw [← hc₁₂ _ _ _ (A.square_mul h₁₂ x₁ y₁ x₂ y₂), ← hc _ _ _ (A.square_mul h _ _ x₃ y₃),
          ← hc₂₃ _ _ _ (A.square_mul h₂₃ x₂ y₂ x₃ y₃), ← hc' _ _ _ (A.square_mul h' x₁ y₁ _ _),
          A.mul_mul h₁₂ h h₂₃ h' x₁ x₂ x₃, A.mul_mul h₁₂ h h₂₃ h' y₁ y₂ y₃]

end LanglandsTheory.RunMul
