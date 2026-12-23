import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Composite
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Ranked

/-!
# Composites at the stages of one rank
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {P₀ P₁ P₂ : Type u}
  [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂] [IsScalarTower R B P₂]
  {J J' : Ideal B} {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)}
  {Γ₀₂ : Submodule B (P₀ × P₂)} (hJ : ∃ a, J ^ a ≤ J')

/-- **Composites at the stages of one rank.** -/
theorem isComposite_ranked (h₀₁ : ∀ p ∈ Γ₀₁, p.1 = 0 → p = 0) (h₀₁' : ∀ p ∈ Γ₀₁, p.2 = 0 → p = 0)
    (h₁₂ : ∀ p ∈ Γ₁₂, p.1 = 0 → p = 0) (h₁₂' : ∀ p ∈ Γ₁₂, p.2 = 0 → p = 0)
    (h₀₂ : ∀ p ∈ Γ₀₂, p.1 = 0 → p = 0) (h₀₂' : ∀ p ∈ Γ₀₂, p.2 = 0 → p = 0)
    (comp : ∀ p ∈ Γ₀₁, ∀ q ∈ Γ₁₂, p.2 = q.1 → (p.1, q.2) ∈ Γ₀₂)
    (hdir₀₁ : ∀ L M : CommonLattice R J Γ₀₁, ∃ K : CommonLattice R J Γ₀₁,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hdir₁₂ : ∀ L M : CommonLattice R J Γ₁₂, ∃ K : CommonLattice R J Γ₁₂,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (hdir₀₂ : ∀ L M : CommonLattice R J Γ₀₂, ∃ K : CommonLattice R J Γ₀₂,
      K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
    (htriple : ∀ L M : CommonLattice R J Γ₀₁, ∃ (T : Submodule B (P₀ × P₁ × P₂))
      (K₀₁ : CommonLattice R J Γ₀₁) (K₁₂ : CommonLattice R J Γ₁₂) (K₀₂ : CommonLattice R J Γ₀₂),
      IsTriple T K₀₁ K₁₂ K₀₂ ∧ K₀₁.pairs ≤ L.pairs ∧ K₀₁.pairs ≤ M.pairs)
    {γ : relativeDetLine R J Γ₀₁ ⊗[R] relativeDetLine R J Γ₁₂ ≃ₗ[R] relativeDetLine R J Γ₀₂}
    (hγ : IsComposite γ) (ω : relativeDetLine R J Γ₀₁) (ω' : relativeDetLine R J Γ₁₂) :
    LanglandsStatement.RankedDet.IsComposite (ranked hJ ω.1) (ranked hJ ω'.1)
      (ranked hJ (γ (ω ⊗ₜ ω')).1) :=
  fun n _ _ _ s₀₁ s₁₂ s₀₂ e₀ e₁ _ x y z hxy hyz =>
  (exists_isTriple (R := R) (L₀₁ := ofStage hJ ⟨(_, n), s₀₁⟩) (L₁₂ := ofStage hJ ⟨(_, n), s₁₂⟩)
    (L₀₂ := ofStage hJ ⟨(_, n), s₀₂⟩) h₀₂ comp e₀ e₁).elim fun _ hT =>
    (relates_ranked_iff hJ).2
      (hγ.composesAt h₀₁ h₀₁' h₁₂ h₁₂' h₀₂ h₀₂' hdir₀₁ hdir₁₂ hdir₀₂ htriple hT
      ω ω' x y z ((relates_ranked_iff hJ).1 hxy) ((relates_ranked_iff hJ).1 hyz))

end LanglandsStatement.RelativeDet
