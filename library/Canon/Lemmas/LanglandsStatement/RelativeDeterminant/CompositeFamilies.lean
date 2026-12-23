import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Composable

/-!
# Composites of relative determinants of parts at the stages of one rank

Three lattices on a disc, of which the first two differ on one smaller disc and the last two on
another one: the canonical isomorphisms extend elements of the relative determinants on the smaller
discs and compose them.  An element is the composite exactly when its maps at the stages of one rank
are.

## Main results

* `LanglandsStatement.RelativeDet.isComposite_iff_ranked`
-/

noncomputable section

universe u

open scoped TensorProduct

open LanglandsTheory.RunMul

namespace LanglandsStatement.RelativeDet

open RankedDet (Stage)

variable {R B A₁ A₂ : Type u} [CommRing R] [CommRing B] [Algebra R B] [CommRing A₁] [Algebra R A₁]
  [CommRing A₂] [Algebra R A₂] {P₀ P₁ P₂ N₀ N₁ M₁ M₂ : Type u} [AddCommGroup P₀] [Module B P₀]
  [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂] [IsScalarTower R B P₂]
  [AddCommGroup N₀] [Module A₁ N₀] [Module R N₀] [IsScalarTower R A₁ N₀] [AddCommGroup N₁]
  [Module A₁ N₁] [Module R N₁] [IsScalarTower R A₁ N₁] [AddCommGroup M₁]
    [Module A₂ M₁] [Module R M₁]
  [IsScalarTower R A₂ M₁] [AddCommGroup M₂] [Module A₂ M₂] [Module R M₂] [IsScalarTower R A₂ M₂]
  {J J' : Ideal B} {Γ₀₁ : Submodule B (P₀ × P₁)} {Γ₁₂ : Submodule B (P₁ × P₂)}
  {Γ₀₂ : Submodule B (P₀ × P₂)} {J₁ J₁' : Ideal A₁} {Γ₁ : Submodule A₁ (N₀ × N₁)}
    {J₂ J₂' : Ideal A₂}
  {Γ₂ : Submodule A₂ (M₁ × M₂)} {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁} {ρ₁ : P₁ →ₗ[R] M₁}
  {ρ₂ : P₂ →ₗ[R] M₂} (H : IsComposable R J' Γ₀₁ Γ₁₂ Γ₀₂)
    (H₁ : IsStageRestriction π₀ π₁ J₁' Γ₁ J' Γ₀₁)
  (H₂ : IsStageRestriction ρ₁ ρ₂ J₂' Γ₂ J' Γ₁₂) (hJ : ∃ a, J ^ a ≤ J') (hJ₁ : ∃ a, J₁ ^ a ≤ J₁')
  (hJ₂ : ∃ a, J₂ ^ a ≤ J₂')
  (hcof₀₁ : ∀ L : CommonLattice R J Γ₀₁, ∃ s : Stage R J' Γ₀₁, s.1.1 ≤ L.pairs)
  (hcof₁₂ : ∀ L : CommonLattice R J Γ₁₂, ∃ s : Stage R J' Γ₁₂, s.1.1 ≤ L.pairs)
  (hcof₀₂ : ∀ L : CommonLattice R J Γ₀₂, ∃ s : Stage R J' Γ₀₂, s.1.1 ≤ L.pairs)
  {a₁ : relativeDetLine R J₁ Γ₁} {a₂ : relativeDetLine R J₂ Γ₂} {a₃ : relativeDetLine R J Γ₀₂}

include H H₁ H₂ hcof₀₁ hcof₁₂ hcof₀₂ in
/-- The canonical composite is composed at the stages of one rank. -/
theorem exists_composite_ranked {e₁ : relativeDetLine R J₁ Γ₁ ≃ₗ[R] relativeDetLine R J Γ₀₁}
    (h₁ : IsExtensionOf π₀ π₁ e₁) {e₂ : relativeDetLine R J₂ Γ₂ ≃ₗ[R] relativeDetLine R J Γ₁₂}
    (h₂ : IsExtensionOf ρ₁ ρ₂ e₂) {γ : relativeDetLine R J Γ₀₁ ⊗[R] relativeDetLine R J Γ₁₂ ≃ₗ[R]
      relativeDetLine R J Γ₀₂} (hγ : IsComposite γ) (h : a₃ = γ (e₁ a₁ ⊗ₜ e₂ a₂)) :
    ∃ (η₁ : rankedDetLine R J' Γ₀₁) (η₂ : rankedDetLine R J' Γ₁₂),
      RankedDet.IsExtensionOf π₀ π₁ η₁.1 (ranked hJ₁ a₁.1) ∧
        RankedDet.IsExtensionOf ρ₁ ρ₂ η₂.1 (ranked hJ₂ a₂.1) ∧
          RankedDet.IsComposite η₁.1 η₂.1 (ranked hJ a₃.1) := by
  subst h
  exact ⟨⟨_, isCompatible_ranked hJ H₁.eq_zero_fst' H₁.eq_zero_snd' (e₁ a₁).2⟩,
    ⟨_, isCompatible_ranked hJ H₂.eq_zero_fst' H₂.eq_zero_snd' (e₂ a₂).2⟩,
    isExtensionOf_ranked hJ₁ hJ H₁.eq_zero_fst' H₁.eq_zero_snd' h₁ a₁,
    isExtensionOf_ranked hJ₂ hJ H₂.eq_zero_fst' H₂.eq_zero_snd' h₂ a₂,
    hγ.ranked H H₁.eq_zero_snd' H₂.eq_zero_snd' hJ hcof₀₁ hcof₁₂ hcof₀₂ (e₁ a₁) (e₂ a₂)⟩

include H H₁ H₂ hcof₀₁ hcof₁₂ hcof₀₂ in
/-- **The canonical composite is the composite at the stages of one rank.** -/
theorem isComposite_iff_ranked
    (h₁ : ∃ e₁ : relativeDetLine R J₁ Γ₁ ≃ₗ[R] relativeDetLine R J Γ₀₁, IsExtensionOf π₀ π₁ e₁)
    (h₂ : ∃ e₂ : relativeDetLine R J₂ Γ₂ ≃ₗ[R] relativeDetLine R J Γ₁₂, IsExtensionOf ρ₁ ρ₂ e₂) :
    (∃ (e₁ : relativeDetLine R J₁ Γ₁ ≃ₗ[R] relativeDetLine R J Γ₀₁)
      (e₂ : relativeDetLine R J₂ Γ₂ ≃ₗ[R] relativeDetLine R J Γ₁₂)
      (γ : relativeDetLine R J Γ₀₁ ⊗[R] relativeDetLine R J Γ₁₂ ≃ₗ[R] relativeDetLine R J Γ₀₂),
        IsExtensionOf π₀ π₁ e₁ ∧ IsExtensionOf ρ₁ ρ₂ e₂ ∧ IsComposite γ ∧
          a₃ = γ (e₁ a₁ ⊗ₜ e₂ a₂)) ↔
      ∃ (η₁ : rankedDetLine R J' Γ₀₁) (η₂ : rankedDetLine R J' Γ₁₂),
        RankedDet.IsExtensionOf π₀ π₁ η₁.1 (ranked hJ₁ a₁.1) ∧
          RankedDet.IsExtensionOf ρ₁ ρ₂ η₂.1 (ranked hJ₂ a₂.1) ∧
            RankedDet.IsComposite η₁.1 η₂.1 (ranked hJ a₃.1) := by
  refine ⟨fun h => h.elim fun e₁ h => h.elim fun e₂ h => h.elim fun γ h =>
    exists_composite_ranked H H₁
    H₂ hJ hJ₁ hJ₂ hcof₀₁ hcof₁₂ hcof₀₂ h.1 h.2.1 h.2.2.1 h.2.2.2,
    fun H' => H'.elim fun η₁ H' => H'.elim fun η₂ H' => ?_⟩
  refine h₁.elim fun e₁ h₁ => h₂.elim fun e₂ h₂ => (exists_isComposite H H₁.eq_zero_snd'
    H₂.eq_zero_snd' hJ hcof₀₁ hcof₁₂ hcof₀₂).elim fun γ hγ => ⟨e₁, e₂, γ, h₁, h₂, hγ, ?_⟩
  refine (exists_composite_ranked (a₁ := a₁) (a₂ := a₂) H H₁ H₂ hJ hJ₁ hJ₂ hcof₀₁
    hcof₁₂ hcof₀₂ h₁ h₂
    hγ rfl).elim fun ζ₁ h => h.elim fun ζ₂ h => ?_
  have u₁ : η₁ = ζ₁ := (H₁.existsUnique_isExtensionOf
    ⟨_, isCompatible_ranked hJ₁ H₁.eq_zero_fst H₁.eq_zero_snd a₁.2⟩).unique H'.1 h.1
  have u₂ : η₂ = ζ₂ := (H₂.existsUnique_isExtensionOf
    ⟨_, isCompatible_ranked hJ₂ H₂.eq_zero_fst H₂.eq_zero_snd a₂.2⟩).unique H'.2.1 h.2.1
  subst u₁ u₂
  exact H.exists_powerStage.elim fun e₀ he => he.elim fun _ he => H.exists_compositeMap.elim
    fun _ hc => eq_of_ranked_eq hJ H.eq_zero₀₂ H.eq_zero₀₂' H.directed₀₂ hcof₀₂
      ⟨⟨(_, _), (he e₀ le_rfl).2.1⟩⟩ (congrArg Subtype.val
        (((hc η₁ η₂ ⟨_, isCompatible_ranked hJ H.eq_zero₀₂ H.eq_zero₀₂' a₃.2⟩).1 H'.2.2).trans
          ((hc η₁ η₂ ⟨_, isCompatible_ranked hJ H.eq_zero₀₂ H.eq_zero₀₂'
            (γ (e₁ a₁ ⊗ₜ e₂ a₂)).2⟩).1 h.2.2).symm))

end LanglandsStatement.RelativeDet
