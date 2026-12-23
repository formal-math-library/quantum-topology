import Canon.Lemmas.LanglandsTheory.RunMul.CompositeStages
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.RankedComposite
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.RankedExtension
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.RestrictedLattices

/-!
# Composites of relative determinants whose lattices hold stages

When the agreeing pairs of three lattices compose and every common lattice holds one whose quotients
have one rank, the relative determinants compose canonically, and the canonical isomorphisms for a
larger disc and for three lattices are the only ones.

## Main results

* `LanglandsStatement.RelativeDet.exists_isComposite`
* `LanglandsStatement.RelativeDet.IsComposite.unique`, `IsExtensionOf.unique`
-/

noncomputable section

universe u

open scoped TensorProduct

open LanglandsTheory.RunMul

namespace LanglandsStatement.RelativeDet

open RankedDet (Stage)

section Extension

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {N₀ N₁ P₀ P₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] {J J' : Ideal A} {Γ : Submodule A (N₀ × N₁)} {JB JB' : Ideal B}
  {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}

/-- **The isomorphism for a larger disc is the only canonical one.** -/
theorem IsExtensionOf.unique (H : IsStageRestriction π₀ π₁ J' Γ JB' ΓB) (hJ : ∃ a, J ^ a ≤ J')
    (hJB : ∃ a, JB ^ a ≤ JB')
    (hcof : ∀ L : CommonLattice R JB ΓB, ∃ s : Stage R JB' ΓB, s.1.1 ≤ L.pairs)
    {e e' : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R JB ΓB} (h : IsExtensionOf π₀ π₁ e)
    (h' : IsExtensionOf π₀ π₁ e') (ω : relativeDetLine R J Γ) : e ω = e' ω :=
  eq_of_ranked_eq hJB H.eq_zero_fst' H.eq_zero_snd' H.directed' hcof H.nonempty'
    (congrArg Subtype.val ((H.existsUnique_isExtensionOf
      ⟨_, isCompatible_ranked hJ H.eq_zero_fst H.eq_zero_snd ω.2⟩).unique
      (y₁ := ⟨_, isCompatible_ranked hJB H.eq_zero_fst' H.eq_zero_snd' (e ω).2⟩)
      (y₂ := ⟨_, isCompatible_ranked hJB H.eq_zero_fst' H.eq_zero_snd' (e' ω).2⟩)
      (isExtensionOf_ranked hJ hJB H.eq_zero_fst' H.eq_zero_snd' h ω)
      (isExtensionOf_ranked hJ hJB H.eq_zero_fst' H.eq_zero_snd' h' ω)))

end Extension

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] {P₀ P₁ P₂ : Type u}
  [AddCommGroup P₀] [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁]
  [Module B P₁] [Module R P₁] [IsScalarTower R B P₁] [AddCommGroup P₂] [Module B P₂] [Module R P₂]
  [IsScalarTower R B P₂] {J J' : Ideal B} {Γ₀₁ : Submodule B (P₀ × P₁)}
    {Γ₁₂ : Submodule B (P₁ × P₂)}
  {Γ₀₂ : Submodule B (P₀ × P₂)} (H : IsComposable R J' Γ₀₁ Γ₁₂ Γ₀₂)
  (h₀₁ : ∀ p ∈ Γ₀₁, p.2 = 0 → p = 0) (h₁₂ : ∀ p ∈ Γ₁₂, p.2 = 0 → p = 0) (hJ : ∃ a, J ^ a ≤ J')
  (hcof₀₁ : ∀ L : CommonLattice R J Γ₀₁, ∃ s : Stage R J' Γ₀₁, s.1.1 ≤ L.pairs)
  (hcof₁₂ : ∀ L : CommonLattice R J Γ₁₂, ∃ s : Stage R J' Γ₁₂, s.1.1 ≤ L.pairs)
  (hcof₀₂ : ∀ L : CommonLattice R J Γ₀₂, ∃ s : Stage R J' Γ₀₂, s.1.1 ≤ L.pairs)

include H hJ in
/-- Every stage of the first two lattices contains one that lies in all three. -/
theorem exists_isTriple_le (s : Stage R J' Γ₀₁) : ∃ (T : Submodule B (P₀ × P₁ × P₂))
    (K₀₁ : CommonLattice R J Γ₀₁) (K₁₂ : CommonLattice R J Γ₁₂) (K₀₂ : CommonLattice R J Γ₀₂),
      IsTriple T K₀₁ K₁₂ K₀₂ ∧ K₀₁.pairs ≤ s.1.1 := by
  obtain ⟨s₁₂⟩ := H.nonempty₁₂
  obtain ⟨e₀, r, he₀⟩ := H.exists_powerStage
  obtain ⟨k, T₀₁, T₁₂, T₀₂, ⟨h₀₁, h₁₂, h₀₂⟩, ⟨hs, -, -⟩, e₀, e₁, -⟩ :=
    H.exists_matched_stages s s₁₂ ⟨(_, _), (he₀ e₀ le_rfl).2.1⟩
  obtain ⟨T, hT⟩ := exists_isTriple (R := R) (L₀₁ := ofStage hJ ⟨(T₀₁, k), h₀₁⟩)
    (L₁₂ := ofStage hJ ⟨(T₁₂, k), h₁₂⟩) (L₀₂ := ofStage hJ ⟨(T₀₂, k), h₀₂⟩) H.eq_zero₀₂ H.comp e₀ e₁
  exact ⟨T, _, _, _, hT, hs⟩

include H h₀₁ h₁₂ hJ hcof₀₁ hcof₁₂ hcof₀₂ in
/-- **Relative determinants compose canonically.** -/
theorem exists_isComposite : ∃ γ : relativeDetLine R J Γ₀₁ ⊗[R] relativeDetLine R J Γ₁₂ ≃ₗ[R]
    relativeDetLine R J Γ₀₂, IsComposite γ := by
  obtain ⟨e₀, r, he₀⟩ := H.exists_powerStage
  obtain ⟨T, K₀₁, K₁₂, K₀₂, hT, -⟩ := exists_isTriple_le H hJ ⟨(_, _), (he₀ e₀ le_rfl).1.1⟩
  exact (exists_composesAt H.eq_zero₀₁ h₀₁ H.eq_zero₁₂ h₁₂ H.eq_zero₀₂ H.eq_zero₀₂'
    (exists_lattice_le hJ H.directed₀₁ hcof₀₁) (exists_lattice_le hJ H.directed₁₂ hcof₁₂)
    (exists_lattice_le hJ H.directed₀₂ hcof₀₂) hT).imp fun _ hγ =>
      ⟨T, K₀₁, K₁₂, K₀₂, hT.left, hT.right, hT.outer, hγ⟩

include H h₀₁ h₁₂ hJ hcof₀₁ hcof₁₂ hcof₀₂ in
/-- Canonical composites are composites at the stages of one rank. -/
theorem IsComposite.ranked {γ : relativeDetLine R J Γ₀₁ ⊗[R] relativeDetLine R J Γ₁₂ ≃ₗ[R]
    relativeDetLine R J Γ₀₂} (hγ : IsComposite γ) (ω : relativeDetLine R J Γ₀₁)
    (ω' : relativeDetLine R J Γ₁₂) : RankedDet.IsComposite (RelativeDet.ranked hJ ω.1)
      (RelativeDet.ranked hJ ω'.1) (RelativeDet.ranked hJ (γ (ω ⊗ₜ ω')).1) :=
  isComposite_ranked hJ H.eq_zero₀₁ h₀₁ H.eq_zero₁₂ h₁₂ H.eq_zero₀₂ H.eq_zero₀₂' H.comp
    (exists_lattice_le hJ H.directed₀₁ hcof₀₁) (exists_lattice_le hJ H.directed₁₂ hcof₁₂)
    (exists_lattice_le hJ H.directed₀₂ hcof₀₂) (fun L M => by
      obtain ⟨K, hKL, hKM⟩ := exists_lattice_le hJ H.directed₀₁ hcof₀₁ L M
      obtain ⟨s, hs⟩ := hcof₀₁ K
      obtain ⟨T, K₀₁, K₁₂, K₀₂, hT, hK⟩ := exists_isTriple_le H hJ s
      exact ⟨T, K₀₁, K₁₂, K₀₂, hT, hK.trans (hs.trans hKL), hK.trans (hs.trans hKM)⟩) hγ ω ω'

include H h₀₁ h₁₂ hJ hcof₀₁ hcof₁₂ hcof₀₂ in
/-- **The isomorphism for three lattices is the only canonical one.** -/
theorem IsComposite.unique {γ γ' : relativeDetLine R J Γ₀₁ ⊗[R] relativeDetLine R J Γ₁₂ ≃ₗ[R]
    relativeDetLine R J Γ₀₂} (hγ : IsComposite γ) (hγ' : IsComposite γ')
    (ω : relativeDetLine R J Γ₀₁) (ω' : relativeDetLine R J Γ₁₂) :
    γ (ω ⊗ₜ ω') = γ' (ω ⊗ₜ ω') :=
  H.exists_powerStage.elim fun e₀ he => he.elim fun _ he => H.exists_compositeMap.elim fun _ hc =>
    eq_of_ranked_eq hJ H.eq_zero₀₂ H.eq_zero₀₂' H.directed₀₂ hcof₀₂ ⟨⟨(_, _), (he e₀ le_rfl).2.1⟩⟩
      (congrArg Subtype.val (((hc ⟨_, isCompatible_ranked hJ H.eq_zero₀₁ h₀₁ ω.2⟩
        ⟨_, isCompatible_ranked hJ H.eq_zero₁₂ h₁₂ ω'.2⟩
        ⟨_, isCompatible_ranked hJ H.eq_zero₀₂ H.eq_zero₀₂' (γ (ω ⊗ₜ ω')).2⟩).1
          (hγ.ranked H h₀₁ h₁₂ hJ hcof₀₁ hcof₁₂ hcof₀₂ ω ω')).trans
        ((hc ⟨_, isCompatible_ranked hJ H.eq_zero₀₁ h₀₁ ω.2⟩
          ⟨_, isCompatible_ranked hJ H.eq_zero₁₂ h₁₂ ω'.2⟩
          ⟨_, isCompatible_ranked hJ H.eq_zero₀₂ H.eq_zero₀₂' (γ' (ω ⊗ₜ ω')).2⟩).1
            (hγ'.ranked H h₀₁ h₁₂ hJ hcof₀₁ hcof₁₂ hcof₀₂ ω ω')).symm))

end LanglandsStatement.RelativeDet
