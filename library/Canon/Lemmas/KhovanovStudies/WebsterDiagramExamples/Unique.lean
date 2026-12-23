import Canon.FoamCategories.Webster.Functors
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The functor of a diagram is unique

The functor of each kind of slice is a derived functor, or a right adjoint of one, so any two
functors of one diagram are isomorphic, and the choice of the functors of the slices is harmless.

## Main results

* `KhovanovStudies.WebsterDiagram.nonempty_iso_of_isDiagramFunctor`: two functors of one diagram
  are isomorphic.
-/

universe u v

open CategoryTheory Limits

namespace KhovanovStudies.WebsterDiagram

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {D : ℕ} [NeZero D]
  {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {w : List I}

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Two functors into a product of blocks with isomorphic components are isomorphic. -/
theorem nonempty_iso_of_eval {X : Type*} [Category X] {l : ℕ} {ls : Fin l → I → ℕ}
    {Φ Φ' : X ⥤ Cat C Q D ls}
    (e : ∀ ν, Nonempty (Φ ⋙ Pi.eval _ ν ≅ Φ' ⋙ Pi.eval _ ν)) : Nonempty (Φ ≅ Φ') :=
  ⟨NatIso.ofComponents (fun A => Pi.isoMk fun ν => (e ν).some.app A) fun f =>
    funext fun ν => (e ν).some.hom.naturality f⟩

omit [Fintype I] [DecidableEq I] [NeZero D] in
/-- Two derived tensor products with one bimodule are isomorphic. -/
theorem nonempty_iso_of_isDerivedTensor {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}
    {ν ν' : Multiset I}
    {P : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    {K K' : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (h : IsDerivedTensor P K) (h' : IsDerivedTensor P K') : Nonempty (K ≅ K') := by
  obtain ⟨_, α, hα⟩ := h
  obtain ⟨_, α', hα'⟩ := h'
  exact ⟨Functor.leftDerivedUnique (LF := K) (LF' := K') (α := α) (α'₂ := α')
    (W := scaledQuasiIso C Q D ls ν)⟩

/-- Two functors of a positive crossing are isomorphic. -/
theorem nonempty_iso_of_positive {n : ℕ} {ls : Fin n → I → ℕ} {i : Fin (n - 1)}
    {Φ Φ' : Cat C Q D ls ⥤ Cat C Q D (ls ∘ ⇑(crossingPerm i)⁻¹)}
    (h : IsPositiveCrossing C D Q ls i Φ) (h' : IsPositiveCrossing C D Q ls i Φ') :
    Nonempty (Φ ≅ Φ') := by
  refine nonempty_iso_of_eval fun ν => ?_
  obtain ⟨K, hK, ⟨e⟩⟩ := h ν
  obtain ⟨K', hK', ⟨e'⟩⟩ := h' ν
  obtain ⟨f⟩ := nonempty_iso_of_isDerivedTensor hK hK'
  exact ⟨e ≪≫ Functor.isoWhiskerLeft _ f ≪≫ e'.symm⟩

/-- Two functors of a negative crossing are isomorphic. -/
theorem nonempty_iso_of_negative {n : ℕ} {ls : Fin n → I → ℕ} {i : Fin (n - 1)}
    {Ψ Ψ' : Cat C Q D (ls ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D ls}
    (h : IsNegativeCrossing C D Q ls i Ψ) (h' : IsNegativeCrossing C D Q ls i Ψ') :
    Nonempty (Ψ ≅ Ψ') := by
  obtain ⟨Φ, hΦ, ⟨a⟩⟩ := h
  obtain ⟨Φ', hΦ', ⟨a'⟩⟩ := h'
  obtain ⟨e⟩ := nonempty_iso_of_positive hΦ hΦ'
  exact ⟨a.rightAdjointUniq (a'.ofNatIsoLeft e.symm)⟩

omit [Fintype I] [NeZero D] in
/-- Two functors of a cup are isomorphic. -/
theorem nonempty_iso_of_cup {n : ℕ} {ls : Fin (n + 2) → I → ℕ} {j : Fin (n + 1)}
    {Φ Φ' : Cat C Q D (ls ∘ gapSkip j) ⥤ Cat C Q D ls}
    (h : IsCup C D Q w ls j Φ) (h' : IsCup C D Q w ls j Φ') : Nonempty (Φ ≅ Φ') := by
  refine nonempty_iso_of_eval fun μ => ?_
  by_cases hμ : capContent C w ls j ≤ μ
  · obtain ⟨K, hK, ⟨e⟩⟩ := h.1 (μ - capContent C w ls j)
    obtain ⟨K', hK', ⟨e'⟩⟩ := h'.1 (μ - capContent C w ls j)
    obtain ⟨f⟩ := nonempty_iso_of_isDerivedTensor hK hK'
    rw [← tsub_add_cancel_of_le hμ]
    exact ⟨e ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight f _) ≪≫ e'.symm⟩
  · exact ⟨NatIso.ofComponents (fun X => (h.2 μ hμ X).iso (h'.2 μ hμ X))
      fun {X Y} f => (h.2 μ hμ X).eq_of_src _ _⟩

omit [Fintype I] [NeZero D] in
/-- Two functors of a cap are isomorphic. -/
theorem nonempty_iso_of_cap {n : ℕ} {ls : Fin (n + 2) → I → ℕ} {j : Fin (n + 1)}
    {Φ Φ' : Cat C Q D ls ⥤ Cat C Q D (ls ∘ gapSkip j)}
    (h : IsCap C D Q w ls j Φ) (h' : IsCap C D Q w ls j Φ') : Nonempty (Φ ≅ Φ') := by
  refine nonempty_iso_of_eval fun ν => ?_
  obtain ⟨K, hK, ⟨e⟩⟩ := h ν
  obtain ⟨K', hK', ⟨e'⟩⟩ := h' ν
  obtain ⟨f⟩ := nonempty_iso_of_isDerivedTensor hK hK'
  exact ⟨e ≪≫ Functor.isoWhiskerLeft _ f ≪≫ e'.symm⟩

variable (C D Q w) in
/-- The functor factors as a functor of the first slice and one of the rest of the diagram. -/
def Factors : {n m : ℕ} → {r : Fin n → (I → ℕ) × Bool} → {s : Fin m → (I → ℕ) × Bool} →
    Diagram r s → (Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)) → Prop
  | _, _, _, _, .nil _, Φ => Nonempty (Φ ≅ 𝟭 _)
  | _, _, _, _, .positive r i T, Φ => ∃ Φ₁ Φ₂, IsPositiveCrossing C D Q (labels C w r) i Φ₁ ∧
      IsDiagramFunctor C D Q w T Φ₂ ∧ Nonempty (Φ ≅ Φ₁ ⋙ Φ₂)
  | _, _, _, _, .negative r i T, Φ => ∃ Φ₁ Φ₂, IsNegativeCrossing C D Q (labels C w r) i Φ₁ ∧
      IsDiagramFunctor C D Q w T Φ₂ ∧ Nonempty (Φ ≅ Φ₁ ⋙ Φ₂)
  | _, _, _, _, .cup r j _ T, Φ => ∃ Φ₁ Φ₂, IsCup C D Q w (labels C w r) j Φ₁ ∧
      IsDiagramFunctor C D Q w T Φ₂ ∧ Nonempty (Φ ≅ Φ₁ ⋙ Φ₂)
  | _, _, _, _, .cap r j _ T, Φ => ∃ Φ₁ Φ₂, IsCap C D Q w (labels C w r) j Φ₁ ∧
      IsDiagramFunctor C D Q w T Φ₂ ∧ Nonempty (Φ ≅ Φ₁ ⋙ Φ₂)

/-- The functor of a diagram factors along its first slice. -/
theorem factors_of_isDiagramFunctor {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {T : Diagram r s}
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (h : IsDiagramFunctor C D Q w T Φ) : Factors C D Q w T Φ := by
  cases h with
  | nil _ _ e => exact ⟨e⟩
  | positive i T Φ₁ Φ₂ _ h₁ h₂ e => exact ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩
  | negative i T Φ₁ Φ₂ _ h₁ h₂ e => exact ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩
  | cup j hj T Φ₁ Φ₂ _ h₁ h₂ e => exact ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩
  | cap j hj T Φ₁ Φ₂ _ h₁ h₂ e => exact ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩

/-- **The functor of a diagram is unique up to isomorphism.** -/
theorem nonempty_iso_of_isDiagramFunctor {n m : ℕ} {r : Fin n → (I → ℕ) × Bool}
    {s : Fin m → (I → ℕ) × Bool} {T : Diagram r s}
    {Φ Φ' : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (h : IsDiagramFunctor C D Q w T Φ) (h' : IsDiagramFunctor C D Q w T Φ') :
    Nonempty (Φ ≅ Φ') := by
  induction h with
  | nil r _ e =>
    obtain ⟨e'⟩ := factors_of_isDiagramFunctor h'
    exact ⟨e ≪≫ e'.symm⟩
  | positive i T Φ₁ Φ₂ _ h₁ _ e ih =>
    obtain ⟨Ψ₁, Ψ₂, g₁, g₂, ⟨e'⟩⟩ := factors_of_isDiagramFunctor h'
    obtain ⟨f₁⟩ := nonempty_iso_of_positive h₁ g₁
    obtain ⟨f₂⟩ := ih g₂
    exact ⟨e ≪≫ (Functor.isoWhiskerRight f₁ Φ₂ ≪≫ Functor.isoWhiskerLeft Ψ₁ f₂) ≪≫ e'.symm⟩
  | negative i T Φ₁ Φ₂ _ h₁ _ e ih =>
    obtain ⟨Ψ₁, Ψ₂, g₁, g₂, ⟨e'⟩⟩ := factors_of_isDiagramFunctor h'
    obtain ⟨f₁⟩ := nonempty_iso_of_negative h₁ g₁
    obtain ⟨f₂⟩ := ih g₂
    exact ⟨e ≪≫ (Functor.isoWhiskerRight f₁ Φ₂ ≪≫ Functor.isoWhiskerLeft Ψ₁ f₂) ≪≫ e'.symm⟩
  | cup j hj T Φ₁ Φ₂ _ h₁ _ e ih =>
    obtain ⟨Ψ₁, Ψ₂, g₁, g₂, ⟨e'⟩⟩ := factors_of_isDiagramFunctor h'
    obtain ⟨f₁⟩ := nonempty_iso_of_cup h₁ g₁
    obtain ⟨f₂⟩ := ih g₂
    exact ⟨e ≪≫ (Functor.isoWhiskerRight f₁ Φ₂ ≪≫ Functor.isoWhiskerLeft Ψ₁ f₂) ≪≫ e'.symm⟩
  | cap j hj T Φ₁ Φ₂ _ h₁ _ e ih =>
    obtain ⟨Ψ₁, Ψ₂, g₁, g₂, ⟨e'⟩⟩ := factors_of_isDiagramFunctor h'
    obtain ⟨f₁⟩ := nonempty_iso_of_cap h₁ g₁
    obtain ⟨f₂⟩ := ih g₂
    exact ⟨e ≪≫ (Functor.isoWhiskerRight f₁ Φ₂ ≪≫ Functor.isoWhiskerLeft Ψ₁ f₂) ≪≫ e'.symm⟩

end KhovanovStudies.WebsterDiagram
