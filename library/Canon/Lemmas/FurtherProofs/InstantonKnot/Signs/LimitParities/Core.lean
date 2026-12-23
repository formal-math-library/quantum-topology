/-
Parities of the linearised equations with given limits at the ends.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineMoved
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.UnionSigns

/-!
# Parities of operators which are glued

* `FurtherProofs.InstantonKnot.IsGlueingAlong.eventually_hasParity`: the parities of operators
  which are glued add up.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The parities** of operators which are glued add up. -/
theorem IsGlueingAlong.eventually_hasParity {ι : Type*} {l : Filter ι} {E F : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)]
    [∀ i, NormedSpace ℝ (F i)] {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
    [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂]
    {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {𝒟 : ∀ i, Set (E i →L[ℝ] F i)}
    {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} (h : IsGlueingAlong l P 𝒟 𝒟₁ 𝒟₂)
    {e₁ e₂ : ZMod 2} (h₁ : HasParity 𝒟₁ e₁) (h₂ : HasParity 𝒟₂ e₂) :
    ∀ᶠ i in l, HasParity (𝒟 i) (e₁ + e₂) := by
  obtain ⟨p₁, q₁, S₁, hS₁, i₁⟩ := h.first.exists_isInvertible
  obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := h.second.exists_isInvertible
  obtain ⟨ε, hε, h3⟩ := h.isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
  rw [corner_together] at h3
  filter_upwards [h3, h.exists_isSplit hS₁ hS₂ hε] with i h3 ⟨T, hT, hs⟩
  obtain ⟨e, he⟩ := (h.whole i).exists_hasParity
  have h4 := he (S := (P i).glued T (together S₁ S₂)) (by rwa [Pieces.corner_glued]) (h3 T hs)
  rw [← h₁ hS₁ i₁, ← h₂ hS₂ i₂]
  convert he using 1
  rw [← h4]
  push_cast
  exact add_add_add_comm _ _ _ _

end FurtherProofs.InstantonKnot
