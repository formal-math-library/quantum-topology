/-
Perturbations which are terms of the slices of two ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.UnionEnd
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Support
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Operators

/-!
# Terms of the slices of two ends

A perturbation which is a slice term on two product ends, and vanishes elsewhere, is a term of the
slices of the time on both.

## Main results

* `FurtherProofs.PropertyP.IsTimeUnion.isTermOver_of_isLocalOver`: local perturbations.
* `FurtherProofs.PropertyP.IsTimeUnion.isTermOver`: slice terms on product ends.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {τ₁ τ₂ τ : M → ℝ}
  {P : Perturbation (I := I) e q}

private theorem eq_of_max_eq {a b : ℝ} (h : max 0 a = max 0 b) (hb : 0 < b) : a = b := by
  rw [max_eq_right hb.le] at h
  exact (max_eq_iff.1 h).elim (fun h => absurd h.1 hb.ne) And.left

/-- Perturbations which only depend on the slices of each of two ends. -/
theorem IsTimeUnion.isTermOver_of_isLocalOver (h : IsTimeUnion τ₁ τ₂ τ)
    (h₁ : P.IsLocalOver fun x => max 0 (τ₁ x)) (h₂ : P.IsLocalOver fun x => max 0 (τ₂ x))
    (h0 : ∀ {A a : Fin 4 → M → ℍ[ℝ]} {x : M} (i : Fin 3), IsConnection I q A →
      IsConnection I q a → τ₁ x ≤ 0 → τ₂ x ≤ 0 → P.deriv A a i x = 0) : P.IsTermOver τ := by
  have hl : ∀ x, 0 < τ₁ x → ∀ y, max 0 (τ₁ y) = max 0 (τ₁ x) → τ y = τ x := fun x hx y hy => by
    have h3 := eq_of_max_eq hy hx
    rw [h.left x hx, h.left y (h3 ▸ hx), h3]
  have hr : ∀ x, 0 < τ₂ x → ∀ y, max 0 (τ₂ y) = max 0 (τ₂ x) → τ y = τ x := fun x hx y hy => by
    have h3 := eq_of_max_eq hy hx
    rw [h.right x hx, h.right y (h3 ▸ hx), h3]
  refine ⟨⟨1, fun f k x hfk => ?_⟩, fun x => ?_⟩
  · rcases lt_or_ge 0 (τ₁ x) with hx | hx
    · exact h₁ f k x fun y hy => hfk y (congrArg (max 1) (hl x hx y hy))
    rcases lt_or_ge 0 (τ₂ x) with hx' | hx'
    · exact h₂ f k x fun y hy => hfk y (congrArg (max 1) (hr x hx' y hy))
    have hle : ∀ y, τ₁ y ≤ 0 → τ₂ y ≤ 0 → max 1 (τ y) = 1 := fun y hy hy' =>
      max_eq_left (not_lt.1 fun h3 => (h.pos_or_pos y h3).elim hy.not_gt hy'.not_gt)
    classical
    refine (h₁ f (fun y => if τ₁ y ≤ 0 then f y else k y) x fun y hy => ?_).trans
      (h₂ _ k x fun y hy => ?_)
    · exact (if_pos (max_eq_left_iff.1 (hy.trans (max_eq_left hx)))).symm
    · split_ifs with h3
      · exact hfk y ((hle y h3 (max_eq_left_iff.1 (hy.trans (max_eq_left hx')))).trans
          (hle x hx hx').symm)
      · rfl
  · rcases lt_or_ge 0 (τ₁ x) with hx | hx
    · exact .inl ⟨_, h₁, hl x hx⟩
    rcases lt_or_ge 0 (τ₂ x) with hx' | hx'
    · exact .inl ⟨_, h₂, hr x hx'⟩
    · exact .inr fun i hA ha => h0 i hA ha hx hx'

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {J₁ : ModelWithCorners ℝ E₁ H₁}
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold J₁ ∞ N₁]
  [MeasurableSpace N₁] [BorelSpace N₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {J₂ : ModelWithCorners ℝ E₂ H₂}
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold J₂ ∞ N₂]
  [MeasurableSpace N₂] [BorelSpace N₂] [MulAction G N₁] [MulAction G N₂]
  {f₁ : Fin 3 → (y : N₁) → TangentSpace J₁ y} {f₂ : Fin 3 → (y : N₂) → TangentSpace J₂ y}
  {R₁ : N₁ → Matrix (Fin 4) (Fin 4) ℝ} {R₂ : N₂ → Matrix (Fin 4) (Fin 4) ℝ}
  {j₁ : OpenPartialHomeomorph (ℝ × N₁) M} {j₂ : OpenPartialHomeomorph (ℝ × N₂) M}
  {hf₁ : IsLocalFrameOn J₁ E₁ ∞ f₁ univ} {hf₂ : IsLocalFrameOn J₂ E₂ ∞ f₂ univ}
  {S₁ : SliceTerm hf₁ q} {S₂ : SliceTerm hf₂ q} {ρ₁ ρ₂ : ℝ → ℝ}

/-- **Slice terms on two product ends** which vanish at the beginning of both. -/
theorem IsTimeUnion.isTermOver [BoundarylessManifold I M] [T2Space M] (h : IsTimeUnion τ₁ τ₂ τ)
    (h₁ : IsProductEnd G f₁ e τ₁ R₁ j₁) (h₂ : IsProductEnd G f₂ e τ₂ R₂ j₂)
    (he : IsLocalFrameOn I E ∞ e univ) (hc₁ : Continuous τ₁) (hc₂ : Continuous τ₂)
    (hP₁ : P.IsEndTerm S₁ τ₁ R₁ j₁ ρ₁) (hP₂ : P.IsEndTerm S₂ τ₂ R₂ j₂ ρ₂)
    (hP0 : P.support ⊆ {x | 0 < τ₁ x} ∪ {x | 0 < τ₂ x}) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hρ₁ : ∀ t < t₀, ρ₁ t = 0) (hρ₂ : ∀ t < t₀, ρ₂ t = 0) : P.IsTermOver τ := by
  refine h.isTermOver_of_isLocalOver hP₁.isLocalOver hP₂.isLocalOver fun i hA ha hx hx' => ?_
  exact Perturbation.deriv_eq_zero_of_forall_mem_support he hA ha
    (O := {x | τ₁ x < t₀} ∩ {x | τ₂ x < t₀})
    ((isOpen_lt hc₁ continuous_const).inter (isOpen_lt hc₂ continuous_const))
    (fun x hx hxP => (hP0 hxP).elim
      (fun h3 => hP₁.deriv_eq_zero_of_eq_zero h₁ hA ha h3 (hρ₁ _ hx.1) i)
      fun h3 => hP₂.deriv_eq_zero_of_eq_zero h₂ hA ha h3 (hρ₂ _ hx.2) i)
    ⟨hx.trans_lt ht₀, hx'.trans_lt ht₀⟩

end FurtherProofs.PropertyP
