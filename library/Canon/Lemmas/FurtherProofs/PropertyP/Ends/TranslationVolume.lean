/-
The volume of framed manifolds whose ends have translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Translations
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SlowCutoff

/-!
# Translations and the volume

On a framed manifold whose ends have translations the volume up to a time grows linearly.  So there
are invariant cut-offs with small derivatives.

## Main results

* `FurtherProofs.PropertyP.HasTranslations.exists_frameVolume_le`: linear growth.
* `FurtherProofs.PropertyP.HasTranslations.exists_isSlowCutoff`: the cut-offs.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.HasTranslations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  (h : HasTranslations e τ) (he : IsLocalFrameOn I E ∞ e univ) (hτ : IsExhaustion e τ)
include h he hτ

/-- **Linear growth**: the volume up to a time `r` is at most a multiple of `r`. -/
theorem exists_frameVolume_le :
    ∃ C : ℝ≥0, ∀ r : ℝ≥0, 1 ≤ r → frameVolume e {x | τ x ≤ r} ≤ C * r := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hτc := hτ.contMDiff.continuous
  set V := frameVolume e {x | τ x ≤ 1}
  have hV : V ≠ ⊤ := (hτ.isCompact_le 1).measure_lt_top.ne
  have h1 : ∀ n : ℕ, frameVolume e {x | τ x ≤ n + 1} ≤ (n + 1) * V := fun n => by
    induction n with
    | zero => simp [V]
    | succ n ih =>
      obtain ⟨σ, hσ, hσs, hσt⟩ := h (n + 1) (by positivity)
      set s : Set M := {x | 0 < τ x ∧ τ x ≤ 1}
      have h2 : {x | τ x ≤ (n + 1 : ℕ) + 1} ⊆ {x | τ x ≤ n + 1} ∪ σ '' s := fun x hx => by
        refine (le_or_gt (τ x) (n + 1)).imp id fun hx' => ?_
        obtain ⟨z, hz, hzx⟩ := hσt x hx'
        have h3 := (hσs z hz).2
        rw [hzx] at h3
        have h4 : τ x ≤ (n + 1 : ℕ) + 1 := hx
        push_cast at h4
        exact ⟨z, ⟨hz, by linarith⟩, hzx⟩
      have hs : MeasurableSet s := ((isOpen_lt continuous_const hτc).measurableSet).inter
        (isClosed_le hτc continuous_const).measurableSet
      refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
      rw [hσ.frameVolume_image hs fun x hx => (hσs x hx.1).1, Nat.cast_succ, add_mul _ 1, one_mul]
      exact add_le_add ih (measure_mono fun x hx => hx.2)
  refine ⟨2 * V.toNNReal, fun r hr => (measure_mono fun x (hx : τ x ≤ r) =>
    hx.trans (NNReal.coe_le_coe.2 (Nat.lt_floor_add_one r).le)).trans ?_⟩
  have h2 := h1 ⌊r⌋₊
  push_cast at h2 ⊢
  refine h2.trans ?_
  rw [ENNReal.coe_toNNReal hV, mul_right_comm]
  refine mul_le_mul_left (?_ : (⌊r⌋₊ : ℝ≥0∞) + 1 ≤ 2 * r) V
  rw [two_mul]
  exact add_le_add (by exact_mod_cast Nat.floor_le zero_le) (by exact_mod_cast hr)

/-- **Slow cut-offs** exist on manifolds whose ends have translations. -/
theorem exists_isSlowCutoff [T2Space M] {G : Type*} [Group G] [MulAction G M]
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) : ∃ χ : ℕ → M → ℝ, IsSlowCutoff e G χ := by
  obtain ⟨C, hC⟩ := h.exists_frameVolume_le he hτ
  exact hτ.exists_isSlowCutoff hτG hC

end FurtherProofs.PropertyP.HasTranslations
