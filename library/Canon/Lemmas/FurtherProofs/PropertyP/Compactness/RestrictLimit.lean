/-
Limits of norms over growing sets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Cut

/-!
# Limits of norms over growing sets
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The exponents for the errors. -/
theorem one_le_and_ne_top {p : ℝ≥0∞} (hp : p ∈ ({2, 12 / 5} : Set ℝ≥0∞)) : 1 ≤ p ∧ p ≠ ⊤ := by
  rcases hp with rfl | rfl
  · exact ⟨one_le_two, ENNReal.ofNat_ne_top⟩
  · refine ⟨?_, (ENNReal.div_lt_top ENNReal.ofNat_ne_top (by norm_num)).ne⟩
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num

/-- Norms which are locally small are small on compact sets. -/
theorem tendsto_eLpNorm_restrict {κ X V : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup V] {μ : Measure X} {l : Filter κ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ⊤)
    {f : κ → X → V} {K : Set X} (hK : IsCompact K) (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x,
      Tendsto (fun n => eLpNorm (f n) p (μ.restrict U)) l (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) p (μ.restrict K)) l (𝓝 0) := by
  have h0 : ∀ {a b : κ → ℝ≥0∞}, (∀ n, a n ≤ b n) → Tendsto b l (𝓝 0) → Tendsto a l (𝓝 0) :=
    fun hab hb => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => zero_le) hab
  refine hK.induction_on (p := fun S => Tendsto (fun n => eLpNorm (f n) p (μ.restrict S)) l (𝓝 0))
    (by simpa using tendsto_const_nhds) (fun S T hST hT => h0 (fun n =>
      eLpNorm_mono_measure _ (Measure.restrict_mono hST le_rfl)) hT) (fun S T hS hT => h0 (fun n =>
      eLpNorm_restrict_union_le hp hp' (f n) S T) (by simpa using hS.add hT)) fun x hx => ?_
  obtain ⟨U, hU, h1⟩ := h x hx
  exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, h1⟩

end FurtherProofs.PropertyP
