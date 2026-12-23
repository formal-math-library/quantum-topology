/-
Generic paths are transverse to smooth maps.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Generic paths

In a space of finite dimension two points of an open set are joined by a path in this set.  Almost
all paths between them are transverse to countably many given smooth maps, away from the end points.

## Main results

* `FurtherProofs.InstantonKnot.ae_exists_eq_deriv_add`: almost all paths.
* `FurtherProofs.InstantonKnot.exists_transverse_path`: a path that stands still near its ends.
-/

open MeasureTheory Set Function Filter Topology Module
open scoped ContDiff

namespace FurtherProofs.InstantonKnot

variable {X Λ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {c : ℝ → Λ}

/-- **Almost all paths** `c + χ v` are transverse to a smooth map where `χ` does not vanish. -/
theorem ae_exists_eq_deriv_add [MeasurableSpace Λ] [BorelSpace Λ] (μ : Measure Λ)
    [μ.IsAddHaarMeasure] {V : Set X} (hV : IsOpen V) {π : X → Λ} (hπ : ContDiffOn ℝ ∞ π V)
    (hc : ContDiff ℝ ∞ c) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ∀ᵐ v ∂μ, ∀ t, χ t ≠ 0 → ∀ s ∈ V, π s = c t + χ t • v →
      ∀ l, ∃ (τ : ℝ) (u : X), l = τ • deriv (fun t => c t + χ t • v) t + fderiv ℝ π s u := by
  let G (p : ℝ × X) : Λ := (χ p.1)⁻¹ • (π p.2 - c p.1)
  let O : Set (ℝ × X) := {t | χ t ≠ 0} ×ˢ V
  have hO : IsOpen O := (hχ.continuous.isOpen_preimage _ isOpen_ne).prod hV
  have hG : ContDiffOn ℝ ∞ G O :=
    ((hχ.comp contDiff_fst).contDiffOn.inv fun p hp => hp.1).smul
      ((hπ.comp contDiff_snd.contDiffOn fun p hp => hp.2).sub (hc.comp contDiff_fst).contDiffOn)
  have h0 := FloerAnalysis.MorseSard.addHaar_image_not_surjective_fderiv_eq_zero μ
    (r := finrank ℝ (ℝ × X) + 1) (by omega) (by omega) hO (hG.of_le (by exact_mod_cast le_top))
  filter_upwards [compl_mem_ae_iff.2 h0] with v hv t ht s hs hst l
  have hp : (t, s) ∈ O := ⟨ht, hs⟩
  have hGv : G (t, s) = v := by simp [G, hst, ht]
  have h1 : Surjective (fderiv ℝ G (t, s)) := by
    by_contra h1
    exact hv ⟨(t, s), ⟨hp, h1⟩, hGv⟩
  obtain ⟨⟨τ, u⟩, h2⟩ := h1 ((χ t)⁻¹ • l)
  have hc' := hc.differentiable (by simp) t
  have hχ' := (hχ.differentiable (by simp) t).hasDerivAt
  have h3 : HasFDerivAt G (fderiv ℝ G (t, s)) (t, s) :=
    ((hG.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hπ' : HasFDerivAt π (fderiv ℝ π s) s :=
    ((hπ.contDiffAt (hV.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
  have h4 : HasFDerivAt (fun p : ℝ × X => χ p.1) (deriv χ t • .fst ℝ ℝ X) (t, s) :=
    hχ'.comp_hasFDerivAt (t, s) hasFDerivAt_fst
  have h5 : HasFDerivAt (fun p : ℝ × X => π p.2 - c p.1)
      (fderiv ℝ π s ∘L .snd ℝ ℝ X - fderiv ℝ c t ∘L .fst ℝ ℝ X) (t, s) :=
    (hπ'.comp (t, s) hasFDerivAt_snd).sub (hc'.hasFDerivAt.comp (t, s) hasFDerivAt_fst)
  have h6 := (h4.smul h3).unique (h5.congr_of_eventuallyEq ((hO.eventually_mem hp).mono
    fun p hp => smul_inv_smul₀ hp.1 _))
  have h7 : l + (deriv χ t * τ) • v = fderiv ℝ π s u - τ • deriv c t := by
    have h := DFunLike.congr_fun h6 (τ, u)
    simpa [h2, hGv, ht] using h
  have h8 : deriv (fun t => c t + χ t • v) t = deriv c t + deriv χ t • v :=
    (hc'.hasDerivAt.add (hχ'.smul_const v)).deriv
  refine ⟨-τ, u, ?_⟩
  rw [h8, eq_sub_of_add_eq h7]
  module

/-- **A transverse path.**  Each path in an open set can be replaced by a path with the same ends
which stands still near them and is transverse to countably many smooth maps elsewhere. -/
theorem exists_transverse_path {ι : Type*} [Countable ι] {V : ι → Set X} (hV : ∀ i, IsOpen (V i))
    {π : ι → X → Λ} (hπ : ∀ i, ContDiffOn ℝ ∞ (π i) (V i)) {U : Set Λ} (hU : IsOpen U)
    (hc : ContDiff ℝ ∞ c) (hcU : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ U) :
    ∃ c' : ℝ → Λ, ContDiff ℝ ∞ c' ∧ (∀ t < 1 / 4, c' t = c 0) ∧ (∀ t > 3 / 4, c' t = c 1) ∧
      (∀ t, c' t ∈ U) ∧ ∀ t, c' t = c 0 ∨ c' t = c 1 ∨ ∀ i, ∀ s ∈ V i, π i s = c' t →
        ∀ l, ∃ (τ : ℝ) (u : X), l = τ • deriv c' t + fderiv ℝ (π i) s u := by
  borelize Λ
  let θ (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hθ0 (t : ℝ) : 0 ≤ θ t := Real.smoothTransition.nonneg _
  have hθ1 (t : ℝ) : θ t ≤ 1 := Real.smoothTransition.le_one _
  have hχ : ContDiff ℝ ∞ fun t => θ t * (1 - θ t) := hθ.mul (contDiff_const.sub hθ)
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_Icc.image hc.continuous).exists_thickening_subset_open hU
    (image_subset_iff.2 hcU)
  obtain ⟨v, hv, hvδ⟩ := (Measure.dense_of_ae (μ := Measure.addHaar) (ae_all_iff.2 fun i =>
    ae_exists_eq_deriv_add _ (hV i) (hπ i) (hc.comp hθ) hχ)).exists_mem_open Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self hδ⟩
  refine ⟨fun t => c (θ t) + (θ t * (1 - θ t)) • v, (hc.comp hθ).add (hχ.smul contDiff_const),
    fun t ht => ?_, fun t ht => ?_, fun t => ?_, fun t => ?_⟩
  · have h : θ t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [h]
  · have h : θ t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [h]
  · refine hδU (Metric.mem_thickening_iff.2 ⟨c (θ t), mem_image_of_mem _ ⟨hθ0 t, hθ1 t⟩, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (hθ0 t) (sub_nonneg.2 (hθ1 t)))]
    refine (mul_le_of_le_one_left (norm_nonneg v) ?_).trans_lt (mem_ball_zero_iff.1 hvδ)
    nlinarith [hθ0 t, hθ1 t]
  · by_cases h : θ t * (1 - θ t) = 0
    · rcases mul_eq_zero.1 h with h | h
      · exact .inl (by simp [h])
      · exact .inr (.inl (by simp [← sub_eq_zero.1 h]))
    · exact .inr (.inr fun i => hv i t h)

end FurtherProofs.InstantonKnot
