/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Frames
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Strongly continuous unitary families act continuously on compact operators

A family of operators of norm at most one that is continuous at each vector is continuous in
norm after composition with a compact operator.  So the conjugation by a unitary family, strongly
continuous with its adjoints, is continuous on the compact operators and on the frames.

## Main results

* `KTheory.continuous_mul_of_isCompactOperator`: composition with a compact operator.
* `KTheory.continuous_star_mul_mul`: conjugation of a compact operator.
* `KTheory.Frame.continuous_conj_of_strong`: conjugation of frames.
-/

noncomputable section

open Filter
open scoped Topology

namespace KTheory

variable {Y H : Type*} [TopologicalSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A strongly continuous family of contractions is norm continuous after composition with a
compact operator. -/
theorem continuous_mul_of_isCompactOperator {B : Y → H →L[ℂ] H} (hb : ∀ y, ‖B y‖ ≤ 1)
    (hB : ∀ v : H, Continuous fun y => B y v) {K : H →L[ℂ] H} (hK : IsCompactOperator K) :
    Continuous fun y => B y * K := by
  refine continuous_iff_continuousAt.2 fun y₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨t, htf, hts⟩ := Metric.totallyBounded_iff.1
    (hK.isCompact_closure_image_of_bounded (Metric.isBounded_closedBall (x := (0 : H))
      (r := 1))).totallyBounded (ε / 6) (by positivity)
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ c ∈ t, ‖B y c - B y₀ c‖ < ε / 6 := by
    refine htf.eventually_all.2 fun c _ => ?_
    refine (Metric.tendsto_nhds.1 ((hB c).tendsto y₀) (ε / 6) (by positivity)).mono fun y hy => ?_
    rwa [← dist_eq_norm]
  filter_upwards [hev] with y hy
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm (C := ε / 2) (by positivity)
    fun x hx => ?_) (by linarith)
  have hmem : K x ∈ closure (K '' Metric.closedBall 0 1) :=
    subset_closure ⟨x, by simp [hx], rfl⟩
  obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 (hts hmem)
  rw [Metric.mem_ball, dist_eq_norm] at hxc
  calc ‖(B y * K - B y₀ * K) x‖
      = ‖B y (K x - c) - B y₀ (K x - c) + (B y c - B y₀ c)‖ := by
        congr 1
        simp only [sub_apply, mul_apply_eq_comp, map_sub]
        abel
    _ ≤ ‖B y (K x - c)‖ + ‖B y₀ (K x - c)‖ + ‖B y c - B y₀ c‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ ‖K x - c‖ + ‖K x - c‖ + ‖B y c - B y₀ c‖ := by
        gcongr <;> exact ((B _).le_of_opNorm_le (hb _) _).trans_eq (one_mul _)
    _ ≤ ε / 2 := by linarith [hy c hc]

variable [CompleteSpace H]

/-- A unitary operator has norm at most one. -/
theorem norm_coe_unitary_le_one (u : unitary (H →L[ℂ] H)) : ‖(u : H →L[ℂ] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul, Unitary.norm_map u v]

/-- A compact operator conjugated by a family of unitary operators whose adjoints are strongly
continuous varies continuously in norm. -/
theorem continuous_star_mul_mul {U : Y → unitary (H →L[ℂ] H)}
    (hU' : ∀ v : H, Continuous fun y => star (U y : H →L[ℂ] H) v) {K : H →L[ℂ] H}
    (hK : IsCompactOperator K) :
    Continuous fun y => star (U y : H →L[ℂ] H) * K * (U y : H →L[ℂ] H) := by
  have hs : ∀ y, ‖star (U y : H →L[ℂ] H)‖ ≤ 1 := fun y => by
    rw [← Unitary.coe_star]
    exact norm_coe_unitary_le_one _
  refine continuous_iff_continuousAt.2 fun y₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 := tendsto_iff_norm_sub_tendsto_zero.1
    ((continuous_mul_of_isCompactOperator hs hU' hK).tendsto y₀)
  have hKK : IsCompactOperator (star K * K : H →L[ℂ] H) := hK.clm_comp (star K)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.1
    ((continuous_mul_of_isCompactOperator hs hU' hKK).tendsto y₀)
  have h3 : Tendsto (fun y => Real.sqrt (2 * ‖star (U y : H →L[ℂ] H) * (star K * K) -
      star (U y₀ : H →L[ℂ] H) * (star K * K)‖)) (𝓝 y₀) (𝓝 0) := by
    simpa using ((h2.const_mul 2).sqrt)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_)
    (((h1.add h3).congr fun _ => rfl).trans (by rw [add_zero]))
  set u : H →L[ℂ] H := (U y : H →L[ℂ] H)
  set u₀ : H →L[ℂ] H := (U y₀ : H →L[ℂ] H)
  have hu : ‖u‖ ≤ 1 := norm_coe_unitary_le_one _
  have hu₀ : ‖u₀‖ ≤ 1 := norm_coe_unitary_le_one _
  have hsq : ‖K * (u - u₀)‖ ≤
      Real.sqrt (2 * ‖star u * (star K * K) - star u₀ * (star K * K)‖) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [pow_two, ← CStarRing.norm_star_mul_self]
    calc ‖star (K * (u - u₀)) * (K * (u - u₀))‖
        = ‖(star u * (star K * K) - star u₀ * (star K * K)) * (u - u₀)‖ := by
          congr 1
          rw [star_mul, star_sub, ← sub_mul, mul_assoc, mul_assoc, mul_assoc]
      _ ≤ ‖star u * (star K * K) - star u₀ * (star K * K)‖ * ‖u - u₀‖ := norm_mul_le _ _
      _ ≤ ‖star u * (star K * K) - star u₀ * (star K * K)‖ * 2 := by
          gcongr
          exact (norm_sub_le _ _).trans (by linarith)
      _ = _ := by ring
  calc ‖star u * K * u - star u₀ * K * u₀‖
      = ‖(star u * K - star u₀ * K) * u + star u₀ * (K * (u - u₀))‖ := by
        congr 1
        simp only [sub_mul, mul_sub, mul_assoc]
        abel
    _ ≤ ‖star u * K - star u₀ * K‖ * ‖u‖ + ‖star u₀‖ * ‖K * (u - u₀)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ ‖star u * K - star u₀ * K‖ * 1 + 1 * ‖K * (u - u₀)‖ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hs y₀) (norm_nonneg _))
    _ ≤ _ := by rw [mul_one, one_mul]; gcongr

/-- The value of a frame at a norm continuous family of compact operators is continuous in both. -/
theorem Frame.continuous_apply_uncurry {F : Y → H →L[ℂ] H} (hF : Continuous F)
    (hc : ∀ y, IsCompactOperator (F y)) :
    Continuous fun q : Y × Frame H => q.2.1 (F q.1) := by
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 := tendsto_iff_norm_sub_tendsto_zero.1 ((hF.comp continuous_fst).tendsto q₀)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.1
    (((Frame.continuous_apply (hc q₀.1)).comp continuous_snd).tendsto q₀)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) (by simpa using h1.add h2)
  calc ‖q.2.1 (F q.1) - q₀.2.1 (F q₀.1)‖
      = ‖q.2.1 (F q.1 - F q₀.1) + (q.2.1 (F q₀.1) - q₀.2.1 (F q₀.1))‖ := by
        rw [Frame.map_sub]
        congr 1
        abel
    _ ≤ ‖F q.1 - F q₀.1‖ + ‖q.2.1 (F q₀.1) - q₀.2.1 (F q₀.1)‖ :=
        (norm_add_le _ _).trans_eq (by rw [Frame.norm_apply])

/-- A family of unitary operators whose adjoints are strongly continuous moves frames
continuously. -/
theorem Frame.continuous_conj_of_strong {U : Y → unitary (H →L[ℂ] H)}
    (hU' : ∀ v : H, Continuous fun y => star (U y : H →L[ℂ] H) v) :
    Continuous fun q : Y × Frame H => q.2.conj (U q.1) := by
  refine Frame.continuous_iff_apply.2 fun K hK => ?_
  exact Frame.continuous_apply_uncurry (continuous_star_mul_mul hU' hK)
    fun y => (hK.clm_comp (star (U y : H →L[ℂ] H))).comp_clm (U y : H →L[ℂ] H)

end KTheory

end
