/-
Morrey's lemma on shells in Euclidean four-space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Filling
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Morrey's lemma on shells

The oscillation of a function on a shell about the origin in Euclidean four-space is bounded by the
norm of its differential in `L⁵`, with a constant which only depends on the radius.

## Main results

* `FurtherProofs.PropertyP.exists_norm_sub_le_of_isPreconnected`: oscillations on compact
  connected sets.
* `FurtherProofs.PropertyP.exists_norm_sub_le_shell`: Morrey's lemma on shells.
-/

open MeasureTheory Set Metric
open scoped ContDiff ENNReal Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

/-- On a compact connected set the oscillation of a function is bounded by its oscillation on balls
of a fixed radius. -/
theorem exists_norm_sub_le_of_isPreconnected {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (hS : IsPreconnected S) (hc : IsCompact S) {r : ℝ} (hr : 0 < r) (V : Type*)
    [SeminormedAddCommGroup V] : ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : X → V} {δ : ℝ},
      (∀ x ∈ S, ∀ y ∈ S, dist y x < r → ‖f x - f y‖ ≤ δ) →
        ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * δ := by
  have h (x) (hx : x ∈ S) (y) (hy : y ∈ S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : X → V) (δ : ℝ),
      (∀ x ∈ S, ∀ y ∈ S, dist y x < r → ‖f x - f y‖ ≤ δ) → ‖f x - f y‖ ≤ C * δ := by
    refine hS.induction₂ (fun x y => ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : X → V) (δ : ℝ),
      (∀ x ∈ S, ∀ y ∈ S, dist y x < r → ‖f x - f y‖ ≤ δ) → ‖f x - f y‖ ≤ C * δ)
      (fun x hx => ?_) ?_ ?_ hx hy
    · filter_upwards [inter_mem_nhdsWithin S (ball_mem_nhds x hr)] with y hy
      exact ⟨1, zero_le_one, fun f δ hf => (hf x hx y hy.1 hy.2).trans_eq (one_mul δ).symm⟩
    · rintro x y z - - - ⟨C, hC, h1⟩ ⟨D, hD, h2⟩
      refine ⟨C + D, by positivity, fun f δ hf => ?_⟩
      rw [add_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (f y) _).trans (add_le_add (h1 f δ hf) (h2 f δ hf))
    · rintro x y - - ⟨C, hC, h1⟩
      exact ⟨C, hC, fun f δ hf => norm_sub_rev (f x) (f y) ▸ h1 f δ hf⟩
  choose! C hC0 hC using h
  obtain ⟨t, htS, ht⟩ := hc.elim_nhds_subcover (fun x => ball x r) fun x _ => ball_mem_nhds x hr
  have hC' (x) (hx : x ∈ t) (y) (hy : y ∈ t) : C x y ≤ ∑ x ∈ t, ∑ y ∈ t, C x y :=
    (Finset.single_le_sum (f := fun y => C x y) (fun y hy => hC0 x (htS x hx) y (htS y hy))
      hy).trans (Finset.single_le_sum (f := fun x => ∑ y ∈ t, C x y) (fun x hx =>
        Finset.sum_nonneg fun y hy => hC0 x (htS x hx) y (htS y hy)) hx)
  have h0 : 0 ≤ ∑ x ∈ t, ∑ y ∈ t, C x y := Finset.sum_nonneg fun x hx =>
    Finset.sum_nonneg fun y hy => hC0 x (htS x hx) y (htS y hy)
  refine ⟨2 + ∑ x ∈ t, ∑ y ∈ t, C x y, by positivity, fun {f δ} hf x hx y hy => ?_⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hf x hx x hx (by simpa using hr))
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht hx)
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (ht hy)
  have h1 := hf p (htS p hp) x hx hxp
  have h2 := hf q (htS q hq) y hy hyq
  have h3 := (hC p (htS p hp) q (htS q hq) f δ hf).trans
    (mul_le_mul_of_nonneg_right (hC' p hp q hq) hδ)
  have h4 := norm_sub_le_norm_sub_add_norm_sub (f x) (f p) (f y)
  have h5 := norm_sub_le_norm_sub_add_norm_sub (f p) (f q) (f y)
  rw [norm_sub_rev] at h1
  linarith

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- **Morrey's lemma on the shell** in a fixed scale. -/
theorem exists_norm_sub_le_thinShell : ∃ C : ℝ, 0 < C ∧
    ∀ {f : EuclideanSpace ℝ (Fin 4) → V} {δ : ℝ}, ContDiffOn ℝ 1 f thinShell → 0 ≤ δ →
      eLpNorm (fderiv ℝ f) 5 (volume.restrict thinShell) ≤ ENNReal.ofReal δ →
        ∀ x ∈ thinShell, ∀ y ∈ thinShell, ‖f x - f y‖ ≤ C * δ := by
  obtain ⟨C, hC, hchain⟩ := exists_norm_sub_le_of_isPreconnected
    (isPreconnected_sphere (E := EuclideanSpace ℝ (Fin 4)) (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 (1 / 6)) (isCompact_sphere _ _) (r := 1 / 24) (by norm_num) V
  set K : ℝ≥0∞ := 2 * ENNReal.ofReal (1 / 12 * (5 / (5 - 4))) *
    volume (ball (0 : EuclideanSpace ℝ (Fin 4)) (1 / 24)) ^ (-(1 / 5) : ℝ)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_ne_zero (measure_ball_pos _ _ (by norm_num)).ne' measure_ball_lt_top.ne)
  refine ⟨(C + 2) * (K.toReal + 1), by positivity, fun {f δ} hf hδ hf5 => ?_⟩
  set S : Set (EuclideanSpace ℝ (Fin 4)) := sphere 0 (1 / 6)
  have hball {c : EuclideanSpace ℝ (Fin 4)} (hc : c ∈ S) : ball c (1 / 24) ⊆ thinShell := by
    intro x hx
    rw [mem_sphere_zero_iff_norm] at hc
    rw [mem_ball, dist_eq_norm] at hx
    have h1 := norm_sub_norm_le x c
    have h2 := norm_sub_norm_le c x
    rw [norm_sub_rev] at h2
    constructor <;> linarith
  -- on small balls
  have hloc (c) (hc : c ∈ S) (x) (hx : x ∈ ball c (1 / 24)) (y) (hy : y ∈ ball c (1 / 24)) :
      ‖f x - f y‖ ≤ K.toReal * δ := by
    have h1 := FloerAnalysis.enorm_sub_le_morrey (μ := volume) (u := f) (u' := fderiv ℝ f) (p := 5)
      (R := 1 / 12) (convex_ball c (1 / 24)) measurableSet_ball (fun a ha b hb => by
        have h1 := dist_triangle_right b a c
        rw [dist_eq_norm] at h1
        linarith [mem_ball.1 ha, mem_ball.1 hb]) (by norm_num) (by simp; norm_num)
      (measure_ball_pos _ _ (by norm_num)).ne'
      (fun z hz => ((hf.contDiffAt (isOpen_thinShell.mem_nhds (hball hc hz))).differentiableAt
        one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      ((hf.continuousOn_fderiv_of_isOpen isOpen_thinShell le_rfl).mono (hball hc)) hy hx
    have h2 : (∫⁻ z in ball c (1 / 24), ‖fderiv ℝ f z‖ₑ ^ (5 : ℝ)) ^ (1 / 5 : ℝ) ≤
        ENNReal.ofReal δ := by
      refine le_trans ?_ ((eLpNorm_mono_measure _ (Measure.restrict_mono (hball hc) le_rfl)).trans
        hf5)
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top,
        ENNReal.toReal_ofNat]
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm, ENNReal.ofReal_mul
      ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK]
    refine h1.trans (mul_le_mul' (le_of_eq ?_) h2)
    rw [finrank_euclideanSpace_fin, Measure.addHaar_ball_center volume c]
    norm_num [K]
  have hfS := hchain (f := f) (δ := K.toReal * δ) fun x hx y hy hxy =>
    hloc x hx x (mem_ball_self (by norm_num)) y hxy
  have hc (x) (hx : x ∈ thinShell) : ∃ c ∈ S, ‖f x - f c‖ ≤ K.toReal * δ := by
    have h0 : 0 < ‖x‖ := by linarith [hx.1]
    have h1 : (1 / (6 * ‖x‖)) • x ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp
    refine ⟨_, h1, hloc _ h1 _ ?_ _ (mem_ball_self (by norm_num))⟩
    have h2 : x - (1 / (6 * ‖x‖)) • x = ((‖x‖ - 1 / 6) / ‖x‖) • x := by
      rw [sub_div, sub_smul, div_self h0.ne', one_smul, div_div]
    rw [mem_ball, dist_eq_norm, h2, norm_smul, norm_div, norm_norm, div_mul_cancel₀ _ h0.ne',
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  intro x hx y hy
  obtain ⟨p, hp, hxp⟩ := hc x hx
  obtain ⟨q, hq, hyq⟩ := hc y hy
  have h1 := norm_sub_le_norm_sub_add_norm_sub (f x) (f p) (f y)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (f p) (f q) (f y)
  rw [norm_sub_rev] at hyq
  have h3 : 0 ≤ (C + 2) * δ := by positivity
  linarith [hfS p hp q hq]

/-- **Morrey's lemma on shells** of any radius. -/
theorem exists_norm_sub_le_shell : ∃ C : ℝ, 0 < C ∧
    ∀ {f : EuclideanSpace ℝ (Fin 4) → V} {ρ δ : ℝ}, 0 < ρ → 0 ≤ δ →
      (∀ x, ρ / 2 < ‖x‖ → ‖x‖ < 5 * ρ / 6 → ContDiffAt ℝ 1 f x) →
      eLpNorm (fderiv ℝ f) 5 (volume.restrict {x | ρ / 2 < ‖x‖ ∧ ‖x‖ < 5 * ρ / 6}) ≤
        ENNReal.ofReal δ →
      ∀ x, ρ / 2 < ‖x‖ → ‖x‖ < 5 * ρ / 6 → ∀ y, ρ / 2 < ‖y‖ → ‖y‖ < 5 * ρ / 6 →
        ‖f x - f y‖ ≤ C * (ρ ^ (1 / 5 : ℝ) * δ) := by
  obtain ⟨C, hC, hmain⟩ := exists_norm_sub_le_thinShell V
  refine ⟨4 * C, by positivity, fun {f ρ δ} hρ hδ hf hf5 => ?_⟩
  set s := 4 * ρ with hs
  have hs0 : 0 < s := by positivity
  have hpre : (fun y => (0 : EuclideanSpace ℝ (Fin 4)) + s • y) ⁻¹'
      {x | ρ / 2 < ‖x‖ ∧ ‖x‖ < 5 * ρ / 6} = thinShell := by
    ext y
    rw [mem_preimage, mem_ofPred_eq, zero_add, norm_smul, Real.norm_of_nonneg hs0.le]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> refine lt_of_mul_lt_mul_left (a := s) ?_ hs0.le <;> linarith
    · rintro ⟨h1, h2⟩
      have h3 := mul_lt_mul_of_pos_left h1 hs0
      have h4 := mul_lt_mul_of_pos_left h2 hs0
      constructor <;> linarith
  have hmem {y} (hy : y ∈ thinShell) : ρ / 2 < ‖0 + s • y‖ ∧ ‖0 + s • y‖ < 5 * ρ / 6 := by
    rwa [← hpre] at hy
  have hd {y} (hy : y ∈ thinShell) : fderiv ℝ (fun y => f (0 + s • y)) y =
      s • fderiv ℝ f (0 + s • y) := by
    have h1 := (((hf _ (hmem hy).1 (hmem hy).2).differentiableAt one_ne_zero).hasFDerivAt.comp y
      (hasFDerivAt_add_smul 0 s y)).fderiv
    rw [Function.comp_def] at h1
    rw [h1]
    ext w
    simp
  have h1 := hmain (f := fun y => f (0 + s • y)) (δ := 4 * (ρ ^ (1 / 5 : ℝ) * δ)) (fun y hy =>
    ((hf _ (hmem hy).1 (hmem hy).2).comp y (by fun_prop)).contDiffWithinAt) (by positivity) ?_
  · intro x hx hx' y hy hy'
    have h2 {x : EuclideanSpace ℝ (Fin 4)} (hx : ρ / 2 < ‖x‖) (hx' : ‖x‖ < 5 * ρ / 6) :
        unscale 0 s x ∈ thinShell := by
      rw [← hpre, mem_preimage, add_smul_unscale hs0.ne']
      exact ⟨hx, hx'⟩
    have h3 := h1 _ (h2 hx hx') _ (h2 hy hy')
    rw [add_smul_unscale hs0.ne', add_smul_unscale hs0.ne'] at h3
    linarith
  · rw [eLpNorm_eq_rescale 0 hs0, hpre, ENNReal.toReal_ofNat] at hf5
    rw [eLpNorm_congr_ae (ae_restrict_of_forall_mem isOpen_thinShell.measurableSet fun y hy =>
      hd hy)]
    refine (eLpNorm_const_smul_le (c := s) (f := fun y => fderiv ℝ f (0 + s • y))).trans ?_
    have h2 : ENNReal.ofReal (s ^ (1 / 5 : ℝ)) * ENNReal.ofReal (s ^ (4 / 5 : ℝ)) = ‖s‖ₑ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hs0, Real.enorm_of_nonneg hs0.le]
      norm_num
    rw [← h2, mul_assoc]
    refine (mul_le_mul_right hf5 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), hs, Real.mul_rpow (by norm_num) hρ.le, mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc (4 : ℝ) ^ (1 / 5 : ℝ) ≤ 4 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := Real.rpow_one 4

end FurtherProofs.PropertyP
