/-
Parametrised discs on which the radius is Morse without maxima.
-/
import Canon.Lemmas.Analysis.SecondDerivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The radius on a parametrised disc

At a parameter a parametrised disc is ribbon when, if the squared radius is critical there, its
second derivative is non-degenerate and positive on some vector.  This passes along local changes
of parameter.  A non-degenerate minimum grows quadratically, and a non-degenerate critical point
that is no maximum has a positive direction.

## Main results

* `Kirby.ExoticTrace.IsRibbonAt.comp`: changes of parameter.
* `Kirby.ExoticTrace.exists_pos_of_not_isLocalMax`: the positive direction.
* `Kirby.ExoticTrace.exists_growth_of_isLocalMin`: the growth at a minimum.
-/

open Set Metric Function Filter
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace Kirby.ExoticTrace

/-- At `z` the squared radius on the disc `d`, if critical, is non-degenerate and positive on
some vector. -/
def IsRibbonAt (d : ℂ → EuclideanSpace ℝ (Fin 4)) (z : ℂ) : Prop :=
  fderiv ℝ (fun y => ‖d y‖ ^ 2) z = 0 →
    Injective (fderiv ℝ (fderiv ℝ fun y => ‖d y‖ ^ 2) z) ∧
      ∃ v, 0 < fderiv ℝ (fderiv ℝ fun y => ‖d y‖ ^ 2) z v v

variable {d d' : ℂ → EuclideanSpace ℝ (Fin 4)} {z : ℂ}

/-- Where the radius grows along the ray it is not critical. -/
theorem isRibbonAt_of_inner_pos (hd : DifferentiableAt ℝ d z)
    (h : 0 < ⟪d z, fderiv ℝ d z z⟫_ℝ) : IsRibbonAt d z := fun hc => by
  have h' := DFunLike.congr_fun hc z
  have e : HasFDerivAt (fun y => ‖d y‖ ^ 2) _ z := hd.hasFDerivAt.norm_sq
  rw [e.fderiv] at h'
  simp at h'
  linarith

/-- It is a property of the germ. -/
theorem IsRibbonAt.congr (h : IsRibbonAt d z) (he : d =ᶠ[𝓝 z] d') : IsRibbonAt d' z := by
  have hf : (fun y => ‖d' y‖ ^ 2) =ᶠ[𝓝 z] fun y => ‖d y‖ ^ 2 := he.mono fun y hy => by simp [hy]
  intro hc
  have h1 : fderiv ℝ (fun y => ‖d' y‖ ^ 2) =ᶠ[𝓝 z] fderiv ℝ (fun y => ‖d y‖ ^ 2) := hf.fderiv
  rw [h1.fderiv_eq (𝕜 := ℝ)]
  exact h (by rwa [hf.fderiv_eq (𝕜 := ℝ)] at hc)

/-- A change of parameter keeps it. -/
theorem IsRibbonAt.comp {G : ℂ → ℂ} (h : IsRibbonAt d (G z)) (hd : ContDiffAt ℝ 2 d (G z))
    (hG : ContDiffAt ℝ 2 G z) (hb : Bijective (fderiv ℝ G z)) : IsRibbonAt (d ∘ G) z := by
  intro hc
  set f := fun y => ‖d y‖ ^ 2 with hfdef
  have hf : ContDiffAt ℝ 2 f (G z) := hd.norm_sq ℝ
  change fderiv ℝ (f ∘ G) z = 0 at hc
  show Injective (fderiv ℝ (fderiv ℝ (f ∘ G)) z) ∧
    ∃ v, 0 < fderiv ℝ (fderiv ℝ (f ∘ G)) z v v
  have h0 : fderiv ℝ f (G z) = 0 := by
    rw [fderiv_comp z (hf.differentiableAt (by norm_num)) (hG.differentiableAt (by norm_num))]
      at hc
    ext u
    obtain ⟨w, rfl⟩ := hb.2 u
    exact DFunLike.congr_fun hc w
  obtain ⟨hi, v, hv⟩ := h h0
  have e := SecondDerivative.fderiv_fderiv_comp hG hf h0
  refine ⟨fun u u' huu => hb.1 (hi (ContinuousLinearMap.ext fun w => ?_)), ?_⟩
  · obtain ⟨w', rfl⟩ := hb.2 w
    rw [← e, ← e, huu]
  · obtain ⟨w, rfl⟩ := hb.2 v
    exact ⟨w, by rwa [e]⟩

variable {f : ℂ → ℝ}

/-- The differential near a critical point is governed by the second derivative. -/
theorem eventually_abs_fderiv_sub_le (hf : ContDiffAt ℝ 2 f z) (h0 : fderiv ℝ f z = 0) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ y in 𝓝 z,
      |fderiv ℝ f y (y - z) - fderiv ℝ (fderiv ℝ f) z (y - z) (y - z)| ≤ ε * ‖y - z‖ ^ 2 := by
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  filter_upwards [(hasFDerivAt_iff_isLittleO.1 hD).def hε] with y hy
  rw [h0, sub_zero] at hy
  have h := (fderiv ℝ f y - fderiv ℝ (fderiv ℝ f) z (y - z)).le_opNorm (y - z)
  rw [sub_apply, Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [pow_two, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)

/-- A positive definite second derivative makes the differential grow along the rays. -/
theorem exists_growth_of_pos (hf : ContDiffAt ℝ 2 f z) (h0 : fderiv ℝ f z = 0)
    (hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z v v) :
    ∃ c > 0, ∀ᶠ y in 𝓝 z, c * ‖y - z‖ ^ 2 ≤ fderiv ℝ f y (y - z) := by
  set H := fderiv ℝ (fderiv ℝ f) z
  obtain ⟨u, hu, hum⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, by simp⟩
    ((H.continuous.clm_apply continuous_id).continuousOn (s := sphere (0 : ℂ) 1))
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have hlow : ∀ v, H u u * ‖v‖ ^ 2 ≤ H v v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h : H u u ≤ H (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
      isMinOn_iff.1 hum _ (by simp [hv'.ne'])
    simp only [map_smul, smul_apply, smul_eq_mul] at h
    rw [← mul_assoc, ← mul_inv, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h
    rw [pow_two]
    exact h
  refine ⟨H u u / 2, by have := hpos u hu0; positivity, ?_⟩
  filter_upwards [eventually_abs_fderiv_sub_le hf h0 (half_pos (hpos u hu0))] with y hy
  linarith [(abs_le.1 hy).1, hlow (y - z)]

/-- A function that grows along the rays from a point has a minimum there. -/
theorem isLocalMin_of_pos (hf : ContDiffAt ℝ 2 f z) (h0 : fderiv ℝ f z = 0)
    (hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) z v v) : IsLocalMin f z := by
  obtain ⟨c, hc, hgrow⟩ := exists_growth_of_pos hf h0 hpos
  have hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hgrow.and hd)
  filter_upwards [ball_mem_nhds z hr] with y hy
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (y - z) ∈ ball z r := fun t ht => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_iff_norm.1 hy)
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f (z + t • (y - z)))
      (fderiv ℝ f (z + t • (y - z)) (y - z)) t := fun t ht =>
    (hball _ (hmem t ht)).2.hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const (y - z)).const_add z)
  have hmono : MonotoneOn (fun t : ℝ => f (z + t • (y - z))) (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hder t ⟨ht.1.le, ht.2.le⟩).deriv]
    have h := (hball _ (hmem t ⟨ht.1.le, ht.2.le⟩)).1
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h
    nlinarith [ht.1, mul_nonneg hc.le (sq_nonneg ‖t • (y - z)‖)]
  simpa using hmono (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one

/-- A semidefinite and non-degenerate second derivative is definite. -/
theorem pos_of_nonneg_of_injective (hf : ContDiffAt ℝ 2 f z)
    (hinj : Injective (fderiv ℝ (fderiv ℝ f) z))
    (hnn : ∀ v, 0 ≤ fderiv ℝ (fderiv ℝ f) z v v) {v : ℂ} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ f) z v v := by
  refine (hnn v).lt_of_ne fun h => hv (hinj (ContinuousLinearMap.ext fun u => ?_))
  have hs := hf.isSymmSndFDerivAt (by simp)
  rw [map_zero, zero_apply]
  set H := fderiv ℝ (fderiv ℝ f) z with hH
  have hsymm : ∀ u w, H u w = H w u := hs.eq
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * H v u + t * t * H u u := fun t => by
    have := hnn (v + t • u)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
      hsymm u v, ← h] at this
    linarith
  by_contra hne
  have hpos : 0 < |H u u| + 1 := by positivity
  have h1 := hquad (-(H v u) / (|H u u| + 1))
  have h2 : H u u * ((H v u) ^ 2 / (|H u u| + 1) ^ 2) ≤
      (|H u u| + 1) * ((H v u) ^ 2 / (|H u u| + 1) ^ 2) :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) (by positivity)
  field_simp at h1 h2
  nlinarith [sq_pos_of_ne_zero hne]

/-- A non-degenerate critical point that is no maximum has a positive direction. -/
theorem exists_pos_of_not_isLocalMax (hf : ContDiffAt ℝ 2 f z) (h0 : fderiv ℝ f z = 0)
    (hinj : Injective (fderiv ℝ (fderiv ℝ f) z)) (hmax : ¬ IsLocalMax f z) :
    ∃ v, 0 < fderiv ℝ (fderiv ℝ f) z v v := by
  by_contra h
  push Not at h
  have e : fderiv ℝ (fderiv ℝ fun x => -f x) z = -fderiv ℝ (fderiv ℝ f) z := by
    rw [show (fderiv ℝ fun x => -f x) = -fderiv ℝ f from funext fun y => fderiv_fun_neg, fderiv_neg]
  have hn : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ fun x => -f x) z v v := fun v hv =>
    pos_of_nonneg_of_injective hf.neg (by rw [e]; exact fun u u' hu => hinj (neg_injective hu))
      (fun w => by rw [e]; simpa using h w) hv
  refine hmax (IsLocalMin.neg (isLocalMin_of_pos hf.neg ?_ hn) |>.congr ?_)
  · rw [fderiv_fun_neg, h0, neg_zero]
  · exact Eventually.of_forall fun y => neg_neg _

/-- At a non-degenerate minimum the differential grows along the rays. -/
theorem exists_growth_of_isLocalMin (hf : ContDiffAt ℝ 2 f z) (hmin : IsLocalMin f z)
    (hinj : Injective (fderiv ℝ (fderiv ℝ f) z)) :
    ∃ c > 0, ∀ᶠ y in 𝓝 z, c * ‖y - z‖ ^ 2 ≤ fderiv ℝ f y (y - z) := by
  have h0 := hmin.fderiv_eq_zero
  refine exists_growth_of_pos hf h0 fun v hv => pos_of_nonneg_of_injective hf hinj (fun u => ?_) hv
  by_contra hu
  rw [not_le] at hu
  set k := -fderiv ℝ (fderiv ℝ f) z u u with hk
  have hε : 0 < k / (2 * (‖u‖ ^ 2 + 1)) := by
    have : 0 < k := by linarith
    positivity
  have hd : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), f z ≤ f (z + t • u) ∧ DifferentiableAt ℝ f (z + t • u) ∧
      |fderiv ℝ f (z + t • u) (t • u) - fderiv ℝ (fderiv ℝ f) z (t • u) (t • u)| ≤
        k / (2 * (‖u‖ ^ 2 + 1)) * ‖t • u‖ ^ 2 := by
    have hc : Tendsto (fun t : ℝ => z + t • u) (𝓝 0) (𝓝 z) :=
      Continuous.tendsto' (by fun_prop) 0 z (by simp)
    filter_upwards [hc.eventually ((hmin : ∀ᶠ y in 𝓝 z, f z ≤ f y).and
      (hd.and (eventually_abs_fderiv_sub_le hf h0 hε)))] with t ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by simpa using h3⟩
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hmem : ∀ t ∈ Icc (0 : ℝ) (s / 2), t ∈ ball (0 : ℝ) s := fun t ht => by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg ht.1]
    linarith [ht.2]
  have hder : ∀ t ∈ Icc (0 : ℝ) (s / 2), HasDerivAt (fun t : ℝ => f (z + t • u))
      (fderiv ℝ f (z + t • u) u) t := fun t ht =>
    (hball t (hmem t ht)).2.1.hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).smul_const u).const_add z)
  have hanti : StrictAntiOn (fun t : ℝ => f (z + t • u)) (Icc 0 (s / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hder t ⟨ht.1.le, ht.2.le⟩).deriv]
    have h := (abs_le.1 (hball t (hmem t ⟨ht.1.le, ht.2.le⟩)).2.2).2
    simp only [map_smul, smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.1.le] at h
    have hb : k / (2 * (‖u‖ ^ 2 + 1)) * ‖u‖ ^ 2 < k := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖u‖]
    have := mul_lt_mul_of_pos_left hb (pow_pos ht.1 2)
    nlinarith [ht.1]
  have h := hanti (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (half_pos hs)
  simp only [zero_smul, add_zero] at h
  linarith [(hball (s / 2) (hmem _ (right_mem_Icc.2 (by linarith)))).1]

end Kirby.ExoticTrace
