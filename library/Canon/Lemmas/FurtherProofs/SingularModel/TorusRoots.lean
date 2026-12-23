/-
Square roots of complex functions on a solid torus.
-/
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Square roots on a solid torus

A complex function without zeros on a solid torus without its core is the square of a continuous
function, up to factors which are coordinates of the solid torus.  Which factors are needed is seen
along the core and along small circles round it.

## Main results

* `FurtherProofs.SingularModel.exists_sq_ne`: closed curves which have no square root.
* `FurtherProofs.SingularModel.exists_sq_mul_eq`: a function which has no square root along the
  core, and one with a simple zero there.
-/

open Complex Set Filter Function
open scoped Real Topology

noncomputable section

namespace FurtherProofs.SingularModel

/-- A closed curve in the plane which meets the ray `[0, ∞)` once and crosses it there has no
continuous square root. -/
theorem exists_sq_ne {f s : ℝ → ℂ} {t : ℝ} {c : ℂ} (ht : 0 < (f t).re) (ht' : (f t).im = 0)
    (hf : ∀ r ∈ Ioo t (t + 2 * π), -f r ∈ slitPlane) (hc : HasDerivAt f c t) (hc0 : c.im ≠ 0)
    (hs : Continuous s) (hs' : Periodic s (2 * π)) : ∃ r, s r ^ 2 ≠ f r := by
  by_contra! h
  have him (r) : (f r).im = 2 * (s r).re * (s r).im := by
    rw [← h, sq, mul_im]
    ring
  have hre (r) : (f r).re = (s r).re ^ 2 - (s r).im ^ 2 := by
    rw [← h, sq, mul_re]
    ring
  -- the imaginary part of the root keeps its sign
  have h0 (r) (hr : r ∈ Ioo t (t + 2 * π)) : (s r).im ≠ 0 := fun h1 => by
    have h3 := hf r hr
    rw [mem_slitPlane_iff, neg_re, neg_im, hre, him, h1] at h3
    simp at h3
    linarith [sq_nonneg (s r).re]
  -- the imaginary part of the curve changes its sign
  have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (f (t + r)).im * (f (t + -r)).im < 0 := by
    have h1 : Tendsto (fun r => r⁻¹ * (f (t + r)).im) (𝓝[≠] 0) (𝓝 c.im) := by
      simpa [ht'] using hasDerivAt_iff_tendsto_slope_zero.1 (imCLM.hasFDerivAt.comp_hasDerivAt t hc)
    have h2 : Tendsto (fun r : ℝ => -r) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun r hr => neg_ne_zero.2 (ne_of_gt hr)⟩
    have h3 := (h1.mono_left (nhdsWithin_mono 0 fun r hr => ne_of_gt hr)).mul (h1.comp h2)
    filter_upwards [h3.eventually_const_lt (mul_self_pos.2 hc0), self_mem_nhdsWithin] with r h4 hr
    have h5 : 0 < r⁻¹ * r⁻¹ := mul_self_pos.2 (inv_ne_zero (ne_of_gt hr))
    rw [Function.comp_apply, inv_neg] at h4
    by_contra! h6
    nlinarith [mul_nonneg h5.le h6]
  have h2 : ∀ᶠ r : ℝ in 𝓝 0, 0 < (s (t + r)).re * (s (t + -r)).re := by
    have h2 : Continuous fun r => (s (t + r)).re * (s (t + -r)).re := by fun_prop
    refine h2.continuousAt.eventually_const_lt ?_
    simp only [neg_zero, add_zero]
    nlinarith [hre t, sq_nonneg (s t).im]
  obtain ⟨r, ⟨h1, h2⟩, hr, hr'⟩ := ((h1.and (h2.filter_mono nhdsWithin_le_nhds)).and
    (Ioo_mem_nhdsGT Real.pi_pos)).exists
  have h3 : (s (t + r)).im * (s (t + -r + 2 * π)).im < 0 := by
    rw [hs']
    rw [him, him] at h1
    nlinarith
  have hr1 : t + r ∈ Ioo t (t + 2 * π) := ⟨by linarith, by linarith⟩
  have hr2 : t + -r + 2 * π ∈ Ioo t (t + 2 * π) := ⟨by linarith, by linarith⟩
  have hg : ContinuousOn (fun r => (s r).im) (Ioo t (t + 2 * π)) := by fun_prop
  obtain ⟨q, hq, hq0⟩ : ∃ q ∈ Ioo t (t + 2 * π), (s q).im = 0 := by
    obtain h4 | h4 := mul_neg_iff.1 h3
    · exact isPreconnected_Ioo.intermediate_value hr2 hr1 hg ⟨h4.2.le, h4.1.le⟩
    · exact isPreconnected_Ioo.intermediate_value hr1 hr2 hg ⟨h4.1.le, h4.2.le⟩
  exact h0 q hq hq0

/-- Off its core a function without zeros on a solid torus is a square up to the two coordinates. -/
private theorem exists_sq_mul_eq_fun {u : Circle × ℂ → ℂ} (hu : ContinuousOn u {x | x.2 ≠ 0})
    (h0 : ∀ x, x.2 ≠ 0 → u x ≠ 0) : ∃ (s : Circle × ℂ → ℂ) (j k : Fin 2),
      ContinuousOn s {x | x.2 ≠ 0} ∧
        ∀ x, x.2 ≠ 0 → s x ^ 2 * ((x.1 : ℂ) ^ (j : ℕ) * x.2 ^ (k : ℕ)) = u x := by
  -- a square root over the universal cover
  let π' (p : ℝ × ℂ) : Circle × ℂ := (Circle.exp p.1, Complex.exp p.2)
  have hπ : Continuous π' := by fun_prop
  have hπ0 (p : ℝ × ℂ) : (π' p).2 ≠ 0 := Complex.exp_ne_zero _
  have hU : IsSimplyConnected (univ : Set (ℝ × ℂ)) :=
    have := convex_univ.contractibleSpace (E := ℝ × ℂ) univ_nonempty
    inferInstanceAs (SimplyConnectedSpace (univ : Set (ℝ × ℂ)))
  obtain ⟨q, hq, hqu⟩ := exists_continuousOn_pow_eq (n := 2) (g := u ∘ π') hU isOpen_univ
    (hu.comp_continuous hπ hπ0).continuousOn (by rintro ⟨p, -, hp⟩; exact h0 _ (hπ0 p) hp)
      two_ne_zero
  rw [continuousOn_univ] at hq
  have hq0 (p) : q p ≠ 0 := fun h => h0 _ (hπ0 p) ((hqu p).symm.trans (by simp [h]))
  have hsign (w : ℝ × ℂ) (hw : ∀ p, π' (p + w) = π' p) :
      ∃ j : Fin 2, ∀ p, q (p + w) = (-1) ^ (j : ℕ) * q p := by
    obtain h | h := isPreconnected_univ.eq_or_eq_neg_of_sq_eq (f := fun p => q (p + w)) (g := q)
      (hq.comp (continuous_id.add continuous_const)).continuousOn hq.continuousOn
      (fun p _ => by simp [hqu, hw]) fun {p} _ => hq0 p
    · exact ⟨0, fun p => by simpa using h (mem_univ p)⟩
    · exact ⟨1, fun p => by simpa using h (mem_univ p)⟩
  obtain ⟨j, hj⟩ := hsign (2 * π, 0) fun p => by simp [π', Circle.periodic_exp p.1]
  obtain ⟨k, hk⟩ := hsign (0, 2 * π * I) fun p => by simp [π', Complex.exp_periodic p.2]
  let r (p : ℝ × ℂ) : ℂ := q p * Complex.exp (-((j : ℕ) * (p.1 * I) + (k : ℕ) * p.2) / 2)
  have hr : Continuous r := by fun_prop
  have hru (p : ℝ × ℂ) :
      r p ^ 2 * (((π' p).1 : ℂ) ^ (j : ℕ) * (π' p).2 ^ (k : ℕ)) = u (π' p) := by
    simp only [r, π', mul_pow, hqu, Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_add, comp,
      mul_assoc]
    rw [show (_ : ℂ) + _ = 0 by push_cast; ring, Complex.exp_zero, mul_one]
  have hexp (l : ℕ) (c : ℂ) : (-1) ^ l * Complex.exp (c - l * (π * I)) = Complex.exp c := by
    rw [Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_pi_mul_I, mul_div_cancel₀ _ (by simp)]
  have hr1 : Periodic r (2 * π, 0) := fun p => by
    simp only [r, hj]
    rw [← hexp j (-((j : ℕ) * (p.1 * I) + (k : ℕ) * p.2) / 2), mul_comm (_ ^ _) (q p), mul_assoc]
    congr 3
    simp
    ring
  have hr2 : Periodic r (0, 2 * π * I) := fun p => by
    simp only [r, hk]
    rw [← hexp k (-((j : ℕ) * (p.1 * I) + (k : ℕ) * p.2) / 2), mul_comm (_ ^ _) (q p), mul_assoc]
    congr 3
    simp
    ring
  have hrπ {p p' : ℝ × ℂ} (h : π' p = π' p') : r p = r p' := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    obtain ⟨l, hl⟩ := Complex.exp_eq_exp_iff_exists_int.1 (congrArg Prod.snd h)
    have h1 : p = p' + m • (2 * π, 0) + l • (0, 2 * π * I) :=
      Prod.ext (by simp [hm]) (by simp [hl])
    rw [h1, hr2.zsmul l, hr1.zsmul m]
  have hπr {x : Circle × ℂ} (hx : x.2 ≠ 0) : π' (arg x.1, log x.2) = x :=
    Prod.ext (Circle.exp_arg _) (Complex.exp_log hx)
  refine ⟨fun x => r (arg x.1, log x.2), j, k, fun x hx => ContinuousAt.continuousWithinAt ?_,
    fun x hx => by have h1 := hru (arg x.1, log x.2); rwa [hπr hx] at h1⟩
  let l (y : Circle × ℂ) : ℝ × ℂ :=
    (arg x.1 + arg (y.1 / x.1 : Circle), log x.2 + log (y.2 / x.2))
  have hl : ContinuousAt l x := by
    refine (continuousAt_const.add ?_).prodMk (continuousAt_const.add ?_)
    · exact ContinuousAt.comp (g := arg) (f := fun y : Circle × ℂ => ((y.1 / x.1 : Circle) : ℂ))
        (continuousAt_arg (by simp)) (by fun_prop)
    · exact (continuousAt_snd.div_const x.2).clog (by simp [div_self hx])
  refine (hr.continuousAt.comp hl).congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually_ne hx] with y hy
  refine hrπ ((Prod.ext ?_ ?_ : π' (l y) = y).trans (hπr hy).symm)
  · exact (Circle.exp_add _ _).trans (by rw [Circle.exp_arg, Circle.exp_arg, mul_div_cancel])
  · exact (Complex.exp_add _ _).trans (by
      rw [Complex.exp_log hx, Complex.exp_log (div_ne_zero hy hx), mul_div_cancel₀ _ hx])

/-- A function on a circle whose values at opposite points have almost opposite directions has no
continuous square root. -/
private theorem false_of_sq_eq {f s : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ z ∈ Metric.sphere (0 : ℂ) r, (f (-z) / f z).re < 0)
    (hs : ContinuousOn s (Metric.sphere 0 r)) (h : ∀ z ∈ Metric.sphere 0 r, s z ^ 2 = f z) :
    False := by
  have hneg {z : ℂ} (hz : z ∈ Metric.sphere 0 r) : -z ∈ Metric.sphere (0 : ℂ) r := by simpa using hz
  have h0 (z) (hz : z ∈ Metric.sphere 0 r) : s z ≠ 0 := fun h0 => by
    simpa [← h z hz, h0] using hf z hz
  have hq : ContinuousOn (fun z => (s (-z) / s z).im) (Metric.sphere 0 r) :=
    Complex.continuous_im.comp_continuousOn
      ((hs.comp continuous_neg.continuousOn fun z => hneg).div hs h0)
  have hq0 (z) (hz : z ∈ Metric.sphere 0 r) : (s (-z) / s z).im ≠ 0 := fun h1 => by
    have h2 := hf z hz
    rw [← h z hz, ← h _ (hneg hz), ← div_pow, sq, Complex.mul_re, h1] at h2
    nlinarith [mul_self_nonneg (s (-z) / s z).re]
  have hc : IsPreconnected (Metric.sphere (0 : ℂ) r) :=
    isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 r
  have hr' : (r : ℂ) ∈ Metric.sphere (0 : ℂ) r := by simp [abs_of_nonneg hr]
  have h1 : (s (-(-r)) / s (-r)).im = -(s (-r) / s r).im / normSq (s (-r) / s r) := by
    rw [neg_neg, ← inv_div, Complex.inv_im]
  have h2 : 0 < normSq (s (-r) / s r) :=
    Complex.normSq_pos.2 (div_ne_zero (h0 _ (hneg hr')) (h0 _ hr'))
  have h3 : (s (-(-r)) / s (-r)).im * (s (-r) / s r).im ≤ 0 := by
    rw [h1, div_mul_eq_mul_div, neg_mul, neg_div]
    exact neg_nonpos.2 (div_nonneg (mul_self_nonneg _) h2.le)
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Metric.sphere (0 : ℂ) r, (s (-z) / s z).im = 0 := by
    obtain h4 | h4 := mul_nonpos_iff.1 h3
    · exact hc.intermediate_value hr' (hneg hr') hq ⟨h4.2, h4.1⟩
    · exact hc.intermediate_value (hneg hr') hr' hq ⟨h4.1, h4.2⟩
  exact hq0 z hz hz0

/-- Near a simple zero the values of a function at opposite points have almost opposite
directions. -/
private theorem eventually_re_neg {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} (hL : HasFDerivAt f L 0)
    (hL0 : Injective L) (hf : f 0 = 0) : ∀ᶠ z in 𝓝[≠] 0, (f (-z) / f z).re < 0 := by
  obtain ⟨K, hK, hKL⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL0)
  have hK' (z : ℂ) : ‖z‖ ≤ K * ‖L z‖ := by simpa using hKL.le_mul_dist z 0
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f z - L z‖ ≤ 1 / (4 * K) * ‖z‖ := by
    simpa [hf] using hL.isLittleO.def (c := 1 / (4 * K)) (by positivity)
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖f (-z) - L (-z)‖ ≤ 1 / (4 * K) * ‖-z‖ :=
    (continuous_neg.tendsto' (0 : ℂ) 0 neg_zero).eventually h1
  filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with z h1 h2 hz
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨c, hc⟩ : ∃ c, c = 1 / (4 * K) * ‖z‖ := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ by positivity
  have h3 : 4 * c ≤ ‖L z‖ := by
    rw [hc, show 4 * (1 / (4 * (K : ℝ)) * ‖z‖) = ‖z‖ / K by field_simp,
      div_le_iff₀' (NNReal.coe_pos.2 hK)]
    exact hK' z
  rw [norm_neg, map_neg, ← hc, sub_neg_eq_add] at h2
  rw [← hc] at h1
  have h4 : 3 * c ≤ ‖f z‖ := by linarith [norm_sub_norm_le (L z) (f z), norm_sub_rev (L z) (f z)]
  have h5 : ‖f (-z) + f z‖ ≤ 2 * c := by
    have h5 := norm_add_le (f (-z) + L z) (f z - L z)
    rw [add_add_sub_cancel] at h5
    linarith
  have h6 : f z ≠ 0 := norm_pos_iff.1 (by linarith)
  have h7 : ‖f (-z) / f z + 1‖ < 1 := by
    rw [div_add_one h6, norm_div, div_lt_one (norm_pos_iff.2 h6)]
    linarith
  have h8 := (Complex.re_le_norm _).trans_lt h7
  rw [Complex.add_re, Complex.one_re] at h8
  linarith

/-- **Two functions on a solid torus.**  The first one has no zeros, and no square root along the
core; the second one has a simple zero there.  Up to squares they are the two coordinates, but the
second one may be turned once more. -/
theorem exists_sq_mul_eq {u : Circle × ℂ → ℂ × ℂ} (hu : Continuous u) (h1 : ∀ x, (u x).1 ≠ 0)
    (h2 : ∀ x, (u x).2 = 0 ↔ x.2 = 0)
    (h3 : ∀ s : Circle → ℂ, Continuous s → ∃ a, s a ^ 2 ≠ (u (a, 0)).1) {L : ℂ →L[ℝ] ℂ}
    (hL : HasFDerivAt (fun z => (u (1, z)).2) L 0) (hL0 : Injective L) :
    ∃ (s : Circle × ℂ → ℂ × ℂ) (k : Fin 2), ContinuousOn s {x | x.2 ≠ 0} ∧ ∀ x, x.2 ≠ 0 →
      ((s x).1 ^ 2 * x.1, (s x).2 ^ 2 * ((x.1 : ℂ) ^ (k : ℕ) * x.2)) = u x := by
  obtain ⟨s, j, k, hs, hsu⟩ := exists_sq_mul_eq_fun hu.fst.continuousOn fun x _ => h1 x
  obtain ⟨t, l, m, ht, htu⟩ := exists_sq_mul_eq_fun hu.snd.continuousOn fun x hx => mt (h2 x).1 hx
  -- small meridians
  have hmer {f : ℂ → ℂ} {s : Circle × ℂ → ℂ} (hs : ContinuousOn s {x | x.2 ≠ 0})
      (hf : ∀ᶠ z in 𝓝[≠] 0, (f (-z) / f z).re < 0) (h : ∀ z, z ≠ 0 → s (1, z) ^ 2 = f z) :
      False := by
    obtain ⟨r, hr, h4⟩ := Metric.mem_nhdsWithin_iff.1 hf
    have h5 {z : ℂ} (hz : z ∈ Metric.sphere 0 (r / 2)) : z ≠ 0 ∧ ‖z‖ < r := by
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨fun h6 => by simp [h6] at hz; linarith, by linarith⟩
    exact false_of_sq_eq (half_pos hr).le (fun z hz => h4 ⟨by simpa using (h5 hz).2, (h5 hz).1⟩)
      (hs.comp (f := fun z => (1, z)) (by fun_prop) fun z hz => (h5 hz).1) fun z hz => h z (h5 hz).1
  have hm : m = 1 := by
    by_contra hm
    obtain rfl : m = 0 := by omega
    exact hmer ht (f := fun z => (u (1, z)).2) (eventually_re_neg hL hL0 ((h2 _).2 rfl))
      fun z hz => by simpa using htu (1, z) hz
  have hk : k = 0 := by
    by_contra hk
    obtain rfl : k = 1 := by omega
    refine hmer hs (f := fun z => (u (1, z)).1 / z) ?_ fun z hz => by
      simpa [eq_div_iff hz] using hsu (1, z) hz
    have h4 : Tendsto (fun z => -((u (1, -z)).1 / (u (1, z)).1)) (𝓝 0) (𝓝 (-1)) := by
      have h4 : Continuous fun z => -((u (1, -z)).1 / (u (1, z)).1) :=
        (Continuous.div (by fun_prop) (by fun_prop) fun z => h1 _).neg
      simpa [h1] using h4.tendsto 0
    filter_upwards [nhdsWithin_le_nhds (h4.eventually ((isOpen_lt continuous_re
      continuous_const).mem_nhds (by simp : (-1 : ℂ).re < 0))), self_mem_nhdsWithin] with z hz hz0
    convert! hz using 2
    field_simp [show z ≠ 0 from hz0]
  have hj : j = 1 := by
    by_contra hj
    obtain rfl : j = 0 := by omega
    subst hk
    have hq : Continuous fun x : ℝ × Circle => (u (x.2, 0)).1 / (u (x.2, x.1)).1 :=
      Continuous.div (by fun_prop) (by fun_prop) fun x => h1 _
    have h4 : ∀ᶠ r : ℝ in 𝓝 0, ∀ a ∈ (univ : Set Circle), 0 < ((u (a, 0)).1 / (u (a, r)).1).re :=
      isCompact_univ.eventually_forall_of_forall_eventually fun a _ =>
        (continuous_re.comp hq).continuousAt.eventually_const_lt (by simp [h1])
    obtain ⟨r, h4, hr⟩ :=
      ((h4.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
    obtain ⟨a, ha⟩ := h3 (fun a => s (a, r) * ((u (a, 0)).1 / (u (a, r)).1) ^ ((2 : ℕ)⁻¹ : ℂ)) <| by
      refine (hs.comp_continuous (f := fun a => (a, (r : ℂ))) (by fun_prop) fun a => by
        simpa using hr.ne').mul (continuous_iff_continuousAt.2 fun a => ?_)
      exact (continuousAt_cpow_const (.inl (h4 a (mem_univ a)))).comp
        (f := fun a => (u (a, 0)).1 / (u (a, r)).1)
          (hq.comp (f := fun a => (r, a)) (by fun_prop)).continuousAt
    refine ha ?_
    have h5 := hsu (a, r) (by simpa using hr.ne')
    rw [mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero]
    simp at h5
    rw [h5, mul_div_cancel₀ _ (h1 _)]
  subst hm hk hj
  refine ⟨fun x => (s x, t x), l, hs.prodMk ht, fun x hx => Prod.ext ?_ ?_⟩
  · simpa using hsu x hx
  · simpa using htu x hx

end FurtherProofs.SingularModel
