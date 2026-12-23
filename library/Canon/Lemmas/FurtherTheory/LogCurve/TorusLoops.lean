/-
Loops, forms and their integrals on the square torus.
-/
import Canon.Lemmas.StatementNotions.EynardOrantin.Torus
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# A horizontal and a vertical loop on the square torus

On `ℂ / (ℤ + iℤ)` the straight loops with velocities `1` and `i` meet in one point, and the
holomorphic one-forms are the multiples of `dz`.  The mean of `℘` over horizontal segments is one
constant, which gives the integral of `(℘(z - w) + k) dz` over a horizontal loop.

## Main results

* `FurtherTheory.SquareTorus.existsUnique_mem_range`: the two loops meet once.
* `FurtherTheory.SquareTorus.exists_basis`: the multiples of `dz` are all holomorphic forms.
* `FurtherTheory.SquareTorus.integralAlong_bergman`: the integral of `℘(z - w) + k`.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff Interval

namespace FurtherTheory.SquareTorus

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin
open EynardOrantin.Torus

attribute [local instance] riemannSurface

/-- The velocity of a straight loop. -/
theorem deriv_extChartAt_loop (c v : ℂ) (t : ℝ) :
    deriv (extChartAt 𝓘(ℂ) (loop c v t) ∘ loop c v) t = v := by
  have h : (extChartAt 𝓘(ℂ) (loop c v t) : SquareTorus → ℂ) = chartAt ℂ (loop c v t) := by
    funext w
    simp
  rw [h, deriv_chartAt_loop]

/-- The loops with velocities `1` and `i` meet in one point. -/
theorem existsUnique_mem_range (y x : ℝ) (i : Fin 1) :
    ∃! q, q ∈ range (cycleA y i) ∧ q ∈ range (cycleB x i) := by
  refine ⟨proj (x + y * Complex.I), ⟨⟨x, ?_⟩, y, rfl⟩, ?_⟩
  · show proj _ = _
    rw [mul_one, add_comm]
  · rintro q ⟨⟨s, rfl⟩, t, ht⟩
    obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (show proj _ = proj _ from ht)
    have hs : s = x + a := by simpa using congrArg Complex.re he
    show proj _ = _
    rw [← proj_add_int (x + y * Complex.I) a 0, hs]
    push_cast
    ring_nf

/-- The coefficient of a holomorphic form is a constant. -/
theorem eq_of_analyticAt {f : SquareTorus → ℂ}
    (hf : ∀ p, AnalyticAt ℂ (chartCoeff f p) (extChartAt 𝓘(ℂ) p p)) (p q : SquareTorus) :
    f p = f q := by
  have hd : Differentiable ℂ (f ∘ proj) := fun z => by
    have h := hf (proj z)
    rw [chartCoeff_torus] at h
    obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (z := z) (proj_point (proj z)).symm
    rw [show extChartAt 𝓘(ℂ) (proj z) (proj z) = _ from he] at h
    have h1 : AnalyticAt ℂ (fun w => w + ((a : ℂ) + b * Complex.I)) z :=
      analyticAt_id.add analyticAt_const
    refine (AnalyticAt.comp (f := fun w => w + ((a : ℂ) + b * Complex.I)) h h1).differentiableAt
      |>.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    show f (proj w) = f (proj _)
    rw [proj_add_int]
  have hsurj : Function.Surjective proj := fun q => ⟨lift q, proj_lift q⟩
  have hc : Continuous f := (isLocalHomeomorph_proj.isOpenMap.isQuotientMap
    isLocalHomeomorph_proj.continuous hsurj).continuous_iff.2 hd.continuous
  have hb : Bornology.IsBounded (range (f ∘ proj)) :=
    (isCompact_range hc).isBounded.subset (range_comp_subset_range _ _)
  have h := hd.apply_eq_apply_of_bounded hb (lift p) (lift q)
  rwa [Function.comp_apply, Function.comp_apply, proj_lift, proj_lift] at h

/-- Constants are holomorphic forms. -/
theorem analyticAt_const_form (c : ℂ) (p : SquareTorus) :
    AnalyticAt ℂ (chartCoeff (fun _ : SquareTorus => c) p) (extChartAt 𝓘(ℂ) p p) := by
  rw [chartCoeff_torus]
  exact analyticAt_const

/-- The form `dz` is a basis of the holomorphic forms. -/
theorem exists_basis : ∃ η : Fin 1 → SquareTorus → ℂ,
    (∀ i p, AnalyticAt ℂ (chartCoeff (η i) p) (extChartAt 𝓘(ℂ) p p)) ∧
      ∀ f, (∀ p, AnalyticAt ℂ (chartCoeff f p) (extChartAt 𝓘(ℂ) p p)) →
        ∃! c : Fin 1 → ℂ, f = ∑ i, c i • η i := by
  refine ⟨fun _ _ => 1, fun _ => analyticAt_const_form 1, fun f hf =>
    ⟨fun _ => f 0, funext fun p => ?_, fun c hc => funext fun i => ?_⟩⟩
  · simpa using eq_of_analyticAt hf p 0
  · have := congrFun hc 0
    simp only [Finset.univ_unique, Finset.sum_singleton, Pi.smul_apply, smul_eq_mul,
      mul_one] at this
    rw [this, Subsingleton.elim i default]

/-- Away from the heights of the periods a point is no period. -/
theorem notMem_lattice {c : ℂ} (hc : ∀ n : ℤ, c.im ≠ n) : c ∉ periods.lattice := fun h => by
  obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.1 h
  exact hc b (by simp [periods])

/-- There `℘` is differentiable. -/
theorem differentiableAt_weierstrassP {c : ℂ} (hc : ∀ n : ℤ, c.im ≠ n) :
    DifferentiableAt ℂ periods.weierstrassP c :=
  (periods.analyticOnNhd_weierstrassP _ (notMem_lattice hc)).differentiableAt

/-- The mean of `℘` over the horizontal segment at height `y`. -/
def mean (y : ℝ) : ℂ := ∫ t in (0 : ℝ)..1, periods.weierstrassP (t + y * Complex.I)

/-- The mean of `℘` over a horizontal segment that avoids the periods. -/
def constantC : ℂ := mean (1 / 2)

/-- Between two rows of periods the mean does not depend on the height. -/
theorem mean_eq {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : mean y = constantC := by
  have H : DifferentiableOn ℂ periods.weierstrassP
      ([[(y * Complex.I : ℂ).re, (1 + (1 / 2 : ℝ) * Complex.I : ℂ).re]] ×ℂ
        [[(y * Complex.I : ℂ).im, (1 + (1 / 2 : ℝ) * Complex.I : ℂ).im]]) := fun c hc => by
    refine (differentiableAt_weierstrassP fun n hn => ?_).differentiableWithinAt
    have h2 := hc.2
    simp only [mem_preimage, hn, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.one_im,
      zero_add, mem_uIcc] at h2
    have h3 : (0 : ℝ) < n ∧ (n : ℝ) < 1 := by rcases h2 with h2 | h2 <;> constructor <;> linarith
    have h4 : 0 < n := by exact_mod_cast h3.1
    have h5 : n < 1 := by exact_mod_cast h3.2
    omega
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn _ _ _ H
  have hp : ∀ t : ℝ, periods.weierstrassP (((1 : ℝ) : ℂ) + t * Complex.I) =
      periods.weierstrassP (((0 : ℝ) : ℂ) + t * Complex.I) := fun t => by
    have := periods.weierstrassP_add_coe (((0 : ℝ) : ℂ) + t * Complex.I)
      ⟨_, int_add_int_mem_lattice 1 0⟩
    rw [← this]
    congr 1
    push_cast
    ring
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, mul_one, sub_self, Complex.add_re, Complex.one_re, add_zero, Complex.mul_im,
    Complex.add_im, Complex.one_im, zero_add, hp, add_sub_cancel_right] at h
  exact sub_eq_zero.1 h

/-- The integral of `℘` over any horizontal segment of length one that avoids the periods. -/
theorem integral_weierstrassP {c : ℂ} (hc : ∀ n : ℤ, c.im ≠ n) :
    ∫ t in (0 : ℝ)..1, periods.weierstrassP (t + c) = constantC := by
  have hper : Function.Periodic
      (fun t : ℝ => periods.weierstrassP (t + Int.fract c.im * Complex.I)) 1 := fun t => by
    have := periods.weierstrassP_add_coe (t + Int.fract c.im * Complex.I)
      ⟨_, int_add_int_mem_lattice 1 0⟩
    show periods.weierstrassP _ = periods.weierstrassP _
    rw [← this]
    congr 1
    push_cast
    ring
  have h1 : ∀ t : ℝ, periods.weierstrassP (t + c) =
      periods.weierstrassP (((t + c.re : ℝ) : ℂ) + Int.fract c.im * Complex.I) := fun t => by
    have := periods.weierstrassP_add_coe (((t + c.re : ℝ) : ℂ) + Int.fract c.im * Complex.I)
      ⟨_, int_add_int_mem_lattice 0 ⌊c.im⌋⟩
    rw [← this]
    congr 1
    conv_lhs => rw [← Complex.re_add_im c, ← Int.fract_add_floor c.im]
    push_cast
    ring
  have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := 1)
    (fun t : ℝ => periods.weierstrassP (t + Int.fract c.im * Complex.I)) c.re
  have h3 := hper.intervalIntegral_add_eq c.re 0
  simp only [h1]
  rw [h2, zero_add, add_comm 1, h3, zero_add]
  exact mean_eq (lt_of_le_of_ne (Int.fract_nonneg _) fun h => hc ⌊c.im⌋
    (by simpa [← h] using (Int.fract_add_floor c.im).symm)) (Int.fract_lt_one _)

/-- The integral of the form `(℘(z - w) + k) dz` over a horizontal loop that does not pass through
`w`. -/
theorem integralAlong_bergman {y : ℝ} {i : Fin 1} {p : SquareTorus} (hp : p ∉ range (cycleA y i))
    (k : ℂ) : integralAlong (fun q => bergman p q + k) (cycleA y i) = constantC + k := by
  replace hp : ∀ n : ℤ, (y * Complex.I - lift p).im ≠ n := fun n hn => by
    refine hp ⟨(lift p).re, ?_⟩
    show proj _ = p
    have h1 : (lift p : ℂ) + ((0 : ℤ) + n * Complex.I) = y * Complex.I + (lift p).re * 1 := by
      refine Complex.ext (by simp) ?_
      simp at hn ⊢
      linarith
    rw [← h1, proj_add_int, proj_lift]
  have h1 : ∀ t : ℝ, bergman p (loop (y * Complex.I) 1 t) + k =
      periods.weierstrassP (t + (y * Complex.I - lift p)) + k := fun t => by
    show periods.weierstrassP (lift p - lift (proj _)) + k = _
    have := periodic_of_proj_eq (f := fun w => periods.weierstrassP (lift p - w))
      (fun w l => by rw [sub_add_eq_sub_sub, periods.weierstrassP_sub_coe])
      (proj_lift (proj (y * Complex.I + t * 1)))
    rw [← this, ← periods.weierstrassP_neg]
    congr 2
    ring
  have h2 : IntervalIntegrable
      (fun t : ℝ => periods.weierstrassP (t + (y * Complex.I - lift p))) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) + (y * Complex.I - lift p))
        (differentiableAt_weierstrassP fun n => by simpa using hp n).continuousAt
        (by fun_prop)) _ _
  show ∫ t in (0 : ℝ)..1, (bergman p (loop (y * Complex.I) 1 t) + k) *
    deriv (extChartAt 𝓘(ℂ) (loop (y * Complex.I) 1 t) ∘ loop (y * Complex.I) 1) t = _
  simp only [h1, deriv_extChartAt_loop, mul_one]
  rw [intervalIntegral.integral_add h2 intervalIntegrable_const, integral_weierstrassP hp]
  simp

/-- The form `(℘(z - w) + k) dz` has no pole other than `w`. -/
theorem analyticAt_bergman_add (k : ℂ) {p q : SquareTorus} (hpq : p ≠ q) :
    AnalyticAt ℂ (chartCoeff (fun p => bergman q p + k) p) (extChartAt 𝓘(ℂ) p p) := by
  rw [chartCoeff_torus]
  refine AnalyticAt.add ?_ analyticAt_const
  have h := analyticAt_bergman hpq
  rwa [chartCoeff_torus] at h

/-- At `w` it has a double pole without residue. -/
theorem bergman_add_diagonal (k : ℂ) (q : SquareTorus) : ∃ h : ℂ → ℂ,
    AnalyticAt ℂ h (extChartAt 𝓘(ℂ) q q) ∧ ∀ᶠ z in 𝓝[≠] (extChartAt 𝓘(ℂ) q q),
      chartCoeff (fun p => bergman q p + k) q z =
        1 / (z - extChartAt 𝓘(ℂ) q q) ^ 2 + h z := by
  obtain ⟨h, hh, hd⟩ := bergman_diagonal q
  refine ⟨fun z => h z + k, hh.add analyticAt_const, Eventually.of_forall fun z => ?_⟩
  have h1 := hd z
  rw [chartCoeff_torus] at h1 ⊢
  exact (congrArg (· + k) h1).trans (add_assoc _ _ _)

end FurtherTheory.SquareTorus

end
