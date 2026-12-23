/-
A path from a ramification point of a spectral curve on the square torus.
-/
import Canon.Lemmas.FurtherTheory.RamifiedRoot.PrimeFactor
import Canon.Lemmas.FurtherTheory.TorusRoot.Curve

/-!
# A path from a ramification point on the square torus

The path leads from `i / 2` to `i / 2 + p`, where `0 < p < 1 / 2`.  Along it `℘` and the
differential of `u` are real.

## Main definitions

* `FurtherTheory.TorusRoot.path`: the path.
* `FurtherTheory.TorusRoot.potential`: the function `u` along it.
* `FurtherTheory.TorusRoot.coordinate`: the root of its differences from the value at `i / 2`.

## Main results

* `FurtherTheory.TorusRoot.exists_tendsto_coordinate_mul_primeFactor`: the limit of the factor made
  of prime forms.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff ComplexConjugate

namespace FurtherTheory.TorusRoot

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus
open SquareTorus

attribute [local instance] riemannSurface

/-- The lattice is stable under conjugation. -/
theorem conj_mem {z : ℂ} (hz : z ∈ periods.lattice) : conj z ∈ periods.lattice := by
  obtain ⟨a, b, rfl⟩ := PeriodPair.mem_lattice.1 hz
  exact PeriodPair.mem_lattice.2 ⟨a, -b, by simp [periods]⟩

/-- The function `℘` is real. -/
theorem weierstrassP_conj (z : ℂ) :
    periods.weierstrassP (conj z) = conj (periods.weierstrassP z) := by
  have h : Function.Involutive fun l : periods.lattice =>
      (⟨conj (l : ℂ), conj_mem l.2⟩ : periods.lattice) := fun l => by simp
  simp only [PeriodPair.weierstrassP]
  rw [Complex.conj_tsum, ← h.toPerm.tsum_eq]
  congr with l
  simp

/-- The value of `℘ - ℘ (1 / 2)` on the horizontal line through `i / 2`. -/
def value (r : ℝ) : ℝ := (shiftedP (Complex.I / 2 + r)).re

/-- It is real. -/
theorem value_eq (r : ℝ) : (value r : ℂ) = shiftedP (Complex.I / 2 + r) := by
  have h0 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have h1 : ∀ z, conj (shiftedP z) = shiftedP (conj z) := fun z => by
    have h2 : periods.weierstrassP (1 / 2) = conj (periods.weierstrassP (1 / 2)) := by
      rw [← weierstrassP_conj]
      simp [h0]
    rw [shiftedP, shiftedP, map_sub, ← h2, weierstrassP_conj]
  refine Complex.conj_eq_iff_re.1 ?_
  rw [h1, ← shiftedP_add (l := Complex.I) (by simpa using int_add_int_mem_lattice 0 1)]
  congr 1
  simp only [map_add, map_div₀, Complex.conj_I, Complex.conj_ofReal, h0]
  ring

/-- The points of the line, and their doubles. -/
theorem line_notMem (r : ℝ) : Complex.I / 2 + r ∉ periods.lattice ∧
    Complex.I / 2 + r + 1 / 2 ∉ periods.lattice := by
  have h : ∀ r : ℝ, Complex.I / 2 + r ∉ periods.lattice := fun r h => by
    obtain ⟨a, b, h⟩ := PeriodPair.mem_lattice.1 h
    have h1 := congrArg Complex.im h
    simp [periods] at h1
    have h2 : ((2 * b : ℤ) : ℝ) = 1 := by push_cast; linarith
    have h3 : 2 * b = 1 := by exact_mod_cast h2
    omega
  refine ⟨h r, ?_⟩
  convert h (r + 1 / 2) using 2
  push_cast
  ring

/-- The double of a point of the line is a period only at the points of order two. -/
theorem line_add_self_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1 / 2) :
    Complex.I / 2 + r + (Complex.I / 2 + r) ∈ periods.lattice ↔ r = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, b, h⟩ := PeriodPair.mem_lattice.1 h
    have h2 := congrArg Complex.re h
    simp [periods] at h2
    have h3 : (a : ℝ) < 1 := by linarith
    have h4 : (0 : ℝ) ≤ a := by linarith
    have h5 : a < 1 := by exact_mod_cast h3
    have h6 : 0 ≤ a := by exact_mod_cast h4
    have h7 : a = 0 := by omega
    rw [h7] at h2
    push_cast at h2
    linarith
  · rintro rfl
    convert int_add_int_mem_lattice 0 1 using 1
    simp

/-- The values do not vanish. -/
theorem value_ne_zero (r : ℝ) : value r ≠ 0 := fun h => by
  have h1 := value_eq r
  rw [h, Complex.ofReal_zero] at h1
  exact (line_notMem r).2 ((shiftedP_eq_zero_iff (line_notMem r).1).1 h1.symm)

/-- They are analytic. -/
theorem analyticAt_value (r : ℝ) : AnalyticAt ℝ value r := by
  have h1 : AnalyticAt ℝ (fun r : ℝ => shiftedP (Complex.I / 2 + r)) r := by
    refine AnalyticAt.comp (g := shiftedP) (f := fun r : ℝ => Complex.I / 2 + (r : ℂ))
      (analyticAt_shiftedP (line_notMem r).1).restrictScalars ?_
    exact analyticAt_const.add (Complex.ofRealCLM.analyticAt r)
  exact (Complex.reCLM.analyticAt _).comp h1

/-- The derivative of the values. -/
theorem deriv_value (r : ℝ) : ((deriv value r : ℝ) : ℂ) =
    periods.derivWeierstrassP (Complex.I / 2 + r) := by
  have h1 : HasDerivAt (fun r : ℝ => (value r : ℂ)) ((deriv value r : ℝ) : ℂ) r :=
    (analyticAt_value r).differentiableAt.hasDerivAt.ofReal_comp
  have h2 : HasDerivAt shiftedP (periods.derivWeierstrassP (Complex.I / 2 + r))
      (Complex.I / 2 + r) := by
    rw [← deriv_shiftedP]
    exact (analyticAt_shiftedP (line_notMem r).1).differentiableAt.hasDerivAt
  have h3 : HasDerivAt (fun r : ℝ => Complex.I / 2 + (r : ℂ)) 1 r :=
    (hasDerivAt_id r).ofReal_comp.const_add _
  have h4 := h2.comp r h3
  rw [mul_one] at h4
  refine h1.unique (h4.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
  exact value_eq t

/-- A form along a straight loop. -/
theorem formAlong_loop (η : SquareTorus → ℂ) (c v : ℂ) (t : ℝ) :
    formAlong η (loop c v) t = η (proj (c + t * v)) * v := by
  rw [formAlong, velocity_loop]
  rfl

/-- The differential of `u` along a straight loop. -/
theorem formAlong_du (c v : ℂ) (t : ℝ) :
    formAlong curve.du (loop c v) t = logDeriv shiftedP (c + t * v) / 2 * v := by
  rw [formAlong_loop, ← dlog_x]
  rfl

/-- The Bergman kernel. -/
theorem bergman_proj (z w : ℂ) :
    curve.bergman (proj z) (proj w) = periods.weierstrassP (z - w) - constantC := by
  have h1 := periodic_of_proj_eq (f := fun z => periods.weierstrassP (z - lift (proj w)))
    (fun z l => by rw [add_sub_right_comm, periods.weierstrassP_add_coe]) (proj_lift (proj z))
  have h2 := periodic_of_proj_eq (f := fun w => periods.weierstrassP (z - w))
    (fun w l => by rw [sub_add_eq_sub_sub, periods.weierstrassP_sub_coe]) (proj_lift (proj w))
  rw [h2, h1, sub_eq_add_neg]
  rfl

/-- The path from `i / 2` to `i / 2 + p`. -/
def path (p : ℝ) : ℝ → SquareTorus := loop (Complex.I / 2) p

/-- It is smooth. -/
theorem contMDiff_path (p : ℝ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (path p) := by
  have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ proj :=
    isLocalHomeomorph_proj.contMDiff_of_chartedSpaceOfRightInverse proj_lift rfl fun x y h =>
      ⟨fun z => z + (y - x), (contDiff_id.add contDiff_const).contMDiff.contMDiffAt, by simp,
        Eventually.of_forall (exists_translation h)⟩
  exact h.comp (contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contMDiff

/-- It meets the ramification points at its start only. -/
theorem path_mem_ramification {p : ℝ} (hp : 0 < p) (hp' : p < 1 / 2) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : path p t ∈ ramification ↔ t = 0 := by
  have h1 : path p t = proj (Complex.I / 2 + ((p * t : ℝ) : ℂ)) := by
    rw [path, loop]
    congr 1
    push_cast
    ring
  rw [h1, mem_ramification, and_iff_right (line_notMem _).1, and_iff_right (line_notMem _).2,
    line_add_self_mem (mul_nonneg hp.le ht.1) (by nlinarith [ht.1, ht.2]), mul_eq_zero,
    or_iff_right hp.ne']

/-- The function `u` along the path, up to a constant. -/
def potential (p t : ℝ) : ℝ := Real.log (value (p * t) ^ 2) / 4

/-- It is analytic. -/
theorem analyticAt_potential (p t : ℝ) : AnalyticAt ℝ (potential p) t := by
  have h1 : AnalyticAt ℝ (fun t : ℝ => value (p * t) ^ 2) t :=
    (AnalyticAt.comp (g := value) (f := fun t => p * t) (analyticAt_value _) (by fun_prop)).pow 2
  exact (h1.log (sq_pos_of_ne_zero (value_ne_zero _))).div_const

/-- Its derivative is the differential of `u` along the path. -/
theorem formAlong_path (p t : ℝ) :
    formAlong curve.du (path p) t = ((deriv (potential p) t : ℝ) : ℂ) := by
  have h1 : HasDerivAt (fun t : ℝ => value (p * t)) (deriv value (p * t) * p) t := by
    have h2 : HasDerivAt (fun t : ℝ => p * t) p t := by
      simpa using (hasDerivAt_id t).const_mul p
    exact (analyticAt_value (p * t)).differentiableAt.hasDerivAt.comp t h2
  have h2 := ((h1.fun_pow 2).log (pow_ne_zero 2 (value_ne_zero _))).div_const 4
  have h3 := value_ne_zero (p * t)
  have h4 : (value (p * t) : ℂ) ≠ 0 := by exact_mod_cast h3
  rw [show deriv (potential p) t = _ from h2.deriv, path, formAlong_du, logDeriv_apply,
    deriv_shiftedP, show Complex.I / 2 + (t : ℂ) * p = Complex.I / 2 + ((p * t : ℝ) : ℂ) by
      push_cast; ring, ← value_eq, ← deriv_value]
  push_cast
  field_simp
  ring

variable {p : ℝ}

/-- The differential of `u` vanishes at the start of the path only. -/
theorem deriv_potential_ne_zero (hp : 0 < p) (hp' : p < 1 / 2) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    deriv (potential p) t ≠ 0 := fun h => by
  have h1 := formAlong_path p t
  rw [h, path, formAlong_du, show Complex.I / 2 + (t : ℂ) * p = Complex.I / 2 + ((p * t : ℝ) : ℂ) by
    push_cast; ring, Complex.ofReal_zero] at h1
  have h2 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h3 := (div_eq_zero_iff.1 ((mul_eq_zero.1 h1).resolve_right h2)).resolve_right two_ne_zero
  obtain ⟨h4, h5⟩ := line_notMem (p * t)
  have h6 := (line_add_self_mem (mul_pos hp ht.1).le (by nlinarith [ht.1, ht.2])).1
    ((logDeriv_eq_zero_iff h4 h5).1 h3)
  exact (mul_pos hp ht.1).ne' h6

/-- There it vanishes. -/
theorem deriv_potential_zero (p : ℝ) : deriv (potential p) 0 = 0 := by
  have h1 := formAlong_path p 0
  obtain ⟨h4, h5⟩ := line_notMem 0
  have h6 := (logDeriv_eq_zero_iff h4 h5).2 ((line_add_self_mem le_rfl (by norm_num)).2 rfl)
  rw [path, formAlong_du, Complex.ofReal_zero, zero_mul, ← Complex.ofReal_zero, h6, zero_div,
    zero_mul] at h1
  exact_mod_cast h1.symm

/-- It vanishes to first order. -/
theorem deriv_deriv_potential_ne_zero (hp : p ≠ 0) : deriv (deriv (potential p)) 0 ≠ 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ((deriv (potential p) t : ℝ) : ℂ))
      ((deriv (deriv (potential p)) 0 : ℝ) : ℂ) 0 :=
    (analyticAt_potential p 0).deriv.differentiableAt.hasDerivAt.ofReal_comp
  have h2 : proj (Complex.I / 2) ∈ ramification := by
    have h := line_notMem 0
    have h' := (line_add_self_mem le_rfl (by norm_num)).2 rfl
    simp only [Complex.ofReal_zero, add_zero] at h h'
    exact mem_ramification.2 ⟨h.1, h.2, h'⟩
  obtain ⟨-, -, -, -, h3, -, h4⟩ := isDeckInvolution h2
  have h5 : HasDerivAt (fun t : ℝ => Complex.I / 2 + (t : ℂ) * p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (p : ℂ)).const_add (Complex.I / 2)
  have h6 : HasDerivAt (fun w => logDeriv shiftedP w / 2)
      (deriv (fun w => logDeriv shiftedP w / 2) (Complex.I / 2))
        ((fun t : ℝ => Complex.I / 2 + (t : ℂ) * p) 0) := by
    simpa using h3.differentiableAt.hasDerivAt
  have h7 := (h6.comp 0 h5).mul_const (p : ℂ)
  have h8 := h1.unique (h7.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    (formAlong_path p t).symm.trans (formAlong_du _ _ _)))
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  have h9 := mul_ne_zero (mul_ne_zero h4 hp0) hp0
  rw [← h8] at h9
  exact_mod_cast h9

/-- Along the path the function `u` is monotone. -/
theorem exists_sign (hp : 0 < p) (hp' : p < 1 / 2) :
    ∃ k : ℝ, k ^ 2 = 1 ∧ ∀ t ∈ Ioc (0 : ℝ) 1, 0 < deriv (fun t => k * potential p t) t := by
  have hc : Continuous (deriv (potential p)) :=
    continuous_iff_continuousAt.2 fun t => (analyticAt_potential p t).deriv.continuousAt
  have h1 : ∀ t ∈ Ioc (0 : ℝ) 1, 0 < deriv (potential p) 1 * deriv (potential p) t := fun t ht => by
    by_contra h
    have h2 : (0 : ℝ) ∈ uIcc (deriv (potential p) t) (deriv (potential p) 1) := by
      rw [mem_uIcc]
      rcases mul_nonpos_iff.1 (not_lt.1 h) with h | h
      · exact Or.inl ⟨h.2, h.1⟩
      · exact Or.inr ⟨h.1, h.2⟩
    obtain ⟨r, hr, h3⟩ := intermediate_value_uIcc hc.continuousOn h2
    rw [uIcc_of_le ht.2] at hr
    exact deriv_potential_ne_zero hp hp' ⟨ht.1.trans_le hr.1, hr.2⟩ h3
  have h0 := deriv_potential_ne_zero hp hp' (t := 1) ⟨one_pos, le_rfl⟩
  refine ⟨deriv (potential p) 1 / |deriv (potential p) 1|, ?_, fun t ht => ?_⟩
  · rw [div_pow, sq_abs, div_self (pow_ne_zero 2 h0)]
  · rw [deriv_const_mul_field, div_mul_eq_mul_div]
    exact div_pos (h1 t ht) (abs_pos.2 h0)

/-- The square root of the differences of `u` from its value at `i / 2`. -/
def coordinate (p s : ℝ) : ℂ :=
  √(potential p s - potential p 0) + √(potential p 0 - potential p s) * Complex.I

/-- Its square. -/
theorem sqrt_add_sqrt_sq (a : ℝ) : ((√a : ℂ) + √(-a) * Complex.I) ^ 2 = a := by
  rcases le_total 0 a with h | h
  · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.2 h), Complex.ofReal_zero, zero_mul, add_zero]
    exact_mod_cast Real.sq_sqrt h
  · rw [Real.sqrt_eq_zero_of_nonpos h, Complex.ofReal_zero, zero_add, mul_pow, Complex.I_sq]
    have : (√(-a) : ℂ) ^ 2 = (-a : ℝ) := by exact_mod_cast Real.sq_sqrt (neg_nonneg.2 h)
    rw [this]
    push_cast
    ring

/-- The potential is continuous. -/
theorem continuous_potential (p : ℝ) : Continuous (potential p) :=
  continuous_iff_continuousAt.2 fun t => (analyticAt_potential p t).continuousAt

/-- The coordinate is continuous. -/
theorem continuous_coordinate (p : ℝ) : Continuous (coordinate p) := by
  have := continuous_potential p
  unfold coordinate
  fun_prop

/-- Its square is the integral of `du`. -/
theorem coordinate_sq (p s : ℝ) :
    coordinate p s ^ 2 = ∫ t in (0 : ℝ)..s, formAlong curve.du (path p) t := by
  have hc : Continuous (deriv (potential p)) :=
    continuous_iff_continuousAt.2 fun t => (analyticAt_potential p t).deriv.continuousAt
  simp only [formAlong_path]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_deriv_eq_sub
    (fun t _ => (analyticAt_potential p t).differentiableAt) (hc.intervalIntegrable _ _),
    ← sqrt_add_sqrt_sq, neg_sub, coordinate]

/-- The coordinate is to first order a multiple of the parameter. -/
theorem exists_tendsto_coordinate_div (hp : p ≠ 0) :
    ∃ c ≠ 0, Tendsto (fun s : ℝ => coordinate p s / s) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨R, hR, hA⟩ := (analyticAt_potential p 0).exists_eq_sum_add_pow_mul 3
  set q := deriv (deriv (potential p)) 0 / 2 with hq
  have hq0 : q ≠ 0 := div_ne_zero (deriv_deriv_potential_ne_zero hp) two_ne_zero
  have h1 : ∀ s, potential p s - potential p 0 = s ^ 2 * (q + s * R s) := fun s => by
    rw [hA s, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, deriv_potential_zero, Nat.factorial]
    simp [hq]
    ring
  refine ⟨(√q : ℂ) + √(-q) * Complex.I, fun h => ?_, ?_⟩
  · have h2 := sqrt_add_sqrt_sq q
    rw [h, zero_pow two_ne_zero] at h2
    exact hq0 (by exact_mod_cast h2.symm)
  · have h2 : ContinuousAt
        (fun s : ℝ => (√(q + s * R s) : ℂ) + √(-(q + s * R s)) * Complex.I) 0 := by
      have := hR.continuousAt
      fun_prop
    have h3 := h2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [zero_mul, add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [coordinate, h1, ← neg_sub, h1, ← mul_neg, Real.sqrt_mul (sq_nonneg s),
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    push_cast
    field_simp

/-- The translation by `1 / 2` changes the sign of `du`. -/
theorem logDeriv_add_half {z : ℂ} (hz : z ∉ periods.lattice) (hz' : z + 1 / 2 ∉ periods.lattice) :
    logDeriv shiftedP (z + 1 / 2) = -logDeriv shiftedP z := by
  have h0 : shiftedP z ≠ 0 := fun h => hz' ((shiftedP_eq_zero_iff hz).1 h)
  have h0' : shiftedP (z + 1 / 2) ≠ 0 := fun h => hz (by
    convert sub_mem ((shiftedP_eq_zero_iff hz').1 h) one_mem using 1
    ring)
  have h1 : DifferentiableAt ℂ (fun z => shiftedP (z + 1 / 2)) z :=
    ((analyticAt_shiftedP hz').differentiableAt.comp z
      (differentiableAt_id.add_const (1 / 2 : ℂ)) : _)
  have h2 := logDeriv_mul z h0' h0 h1 (analyticAt_shiftedP hz).differentiableAt
  have h3 : (fun z => shiftedP (z + 1 / 2) * shiftedP z) =ᶠ[𝓝 z] fun _ => scale ^ 2 := by
    have h4 : Tendsto (fun z : ℂ => z + 1 / 2) (𝓝 z) (𝓝 (z + 1 / 2)) :=
      Continuous.tendsto (by fun_prop) z
    filter_upwards [periods.isClosed_lattice.isOpen_compl.mem_nhds hz,
      h4 (periods.isClosed_lattice.isOpen_compl.mem_nhds hz')] with w hw hw'
    exact exists_scale.choose_spec.2 w hw hw'
  rw [logDeriv_apply, h3.deriv_eq, deriv_const, zero_div,
    logDeriv_apply (fun z => shiftedP (z + _)), deriv_comp_add_const] at h2
  exact eq_neg_of_add_eq_zero_left h2.symm

/-- The image of a straight loop. -/
theorem translation_comp_loop (c v : ℂ) : translation ∘ loop c v = loop (c + 1 / 2) v :=
  funext fun t => (translation_proj _).trans (by rw [loop, add_right_comm])

/-- The differential of `u` along the image of the path. -/
theorem formAlong_translation (p t : ℝ) : formAlong curve.du (translation ∘ path p) t =
    -((deriv (potential p) t : ℝ) : ℂ) := by
  have h1 : Complex.I / 2 + (t : ℂ) * p = Complex.I / 2 + ((p * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [← formAlong_path, path, translation_comp_loop, formAlong_du, formAlong_du, add_right_comm,
    h1, logDeriv_add_half (line_notMem _).1 (line_notMem _).2]
  ring

/-- A time, moved into `[0, 1]`. -/
def clamp (t : ℝ) : ℝ := min 1 (max 0 t)

/-- On the interval nothing moves. -/
theorem clamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t := by
  rw [clamp, max_eq_right ht.1, min_eq_right ht.2]

/-- It is continuous. -/
theorem continuous_clamp : Continuous clamp := by
  unfold clamp
  fun_prop

/-- The differences are small. -/
theorem abs_clamp_sub (hp : 0 < p) (hp' : p < 1 / 2) (a b : ℝ) :
    |p * (clamp a - clamp b)| < 1 / 2 := by
  have h1 : ∀ t, 0 ≤ clamp t ∧ clamp t ≤ 1 := fun t =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have h2 : |clamp a - clamp b| ≤ 1 := abs_sub_le_iff.2
    ⟨by linarith [(h1 a).2, (h1 b).1], by linarith [(h1 b).2, (h1 a).1]⟩
  rw [abs_mul, abs_of_pos hp]
  nlinarith [abs_nonneg (clamp a - clamp b)]

/-- A small real number is in the lattice only if it is zero. -/
theorem eq_zero_of_mem_lattice {r : ℝ} (hr : |r| < 1) (h : (r : ℂ) ∈ periods.lattice) : r = 0 := by
  obtain ⟨a, b, h⟩ := PeriodPair.mem_lattice.1 h
  have h1 := congrArg Complex.re h
  simp [periods] at h1
  rw [← h1] at hr ⊢
  have h2 : |a| < 1 := by exact_mod_cast hr
  exact_mod_cast Int.abs_lt_one_iff.1 h2

/-- Along a straight path the Bergman kernel is the sum of its double pole and of a continuous
function. -/
theorem exists_bergman_loop (hp : 0 < p) (hp' : p < 1 / 2) :
    ∃ R : ℝ → ℝ → ℂ, Continuous (Function.uncurry R) ∧
      ∀ c : ℂ, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a ≠ b →
        formAlong (fun q => formAlong (curve.bergman q) (loop c p) b) (loop c p) a =
          (1 / (a - b) ^ 2 : ℝ) + R a b := by
  refine ⟨fun a b => (p : ℂ) ^ 2 * (periods.weierstrassPExcept 0
    ((p * (clamp a - clamp b) : ℝ) : ℂ) - constantC), ?_, fun c a ha b hb _ => ?_⟩
  · have hclamp := continuous_clamp
    refine continuous_const.mul (Continuous.sub ?_ continuous_const)
    refine continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
      (g := periods.weierstrassPExcept 0)
      (f := fun x : ℝ × ℝ => ((p * (clamp x.1 - clamp x.2) : ℝ) : ℂ))
      (periods.analyticOnNhd_weierstrassPExcept 0 _ fun h => h.2 ?_).continuousAt (by fun_prop)
    rw [mem_singleton_iff, eq_zero_of_mem_lattice
      ((abs_clamp_sub hp hp' _ _).trans (by norm_num)) h.1, Complex.ofReal_zero]
  · have h1 := periods.weierstrassPExcept_add 0 ((p * (a - b) : ℝ) : ℂ)
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hcast : ((p * (a - b) : ℝ) : ℂ) = p * (a - b) := by push_cast; ring
    simp only [Submodule.coe_zero, sub_zero] at h1
    rw [formAlong_loop, formAlong_loop, bergman_proj,
      show c + a * p - (c + b * p) = ((p * (a - b) : ℝ) : ℂ) by push_cast; ring, ← h1]
    simp only [clamp_of_mem ha, clamp_of_mem hb]
    rw [hcast]
    push_cast
    rw [mul_pow]
    field_simp
    ring

/-- The limit of the factor made of prime forms, times the coordinate. -/
theorem exists_tendsto_coordinate_mul_primeFactor (hp : 0 < p) (hp' : p < 1 / 2) :
    ∃ C ≠ 0, Tendsto (fun s : ℝ => coordinate p s *
      primeFactor curve ![cut s (path p), translation ∘ cut s (path p)]) (𝓝[>] 0) (𝓝 C) := by
  obtain ⟨k, hk, hpos⟩ := exists_sign hp hp'
  have hk0 : (k : ℂ) ≠ 0 := by
    rintro h
    rw [Complex.ofReal_eq_zero.1 h] at hk
    norm_num at hk
  have hkk : ∀ t, k * deriv (fun t => k * potential p t) t = deriv (potential p) t := fun t => by
    rw [deriv_const_mul_field, ← mul_assoc, ← sq, hk, one_mul]
  have hφ : AnalyticOnNhd ℝ (fun t => k * potential p t) (Icc 0 1) := fun t _ =>
    analyticAt_const.mul (analyticAt_potential p t)
  obtain ⟨R, hR, hB⟩ := exists_bergman_loop hp hp'
  let M : ℝ → ℝ → ℂ := fun a b => (p : ℂ) ^ 2 *
    (periods.weierstrassP ((p * (clamp a - clamp b) - 1 / 2 : ℝ) : ℂ) - constantC)
  have hM : Continuous (Function.uncurry M) := by
    have hclamp := continuous_clamp
    refine continuous_const.mul (Continuous.sub ?_ continuous_const)
    refine continuous_iff_continuousAt.2 fun x => ContinuousAt.comp
      (g := periods.weierstrassP)
      (f := fun x : ℝ × ℝ => ((p * (clamp x.1 - clamp x.2) - 1 / 2 : ℝ) : ℂ))
      (periods.analyticOnNhd_weierstrassP _ fun h => ?_).continuousAt (by fun_prop)
    have h1 := abs_lt.1 (abs_clamp_sub hp hp' x.1 x.2)
    have h2 := eq_zero_of_mem_lattice (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) h
    linarith [h1.2]
  have hB' : ∀ c, ∀ a ∈ Ioc (0 : ℝ) 1, ∀ b ∈ Ioc (0 : ℝ) 1, a ≠ b → _ := fun c a ha b hb =>
    hB c a (Ioc_subset_Icc_self ha) b (Ioc_subset_Icc_self hb)
  obtain ⟨C, hC, h1⟩ := exists_tendsto_mul_primeFactor (S := curve) hφ hpos
    (by rw [deriv_const_mul_field, deriv_potential_zero, mul_zero])
    (by
      rw [deriv_const_mul_field', deriv_const_mul_field]
      refine mul_ne_zero (fun h => hk0 (by rw [h, Complex.ofReal_zero])) ?_
      exact deriv_deriv_potential_ne_zero hp.ne')
    hk0 (neg_ne_zero.2 hk0) hR hR hM (γ := path p) (δ := translation ∘ path p)
    (fun t _ => by rw [formAlong_path, ← hkk]; push_cast; rfl)
    (fun t _ => by rw [formAlong_translation, ← hkk]; push_cast; ring)
    (hB' _) (by rw [path, translation_comp_loop]; exact hB' _)
    fun a ha b hb => by
      rw [path, translation_comp_loop, formAlong_loop, formAlong_loop, bergman_proj,
        show Complex.I / 2 + a * p - (Complex.I / 2 + 1 / 2 + b * p) =
          ((p * (a - b) - 1 / 2 : ℝ) : ℂ) by push_cast; ring]
      simp only [M, clamp_of_mem (Ioc_subset_Icc_self ha), clamp_of_mem (Ioc_subset_Icc_self hb)]
      ring
  obtain ⟨c, hc, h2⟩ := exists_tendsto_coordinate_div hp.ne'
  refine ⟨c * C, mul_ne_zero hc hC, (h2.mul h1).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [← mul_assoc, div_mul_cancel₀ _ hs0]
  rfl

end FurtherTheory.TorusRoot

end
