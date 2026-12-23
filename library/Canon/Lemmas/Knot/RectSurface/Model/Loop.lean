/-
The chain of circles on the hyperelliptic model and its coordinates.
-/
import Canon.Lemmas.Knot.RectSurface.Model.Sheet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The chain of circles of the model

Over the segment from `a k` to `a (k + 1)` of the real axis the curve `w ^ 2 = poly g a x` carries
the circle `loop g a k`; it has a complex parameter `ζ`, with inverse `eta g a k = exp (i ζ)` over
the strip about the segment.  The circles make up the spine, the part of the curve over `[-1, 1]`;
two of them meet only if they are neighbours, in the point over their common root.

This file contains lemmas and auxiliary definitions only.
-/

open Set Complex
open scoped ContDiff Real

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {k j : ℕ}

/-- The equation of the model. -/
def equation (g : ℕ) (a : ℕ → ℝ) (q : ℂ × ℂ) : ℂ := q.2 * q.2 - poly g a q.1

/-- The curve of the model. -/
def curve (g : ℕ) (a : ℕ → ℝ) : Set (ℂ × ℂ) := {q | equation g a q = 0}

theorem mem_curve {q : ℂ × ℂ} : q ∈ curve g a ↔ q.2 * q.2 = poly g a q.1 := sub_eq_zero

/-- The middle of the segment number `k`. -/
def mid (a : ℕ → ℝ) (k : ℕ) : ℝ := (a k + a (k + 1)) / 2

/-- The half length of the segment number `k`. -/
def rad (a : ℕ → ℝ) (k : ℕ) : ℝ := (a (k + 1) - a k) / 2

theorem rad_pos (hr : IsRoots g a) (hk : k < 2 * g) : 0 < rad a k :=
  half_pos (sub_pos.2 (hr.lt k.lt_succ_self hk))

theorem ofReal_rad_ne_zero (hr : IsRoots g a) (hk : k < 2 * g) : (rad a k : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (rad_pos hr hk).ne'

/-- The first coordinate along the circle number `k`. -/
def loopX (a : ℕ → ℝ) (k : ℕ) (ζ : ℂ) : ℂ := mid a k - rad a k * cos ζ

/-- The circle over the segment number `k`, with a complex parameter. -/
def loop (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (ζ : ℂ) : ℂ × ℂ :=
  (loopX a k ζ, rad a k * sin ζ * sheet g a k (loopX a k ζ))

/-- The coordinate `exp (i ζ)` about the circle number `k`. -/
def eta (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (q : ℂ × ℂ) : ℂ :=
  (mid a k - q.1) / rad a k + I * q.2 / (rad a k * sheet g a k q.1)

/-- The parameters at which the circle number `k` stays over its strip. -/
def loopDomain (g : ℕ) (a : ℕ → ℝ) (k : ℕ) : Set ℂ := {ζ | loopX a k ζ ∈ domain g a k}

theorem loopX_ofReal (a : ℕ → ℝ) (k : ℕ) (θ : ℝ) :
    loopX a k θ = ((mid a k - rad a k * Real.cos θ : ℝ) : ℂ) := by
  simp [loopX, ofReal_cos]

theorem re_loopX_mem (hr : IsRoots g a) (hk : k < 2 * g) (θ : ℝ) :
    (loopX a k θ).re ∈ Icc (a k) (a (k + 1)) := by
  have h := rad_pos hr hk
  have h1 := Real.neg_one_le_cos θ
  have h2 := Real.cos_le_one θ
  rw [loopX_ofReal, ofReal_re]
  constructor <;> simp only [mid, rad] at * <;> nlinarith

theorem ofReal_mem_loopDomain (hr : IsRoots g a) (hk : k < 2 * g) (θ : ℝ) :
    (θ : ℂ) ∈ loopDomain g a k :=
  mem_domain_of_re hr hk (re_loopX_mem hr hk θ)

theorem isOpen_loopDomain (g : ℕ) (a : ℕ → ℝ) (k : ℕ) : IsOpen (loopDomain g a k) :=
  (isOpen_domain g a k).preimage (by unfold loopX; fun_prop)

theorem loop_mem_curve (hk : k < 2 * g) {ζ : ℂ} (hζ : ζ ∈ loopDomain g a k) :
    loop g a k ζ ∈ curve g a := by
  rw [mem_curve, poly_eq hk]
  have h := sheet_mul_self hk (show loopX a k ζ ∈ domain g a k from hζ)
  have ha : (a k : ℂ) = mid a k - rad a k := by simp only [mid, rad]; push_cast; ring
  have hb : (a (k + 1) : ℂ) = mid a k + rad a k := by simp only [mid, rad]; push_cast; ring
  simp only [loop]
  rw [mul_mul_mul_comm, h, ha, hb]
  have hX : loopX a k ζ = mid a k - rad a k * cos ζ := rfl
  generalize ∏ j ∈ others g k, (loopX a k ζ - a j) = P
  rw [hX]
  linear_combination (-(rad a k : ℂ) ^ 2 * P) *
    Complex.sin_sq_add_cos_sq ζ

theorem eta_loop (hr : IsRoots g a) (hk : k < 2 * g) (ζ : ℂ) :
    eta g a k (loop g a k ζ) = exp (ζ * I) := by
  have hrad := ofReal_rad_ne_zero hr hk
  have hs := sheet_ne_zero g a k (loopX a k ζ)
  simp only [eta, loop]
  rw [exp_mul_I, show loopX a k ζ = mid a k - rad a k * cos ζ from rfl]
  rw [show loopX a k ζ = mid a k - rad a k * cos ζ from rfl] at hs
  field_simp
  ring

/-- Over the strip the coordinate inverts the circle. -/
theorem eta_ne_zero_and_loop_eq (hr : IsRoots g a) (hk : k < 2 * g) {q : ℂ × ℂ}
    (hq : q ∈ curve g a) (hx : q.1 ∈ domain g a k) :
    eta g a k q ≠ 0 ∧ loop g a k (-I * log (eta g a k q)) = q := by
  have hrad := ofReal_rad_ne_zero hr hk
  have hs := sheet_ne_zero g a k q.1
  set c : ℂ := (mid a k - q.1) / rad a k with hc
  set s : ℂ := q.2 / (rad a k * sheet g a k q.1) with hsdef
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h1 : q.2 * q.2 = (q.1 - a k) * (q.1 - a (k + 1)) *
        ∏ j ∈ others g k, (q.1 - a j) := (mem_curve.1 hq).trans (poly_eq hk q.1)
    have h2 := sheet_mul_self hk hx
    have ha : (a k : ℂ) = mid a k - rad a k := by simp only [mid, rad]; push_cast; ring
    have hb : (a (k + 1) : ℂ) = mid a k + rad a k := by simp only [mid, rad]; push_cast; ring
    rw [ha, hb] at h1
    rw [hc, hsdef, div_pow, div_pow, mul_pow,
      div_add_div _ _ (pow_ne_zero 2 hrad) (mul_ne_zero (pow_ne_zero 2 hrad) (pow_ne_zero 2 hs)),
      div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero 2 hrad)
        (mul_ne_zero (pow_ne_zero 2 hrad) (pow_ne_zero 2 hs)))]
    linear_combination (rad a k : ℂ) ^ 2 * h1 +
      (rad a k : ℂ) ^ 2 * ((mid a k - q.1) ^ 2 - (rad a k : ℂ) ^ 2) * h2
  have heta : eta g a k q = c + I * s := by
    rw [eta, hc, hsdef]; ring
  have hmul : (c + I * s) * (c - I * s) = 1 := by
    linear_combination hcs - s ^ 2 * I_mul_I
  have h0 : c + I * s ≠ 0 := fun h => by simp [h] at hmul
  refine ⟨heta ▸ h0, ?_⟩
  set ζ := -I * log (eta g a k q) with hζ
  have he : exp (ζ * I) = c + I * s := by
    rw [hζ, show -I * log (eta g a k q) * I = -(I * I) * log (eta g a k q) by ring, I_mul_I,
      neg_neg, one_mul, exp_log (heta ▸ h0), heta]
  have he' : exp (-ζ * I) = c - I * s := by
    rw [neg_mul, exp_neg, he]
    exact inv_eq_of_mul_eq_one_right hmul
  have hcos : cos ζ = c := by rw [cos, he, he']; ring
  have hsin : sin ζ = s := by
    rw [sin, he, he']
    linear_combination -s * I_mul_I
  have hxx : loopX a k ζ = q.1 := by
    rw [loopX, hcos, hc, mul_div_cancel₀ _ hrad]; ring
  refine Prod.ext hxx ?_
  show rad a k * sin ζ * sheet g a k (loopX a k ζ) = q.2
  rw [hsin, hxx, hsdef]
  field_simp

theorem loop_add_two_pi (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (ζ : ℂ) :
    loop g a k (ζ + 2 * π) = loop g a k ζ := by
  simp [loop, loopX, Complex.cos_add_two_pi, Complex.sin_add_two_pi]

theorem contDiffAt_loop {ζ : ℂ} (hζ : ζ ∈ loopDomain g a k) :
    ContDiffAt ℂ ω (loop g a k) ζ := by
  have h1 : ContDiffAt ℂ ω (loopX a k) ζ := by
    unfold loopX
    exact contDiffAt_const.sub (contDiffAt_const.mul Complex.contDiff_cos.contDiffAt)
  exact h1.prodMk ((contDiffAt_const.mul Complex.contDiff_sin.contDiffAt).mul
    ((contDiffAt_sheet hζ).comp ζ h1))

theorem deriv_fst_loop {ζ : ℂ} (hζ : ζ ∈ loopDomain g a k) :
    (deriv (loop g a k) ζ).1 = rad a k * sin ζ := by
  have h : HasDerivAt (fun z => (loop g a k z).1) (deriv (loop g a k) ζ).1 ζ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt ζ
      ((contDiffAt_loop hζ).differentiableAt (by simp)).hasDerivAt
  have h' : HasDerivAt (loopX a k) (-(rad a k * -sin ζ)) ζ :=
    ((hasDerivAt_cos ζ).const_mul (rad a k : ℂ)).const_sub (mid a k : ℂ)
  rw [mul_neg, neg_neg] at h'
  exact h.unique h'

theorem deriv_snd_loop_of_sin_eq_zero {ζ : ℂ} (hζ : ζ ∈ loopDomain g a k) (h0 : sin ζ = 0) :
    (deriv (loop g a k) ζ).2 = rad a k * cos ζ * sheet g a k (loopX a k ζ) := by
  have h : HasDerivAt (fun z => (loop g a k z).2) (deriv (loop g a k) ζ).2 ζ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt ζ
      ((contDiffAt_loop hζ).differentiableAt (by simp)).hasDerivAt
  have h1 : DifferentiableAt ℂ (fun z => sheet g a k (loopX a k z)) ζ :=
    ((contDiffAt_sheet hζ).differentiableAt (by simp)).comp ζ
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_cos))
  have h' := ((hasDerivAt_sin ζ).const_mul (rad a k : ℂ)).mul h1.hasDerivAt
  rw [h.unique h', h0]
  ring

theorem deriv_loop_ne_zero (hr : IsRoots g a) (hk : k < 2 * g) {ζ : ℂ}
    (hζ : ζ ∈ loopDomain g a k) : deriv (loop g a k) ζ ≠ 0 := by
  intro h
  have h1 : rad a k * sin ζ = 0 := by rw [← deriv_fst_loop hζ, h]; rfl
  have h0 : sin ζ = 0 := (mul_eq_zero.1 h1).resolve_left (ofReal_rad_ne_zero hr hk)
  have h2 : rad a k * cos ζ * sheet g a k (loopX a k ζ) = 0 := by
    rw [← deriv_snd_loop_of_sin_eq_zero hζ h0, h]; rfl
  have hc : cos ζ = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right
    (sheet_ne_zero g a k _))).resolve_left (ofReal_rad_ne_zero hr hk)
  simpa [h0, hc] using Complex.sin_sq_add_cos_sq ζ

/-! ### The spine -/

/-- The spine: the part of the curve over the segment `[-1, 1]`. -/
def spine (g : ℕ) (a : ℕ → ℝ) : Set (ℂ × ℂ) :=
  {q ∈ curve g a | q.1.im = 0 ∧ q.1.re ∈ Icc (-1 : ℝ) 1}

theorem loop_mem_spine (hr : IsRoots g a) (hk : k < 2 * g) (θ : ℝ) :
    loop g a k θ ∈ spine g a := by
  refine ⟨loop_mem_curve hk (ofReal_mem_loopDomain hr hk θ), ?_, ?_⟩
  · show (loopX a k θ).im = 0
    rw [loopX_ofReal, ofReal_im]
  · have h := re_loopX_mem hr hk θ
    exact ⟨(hr.mem_Icc (by omega)).1.trans h.1, h.2.trans (hr.mem_Icc (by omega)).2⟩

theorem exists_segment (hr : IsRoots g a) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ k < 2 * g, x ∈ Icc (a k) (a (k + 1)) := by
  have hg := hr.genus_pos
  classical
  have hex : ∃ k, x ≤ a (k + 1) := ⟨2 * g - 1, by
    rw [show 2 * g - 1 + 1 = 2 * g by omega, hr.right]; exact hx.2⟩
  have hle : Nat.find hex ≤ 2 * g - 1 := Nat.find_le (by
    rw [show 2 * g - 1 + 1 = 2 * g by omega, hr.right]; exact hx.2)
  refine ⟨Nat.find hex, by omega, ?_, Nat.find_spec hex⟩
  by_contra h
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0, hr.left] at h
    exact h hx.1
  · refine Nat.find_min hex (m := Nat.find hex - 1) (by omega) ?_
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]
    exact (not_le.1 h).le

/-- Over a segment the curve is its circle. -/
theorem exists_loop_eq_of_re (hr : IsRoots g a) (hk : k < 2 * g) {q : ℂ × ℂ}
    (hq : q ∈ curve g a) (him : q.1.im = 0) (hre : q.1.re ∈ Icc (a k) (a (k + 1))) :
    ∃ θ : ℝ, loop g a k θ = q := by
  have hrad := rad_pos hr hk
  have hrad' := ofReal_rad_ne_zero hr hk
  set c : ℝ := (mid a k - q.1.re) / rad a k with hc
  have hc1 : -1 ≤ c ∧ c ≤ 1 := by
    rw [hc, le_div_iff₀ hrad, div_le_iff₀ hrad]
    simp only [mid, rad]
    constructor <;> linarith [hre.1, hre.2]
  have hx : loopX a k (Real.arccos c) = q.1 := by
    rw [loopX_ofReal, Real.cos_arccos hc1.1 hc1.2, hc, mul_div_cancel₀ _ hrad.ne',
      sub_sub_cancel]
    exact Complex.ext (ofReal_re _) (by rw [ofReal_im, him])
  have hmem := loop_mem_curve hk (ofReal_mem_loopDomain hr hk (Real.arccos c))
  rw [mem_curve] at hmem hq
  have hsq : q.2 * q.2 = (loop g a k (Real.arccos c)).2 * (loop g a k (Real.arccos c)).2 := by
    rw [hmem, hq]
    exact congrArg _ hx.symm
  rcases mul_self_eq_mul_self_iff.1 hsq with h | h
  · exact ⟨Real.arccos c, Prod.ext hx h.symm⟩
  · refine ⟨-Real.arccos c, Prod.ext ?_ ?_⟩
    · simpa [loop, loopX] using hx
    · rw [h]
      simp [loop, loopX]

theorem exists_loop_eq (hr : IsRoots g a) {q : ℂ × ℂ} (hq : q ∈ spine g a) :
    ∃ k < 2 * g, ∃ θ : ℝ, loop g a k θ = q := by
  obtain ⟨k, hk, hx⟩ := exists_segment hr hq.2.2
  exact ⟨k, hk, exists_loop_eq_of_re hr hk hq.1 hq.2.1 hx⟩

theorem isCompact_spine (hr : IsRoots g a) : IsCompact (spine g a) := by
  have h : spine g a = ⋃ k ∈ Finset.range (2 * g),
      (fun θ : ℝ => loop g a k θ) '' Icc 0 (2 * π) := by
    ext q
    simp only [mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · intro hq
      obtain ⟨k, hk, θ, rfl⟩ := exists_loop_eq hr hq
      have hper : Function.Periodic (fun θ : ℝ => loop g a k θ) (2 * π) := fun θ => by
        push_cast
        exact loop_add_two_pi g a k θ
      obtain ⟨θ', hθ', he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos θ
      exact ⟨k, hk, θ', Ico_subset_Icc_self hθ', he.symm⟩
    · rintro ⟨k, hk, θ, -, rfl⟩
      exact loop_mem_spine hr hk θ
  rw [h]
  refine Finset.isCompact_biUnion _ fun k hk => isCompact_Icc.image ?_
  rw [continuous_iff_continuousAt]
  intro θ
  exact (contDiffAt_loop (ofReal_mem_loopDomain hr (Finset.mem_range.1 hk) θ)).continuousAt.comp
    continuous_ofReal.continuousAt

theorem exp_mul_I_eq {θ φ : ℝ} (h : exp (θ * I) = exp (φ * I)) :
    ∃ m : ℤ, θ = φ + m * (2 * π) := by
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
  exact ⟨m, by simpa using congrArg Complex.im hm⟩

theorem loop_eq_loop_self (hr : IsRoots g a) (hk : k < 2 * g) {θ φ : ℝ}
    (h : loop g a k θ = loop g a k φ) : ∃ m : ℤ, θ = φ + m * (2 * π) := by
  have := congrArg (eta g a k) h
  rw [eta_loop hr hk, eta_loop hr hk] at this
  exact exp_mul_I_eq this

/-- Two circles meet only if they are neighbours, over the root they share. -/
theorem loop_eq_loop_of_lt (hr : IsRoots g a) (hkj : k < j) (hj : j < 2 * g) {θ φ : ℝ}
    (h : loop g a k θ = loop g a j φ) :
    j = k + 1 ∧ loop g a k θ = (((a (k + 1) : ℝ) : ℂ), 0) ∧
      (∃ m : ℤ, θ = π + m * (2 * π)) ∧ ∃ m : ℤ, φ = m * (2 * π) := by
  have hk : k < 2 * g := hkj.trans hj
  have hx : (loopX a k θ).re = (loopX a j φ).re := congrArg (fun q : ℂ × ℂ => q.1.re) h
  have h1 := (re_loopX_mem hr hk θ).2
  have h2 := (re_loopX_mem hr hj φ).1
  have h3 : a (k + 1) ≤ a j := hr.le hkj (by omega)
  have e1 : (loopX a k θ).re = a (k + 1) := by linarith
  have e2 : (loopX a j φ).re = a j := by linarith
  have hjk : j = k + 1 := hr.eq_of_eq (by omega) (by omega) (by linarith)
  rw [loopX_ofReal, ofReal_re] at e1 e2
  have hrk := rad_pos hr hk
  have hrj := rad_pos hr hj
  have c1 : Real.cos θ = -1 := by simp only [mid, rad] at e1 hrk; nlinarith
  have c2 : Real.cos φ = 1 := by simp only [mid, rad] at e2 hrj; nlinarith
  obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.1 c1
  obtain ⟨m', hm'⟩ := (Real.cos_eq_one_iff φ).1 c2
  refine ⟨hjk, ?_, ⟨m, by linarith⟩, ⟨m', hm'.symm⟩⟩
  have hs : Real.sin θ = 0 := Real.sin_eq_zero_iff_cos_eq.2 (Or.inr c1)
  refine Prod.ext ?_ ?_
  · show loopX a k θ = _
    rw [loopX_ofReal, e1]
  · show rad a k * sin (θ : ℂ) * _ = 0
    rw [← ofReal_sin, hs]
    simp

/-! ### Tangent lines -/

theorem hasFDerivAt_equation (g : ℕ) (a : ℕ → ℝ) (q : ℂ × ℂ) :
    HasFDerivAt (equation g a) ((2 * q.2) • ContinuousLinearMap.snd ℂ ℂ ℂ -
      deriv (poly g a) q.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) q := by
  have hp : DifferentiableAt ℂ (poly g a) q.1 := by
    unfold poly
    fun_prop
  have h1 : HasFDerivAt (fun r : ℂ × ℂ => poly g a r.1)
      (deriv (poly g a) q.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) q := by
    refine (hp.hasFDerivAt.comp q hasFDerivAt_fst).congr_fderiv ?_
    ext <;> simp
  have h2 : HasFDerivAt (fun r : ℂ × ℂ => r.2 * r.2)
      ((2 * q.2) • ContinuousLinearMap.snd ℂ ℂ ℂ) q := by
    refine (hasFDerivAt_snd.mul hasFDerivAt_snd).congr_fderiv ?_
    rw [two_mul]
    exact (add_smul q.2 q.2 _).symm
  exact h2.sub h1

theorem contDiff_equation (g : ℕ) (a : ℕ → ℝ) : ContDiff ℝ ∞ (equation g a) := by
  have h : ContDiff ℂ ∞ (equation g a) := by
    unfold equation poly
    fun_prop
  exact h.restrict_scalars ℝ

theorem fderiv_real_equation (g : ℕ) (a : ℕ → ℝ) (q v : ℂ × ℂ) :
    fderiv ℝ (equation g a) q v = 2 * q.2 * v.2 - deriv (poly g a) q.1 * v.1 := by
  rw [((hasFDerivAt_equation g a q).restrictScalars ℝ).fderiv]
  simp

/-- The roots are simple. -/
theorem deriv_poly_ne_zero (hr : IsRoots g a) {x : ℂ} (hx : poly g a x = 0) :
    deriv (poly g a) x ≠ 0 := by
  obtain ⟨j, hj, hxj⟩ := Finset.prod_eq_zero_iff.1 hx
  have hxj' : x = a j := sub_eq_zero.1 hxj
  have hd : deriv (poly g a) x = ∏ i ∈ (Finset.range (2 * g + 1)).erase j, (x - a i) := by
    unfold poly
    rw [show (fun y : ℂ => ∏ i ∈ Finset.range (2 * g + 1), (y - (a i : ℂ))) =
        fun y : ℂ => (y - (a j : ℂ)) *
          ∏ i ∈ (Finset.range (2 * g + 1)).erase j, (y - (a i : ℂ)) from
      funext fun y => (Finset.mul_prod_erase _ _ hj).symm]
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), deriv_sub_const, deriv_id'', one_mul, hxj,
      zero_mul, add_zero]
  rw [hd, Finset.prod_ne_zero_iff]
  intro i hi
  obtain ⟨hij, hi⟩ := Finset.mem_erase.1 hi
  rw [hxj', sub_ne_zero, Ne, ofReal_inj]
  simp only [Finset.mem_range] at hi hj
  exact fun h => hij (hr.eq_of_eq (by omega) (by omega) h.symm)

theorem surjective_fderiv_equation (hr : IsRoots g a) {q : ℂ × ℂ} (hq : q ∈ curve g a) :
    Function.Surjective (fderiv ℝ (equation g a) q) := by
  intro y
  by_cases hw : q.2 = 0
  · have hd := deriv_poly_ne_zero hr (x := q.1) (by rw [← mem_curve.1 hq, hw, mul_zero])
    refine ⟨(-y / deriv (poly g a) q.1, 0), ?_⟩
    rw [fderiv_real_equation]
    field_simp
    ring
  · refine ⟨(0, y / (2 * q.2)), ?_⟩
    rw [fderiv_real_equation]
    field_simp
    ring

/-- The tangent plane of the curve at a point of a circle is the line of its velocity. -/
theorem exists_smul_deriv_loop (hr : IsRoots g a) (hk : k < 2 * g) {ζ : ℂ}
    (hζ : ζ ∈ loopDomain g a k) {v : ℂ × ℂ}
    (hv : fderiv ℝ (equation g a) (loop g a k ζ) v = 0) :
    ∃ c : ℂ, v = c • deriv (loop g a k) ζ := by
  set q := loop g a k ζ with hqdef
  set d := deriv (loop g a k) ζ with hddef
  have hq : q ∈ curve g a := loop_mem_curve hk hζ
  have hd : fderiv ℝ (equation g a) q d = 0 := by
    have h1 := ((contDiffAt_loop hζ).differentiableAt (by simp)).hasDerivAt
    have h2 := (hasFDerivAt_equation g a q).comp_hasDerivAt ζ h1
    have h3 : HasDerivAt (equation g a ∘ loop g a k) 0 ζ := by
      refine (hasDerivAt_const ζ (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_loopDomain g a k).mem_nhds hζ] with z hz
      exact loop_mem_curve hk hz
    rw [fderiv_real_equation]
    simpa using h2.unique h3
  rw [fderiv_real_equation] at hv hd
  have hne := deriv_loop_ne_zero hr hk hζ
  by_cases hw : q.2 = 0
  · have hp := deriv_poly_ne_zero hr (x := q.1) (by rw [← mem_curve.1 hq, hw, mul_zero])
    simp only [hw, mul_zero, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero, hp, false_or] at hv hd
    have hd2 : d.2 ≠ 0 := fun h => hne (Prod.ext hd h)
    exact ⟨v.2 / d.2, Prod.ext (by simp [hv, hd]) (by simp [div_mul_cancel₀ _ hd2])⟩
  · have hd1 : d.1 ≠ 0 := fun h => by
      rw [h, mul_zero, sub_zero] at hd
      exact hne (Prod.ext h ((mul_eq_zero.1 hd).resolve_left (mul_ne_zero two_ne_zero hw)))
    refine ⟨v.1 / d.1, Prod.ext (by simp [div_mul_cancel₀ _ hd1]) ?_⟩
    rw [Prod.smul_snd, smul_eq_mul, eq_comm, div_mul_eq_mul_div, div_eq_iff hd1]
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hw)
    linear_combination v.1 * hd - d.1 * hv

end Knot.SpineModel

end
