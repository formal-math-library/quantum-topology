/-
The Milnor fibration of the trefoil.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The Milnor fibration of `z ^ 2 + w ^ 3`

The weighted circle action multiplies `z ^ 2 + w ^ 3` by a unit complex number and preserves
`|z| ^ 2 + |w| ^ 2`.  So on the unit sphere of `ℂ²`, off the zero set, each closed side where the
imaginary part has one sign is the page over the positive reals times an interval, and the two
product structures differ by a sixth of a turn.  Weighted radial scaling carries the affine curve
`z ^ 2 + w ^ 3 = 1` onto the page.

## Main definitions

* `Greene.Milnor.value`, `Greene.Milnor.rot`: the polynomial and the weighted circle action.
* `Greene.Milnor.upperHomeomorph`, `Greene.Milnor.lowerHomeomorph`: the two product structures.
* `Greene.Milnor.curveHomeomorph`: the affine curve is the page.

## Main results

* `Greene.Milnor.rot_pi_div_three`: on the page the monodromy is `(z, w) ↦ (-z, e^{2πi/3} w)`.
-/

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace Greene.Milnor

/-- The polynomial `z ^ 2 + w ^ 3`. -/
def value (p : ℂ × ℂ) : ℂ :=
  p.1 ^ 2 + p.2 ^ 3

/-- The sum `|z| ^ 2 + |w| ^ 2`. -/
def radiusSq (p : ℂ × ℂ) : ℝ :=
  normSq p.1 + normSq p.2

/-- The weighted rotation, which turns the value by `6 t`. -/
def rot (t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (exp (3 * t * I) * p.1, exp (2 * t * I) * p.2)

/-- The page: the points of the unit sphere with positive real value. -/
def page : Set (ℂ × ℂ) :=
  {p | radiusSq p = 1 ∧ (value p).im = 0 ∧ 0 < (value p).re}

/-- The points of the unit sphere off the binding whose value has nonnegative imaginary part. -/
def upperSide : Set (ℂ × ℂ) :=
  {p | radiusSq p = 1 ∧ value p ≠ 0 ∧ 0 ≤ (value p).im}

/-- The points of the unit sphere off the binding whose value has nonpositive imaginary part. -/
def lowerSide : Set (ℂ × ℂ) :=
  {p | radiusSq p = 1 ∧ value p ≠ 0 ∧ (value p).im ≤ 0}

/-- The affine curve `z ^ 2 + w ^ 3 = 1`. -/
def curve : Set (ℂ × ℂ) :=
  {p | value p = 1}

@[continuity, fun_prop]
theorem continuous_value : Continuous value := by
  unfold value; fun_prop

@[continuity, fun_prop]
theorem continuous_radiusSq : Continuous radiusSq := by
  unfold radiusSq; fun_prop

theorem continuous_rot : Continuous fun x : ℝ × (ℂ × ℂ) => rot x.1 x.2 := by
  unfold rot; fun_prop

theorem value_rot (t : ℝ) (p : ℂ × ℂ) : value (rot t p) = exp (6 * t * I) * value p := by
  simp only [value, rot, mul_pow, ← exp_nat_mul]
  push_cast
  ring_nf

theorem radiusSq_rot (t : ℝ) (p : ℂ × ℂ) : radiusSq (rot t p) = radiusSq p := by
  have h : ∀ c : ℝ, normSq (exp (c * I)) = 1 := fun c => by
    rw [← Complex.sq_norm, norm_exp_ofReal_mul_I, one_pow]
  have h3 := h (3 * t)
  have h2 := h (2 * t)
  push_cast at h3 h2
  simp [radiusSq, rot, h3, h2]

theorem rot_zero (p : ℂ × ℂ) : rot 0 p = p := by
  simp [rot]

theorem rot_add (s t : ℝ) (p : ℂ × ℂ) : rot (s + t) p = rot s (rot t p) := by
  simp only [rot, ← mul_assoc, ← exp_add]
  push_cast
  ring_nf

theorem rot_pi_div_three (p : ℂ × ℂ) :
    rot (π / 3) p = (-p.1, exp (2 * π * I / 3) * p.2) := by
  have h1 : (3 : ℂ) * ((π / 3 : ℝ) : ℂ) * I = π * I := by push_cast; ring
  have h2 : (2 : ℂ) * ((π / 3 : ℝ) : ℂ) * I = 2 * π * I / 3 := by push_cast; ring
  simp only [rot, h1, h2, exp_pi_mul_I, neg_one_mul]

theorem ne_zero_of_mem_page {p : ℂ × ℂ} (hp : p ∈ page) : value p ≠ 0 := fun h => by
  simpa [h] using hp.2.2

theorem value_eq_norm_of_mem_page {p : ℂ × ℂ} (hp : p ∈ page) : value p = (‖value p‖ : ℂ) := by
  have h : value p = ((value p).re : ℂ) := Complex.ext (by simp) (by simp [hp.2.1])
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.2.2]

/-- Turning a point back by a sixth of the argument of its value gives a point of the page. -/
theorem rot_neg_arg_mem_page {p : ℂ × ℂ} (hp : radiusSq p = 1) (h0 : value p ≠ 0) :
    rot (-(arg (value p)) / 6) p ∈ page := by
  have hv : value (rot (-(arg (value p)) / 6) p) = (‖value p‖ : ℂ) := by
    rw [value_rot]
    conv_lhs => arg 2; rw [← norm_mul_exp_arg_mul_I (value p)]
    rw [mul_left_comm, ← exp_add]
    push_cast
    ring_nf
    simp
  exact ⟨(radiusSq_rot _ _).trans hp, by simp [hv], by simp [hv, h0]⟩

theorem arg_value_rot {p : ℂ × ℂ} (hp : p ∈ page) {θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) :
    arg (value (rot (θ / 6) p)) = θ := by
  have hv : value (rot (θ / 6) p) = (‖value p‖ : ℂ) * exp (θ * I) := by
    rw [value_rot, ← value_eq_norm_of_mem_page hp, mul_comm]
    push_cast
    ring_nf
  rw [hv, arg_real_mul _ (norm_pos_iff.2 (ne_zero_of_mem_page hp)),
    arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith

/-- The argument is continuous on the closed upper half plane without zero. -/
theorem continuousOn_arg_upper : ContinuousOn arg {z : ℂ | 0 ≤ z.im ∧ z ≠ 0} := by
  intro z hz
  by_cases hs : z ∈ slitPlane
  · exact (continuousAt_arg hs).continuousWithinAt
  · have hre : z.re < 0 ∧ z.im = 0 := by
      rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      exact ⟨lt_of_le_of_ne hs.1 fun h => hz.2 (Complex.ext h hs.2), hs.2⟩
    exact (continuousWithinAt_arg_of_re_neg_of_im_zero hre.1 hre.2).mono fun w hw => hw.1

/-- The upper side off the binding is the page times `[0, π]`. -/
def upperHomeomorph : upperSide ≃ₜ page × Icc (0 : ℝ) π where
  toFun p := (⟨rot (-(arg (value p.1)) / 6) p.1, rot_neg_arg_mem_page p.2.1 p.2.2.1⟩,
    ⟨arg (value p.1), arg_nonneg_iff.2 p.2.2.2, arg_le_pi _⟩)
  invFun x := ⟨rot (x.2.1 / 6) x.1.1, (radiusSq_rot _ _).trans x.1.2.1,
    by rw [value_rot]; exact mul_ne_zero (exp_ne_zero _) (ne_zero_of_mem_page x.1.2),
    by rw [← arg_nonneg_iff, arg_value_rot x.1.2 (by linarith [Real.pi_pos, x.2.2.1]) x.2.2.2]
       exact x.2.2.1⟩
  left_inv p := Subtype.ext <| by
    show rot (_ / 6) (rot (-_ / 6) p.1) = p.1
    rw [← rot_add, neg_div, add_neg_cancel, rot_zero]
  right_inv x := by
    have h := arg_value_rot x.1.2 (by linarith [Real.pi_pos, x.2.2.1]) x.2.2.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext h)
    show rot (-arg (value (rot (x.2.1 / 6) x.1.1)) / 6) (rot (x.2.1 / 6) x.1.1) = x.1.1
    rw [h, ← rot_add, neg_div, neg_add_cancel, rot_zero]
  continuous_toFun := by
    have ha : Continuous fun p : upperSide => arg (value p.1) :=
      continuousOn_arg_upper.comp_continuous (by fun_prop) fun p => ⟨p.2.2.2, p.2.2.1⟩
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ha _)
    exact continuous_rot.comp ((ha.neg.div_const 6).prodMk continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk
    (continuous_rot.comp (Continuous.prodMk (by fun_prop) (by fun_prop))) _

/-- Half a turn exchanges the two sides. -/
def sideHomeomorph : upperSide ≃ₜ lowerSide where
  toFun p := ⟨rot (π / 6) p.1, (radiusSq_rot _ _).trans p.2.1,
    by rw [value_rot]; exact mul_ne_zero (exp_ne_zero _) p.2.2.1,
    by rw [value_rot, show (6 : ℂ) * ((π / 6 : ℝ) : ℂ) * I = π * I by push_cast; ring,
        exp_pi_mul_I]
       simpa using p.2.2.2⟩
  invFun p := ⟨rot (-(π / 6)) p.1, (radiusSq_rot _ _).trans p.2.1,
    by rw [value_rot]; exact mul_ne_zero (exp_ne_zero _) p.2.2.1,
    by rw [value_rot, show (6 : ℂ) * ((-(π / 6) : ℝ) : ℂ) * I = -(π * I) by push_cast; ring,
        exp_neg, exp_pi_mul_I]
       simpa using p.2.2.2⟩
  left_inv p := Subtype.ext <| by
    show rot _ (rot _ p.1) = p.1
    rw [← rot_add, neg_add_cancel, rot_zero]
  right_inv p := Subtype.ext <| by
    show rot _ (rot _ p.1) = p.1
    rw [← rot_add, add_neg_cancel, rot_zero]
  continuous_toFun := Continuous.subtype_mk
    (continuous_rot.comp (continuous_const.prodMk continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_rot.comp (continuous_const.prodMk continuous_subtype_val)) _

/-- The lower side off the binding is the page times `[0, π]`, by half a turn from the upper
side. -/
def lowerHomeomorph : lowerSide ≃ₜ page × Icc (0 : ℝ) π :=
  sideHomeomorph.symm.trans upperHomeomorph

/-- Weighted scaling by `s`. -/
def scale (s : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  ((s : ℂ) ^ 3 * p.1, (s : ℂ) ^ 2 * p.2)

theorem value_scale (s : ℝ) (p : ℂ × ℂ) : value (scale s p) = (s : ℂ) ^ 6 * value p := by
  simp only [value, scale]; ring

theorem radiusSq_scale (s : ℝ) (p : ℂ × ℂ) :
    radiusSq (scale s p) = s ^ 6 * normSq p.1 + s ^ 4 * normSq p.2 := by
  simp only [radiusSq, scale, map_mul, map_pow, normSq_ofReal]; ring

theorem scale_mul (s t : ℝ) (p : ℂ × ℂ) : scale (s * t) p = scale s (scale t p) := by
  simp [scale, mul_pow, mul_assoc]

theorem scale_one (p : ℂ × ℂ) : scale 1 p = p := by
  simp [scale]

theorem strictMonoOn_radiusSq_scale {p : ℂ × ℂ} (hp : p ≠ 0) :
    StrictMonoOn (fun s => radiusSq (scale s p)) (Ici 0) := by
  intro s hs t ht hst
  simp only [radiusSq_scale]
  have h6 : s ^ 6 < t ^ 6 := pow_lt_pow_left₀ hst hs (by norm_num)
  have h4 : s ^ 4 < t ^ 4 := pow_lt_pow_left₀ hst hs (by norm_num)
  rcases (normSq_nonneg p.1).eq_or_lt' with h | h
  · have h2 : 0 < normSq p.2 := normSq_pos.2 fun h' => hp (Prod.ext (normSq_eq_zero.1 h) h')
    exact add_lt_add_of_le_of_lt (by simp [h]) (mul_lt_mul_of_pos_right h4 h2)
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right h6 h)
      (mul_le_mul_of_nonneg_right h4.le (normSq_nonneg _))

theorem exists_radiusSq_scale_eq_one {p : ℂ × ℂ} (hp : p ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ radiusSq (scale s p) = 1 := by
  set N := radiusSq p with hN
  have hN0 : 0 < N := by
    rcases (normSq_nonneg p.1).eq_or_lt' with h | h
    · have h2 : 0 < normSq p.2 := normSq_pos.2 fun h' => hp (Prod.ext (normSq_eq_zero.1 h) h')
      simp [hN, radiusSq, h, h2]
    · exact add_pos_of_pos_of_nonneg h (normSq_nonneg _)
  set b := 1 + N⁻¹
  have hb : (1 : ℝ) ≤ b := le_add_of_nonneg_right (inv_nonneg.2 hN0.le)
  have h1 : 1 ≤ radiusSq (scale b p) := by
    rw [radiusSq_scale]
    have e6 : b ≤ b ^ 6 := le_self_pow₀ hb (by norm_num)
    have e4 : b ≤ b ^ 4 := le_self_pow₀ hb (by norm_num)
    have : 1 ≤ b * N := by simp [b, add_mul, hN0.ne', hN0.le]
    have a1 := mul_le_mul_of_nonneg_right e6 (normSq_nonneg p.1)
    have a2 := mul_le_mul_of_nonneg_right e4 (normSq_nonneg p.2)
    simp only [hN, radiusSq, mul_add] at this
    linarith
  obtain ⟨s, hs, hse⟩ := intermediate_value_Icc (zero_le_one.trans hb)
    (f := fun s => radiusSq (scale s p)) (by simp only [radiusSq_scale]; fun_prop)
    (show (1 : ℝ) ∈ Icc _ _ from ⟨by simp [radiusSq_scale], h1⟩)
  exact ⟨s, hs.1.lt_of_ne fun h => by simp [← h, radiusSq_scale] at hse, hse⟩

/-- The factor that carries a nonzero point to the unit sphere. -/
def factor (p : {p : ℂ × ℂ // p ≠ 0}) : ℝ :=
  (exists_radiusSq_scale_eq_one p.2).choose

theorem factor_pos (p : {p : ℂ × ℂ // p ≠ 0}) : 0 < factor p :=
  (exists_radiusSq_scale_eq_one p.2).choose_spec.1

theorem radiusSq_scale_factor (p : {p : ℂ × ℂ // p ≠ 0}) :
    radiusSq (scale (factor p) p.1) = 1 :=
  (exists_radiusSq_scale_eq_one p.2).choose_spec.2

theorem factor_eq {p : {p : ℂ × ℂ // p ≠ 0}} {s : ℝ} (hs : 0 ≤ s)
    (h : radiusSq (scale s p.1) = 1) : factor p = s :=
  (strictMonoOn_radiusSq_scale p.2).injOn (factor_pos p).le hs
    ((radiusSq_scale_factor p).trans h.symm)

theorem continuous_factor : Continuous factor := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hc : ∀ a : ℝ, Continuous fun q : {p : ℂ × ℂ // p ≠ 0} => radiusSq (scale a q.1) :=
    fun a => by simp only [radiusSq_scale]; fun_prop
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rcases lt_or_ge a 0 with h | h
    · exact Eventually.of_forall fun q => h.trans (factor_pos q)
    have := strictMonoOn_radiusSq_scale p.2 h (factor_pos p).le ha
    simp only [radiusSq_scale_factor p] at this
    filter_upwards [(hc a).continuousAt.eventually_lt continuousAt_const this] with q hq
    by_contra hle
    have := (strictMonoOn_radiusSq_scale q.2).monotoneOn (factor_pos q).le h (not_lt.1 hle)
    simp only [radiusSq_scale_factor q] at this
    exact absurd hq (not_lt.2 this)
  · have h : 0 ≤ a := (factor_pos p).le.trans ha.le
    have := strictMonoOn_radiusSq_scale p.2 (factor_pos p).le h ha
    simp only [radiusSq_scale_factor p] at this
    filter_upwards [continuousAt_const.eventually_lt (hc a).continuousAt this] with q hq
    by_contra hle
    have := (strictMonoOn_radiusSq_scale q.2).monotoneOn h (factor_pos q).le (not_lt.1 hle)
    simp only [radiusSq_scale_factor q] at this
    exact absurd hq (not_lt.2 this)

theorem ne_zero_of_mem_curve {p : ℂ × ℂ} (hp : p ∈ curve) : p ≠ 0 := fun h => by
  simp [curve, value, h] at hp

theorem scale_mem_page {p : ℂ × ℂ} (hp : p ∈ curve) {s : ℝ} (hs : 0 < s)
    (h : radiusSq (scale s p) = 1) : scale s p ∈ page := by
  have hv : value (scale s p) = ((s ^ 6 : ℝ) : ℂ) := by
    rw [value_scale, hp, mul_one]; push_cast; rfl
  exact ⟨h, by rw [hv, ofReal_im], by rw [hv, ofReal_re]; positivity⟩

theorem scale_rpow_mem_curve {p : ℂ × ℂ} (hp : p ∈ page) :
    scale (‖value p‖ ^ (-(6 : ℝ)⁻¹)) p ∈ curve := by
  have h0 : 0 < ‖value p‖ := norm_pos_iff.2 (ne_zero_of_mem_page hp)
  show value _ = 1
  rw [value_scale]
  conv_lhs => arg 2; rw [value_eq_norm_of_mem_page hp]
  rw [← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
  norm_num [Real.rpow_neg_one, h0.ne']

/-- The affine curve is the page, by weighted radial scaling. -/
def curveHomeomorph : curve ≃ₜ page where
  toFun p := ⟨scale (factor ⟨p.1, ne_zero_of_mem_curve p.2⟩) p.1,
    scale_mem_page p.2 (factor_pos _) (radiusSq_scale_factor _)⟩
  invFun q := ⟨scale (‖value q.1‖ ^ (-(6 : ℝ)⁻¹)) q.1, scale_rpow_mem_curve q.2⟩
  left_inv p := Subtype.ext <| by
    set s := factor ⟨p.1, ne_zero_of_mem_curve p.2⟩
    have hs : 0 < s := factor_pos _
    have hv : ‖value (scale s p.1)‖ = s ^ 6 := by
      rw [value_scale, p.2, mul_one, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hs]
    show scale _ (scale s p.1) = p.1
    rw [← scale_mul, hv, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num [Real.rpow_neg_one, hs.ne', scale_one]
  right_inv q := Subtype.ext <| by
    set t := ‖value q.1‖ ^ (-(6 : ℝ)⁻¹)
    have ht : 0 < t := Real.rpow_pos_of_pos (norm_pos_iff.2 (ne_zero_of_mem_page q.2)) _
    show scale (factor _) (scale t q.1) = q.1
    rw [factor_eq (s := t⁻¹) (inv_nonneg.2 ht.le) (by
      rw [← scale_mul, inv_mul_cancel₀ ht.ne', scale_one]; exact q.2.1),
      ← scale_mul, inv_mul_cancel₀ ht.ne', scale_one]
  continuous_toFun := by
    have h := continuous_factor.comp (Continuous.subtype_mk continuous_subtype_val
      fun p : curve => ne_zero_of_mem_curve p.2)
    refine Continuous.subtype_mk ?_ _
    unfold scale
    fun_prop
  continuous_invFun := by
    have h : Continuous fun q : page => ‖value q.1‖ ^ (-(6 : ℝ)⁻¹) :=
      Continuous.rpow_const (by fun_prop) fun q =>
        Or.inl (norm_ne_zero_iff.2 (ne_zero_of_mem_page q.2))
    refine Continuous.subtype_mk ?_ _
    unfold scale
    fun_prop

end Greene.Milnor
