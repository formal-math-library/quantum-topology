/-
The automorphisms of the ball that move the centre.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

/-!
# The automorphisms of the ball

For `‖a‖ < 1` the map `x ↦ ((1 - ‖a‖²) (x - a) - ‖x - a‖² a) / (1 - 2⟪a, x⟫ + ‖a‖² ‖x‖²)` is a
diffeomorphism of the closed unit ball that sends `a` to the centre; its inverse belongs to `-a`.
When `a` tends to a unit vector `z` it tends to the constant `-z` away from `z`.

## Main definitions and results

* `FloerLinks.Ball.ballShift`: the map, smooth jointly in both arguments.
* `FloerLinks.Ball.ballShift_neg_self`: the inverse.
* `FloerLinks.Ball.det_fderiv_ballShift_pos`: it keeps the orientation.
* `FloerLinks.Ball.eventually_forall_ballShift_mem`: the limit.
-/

open Set Function Metric Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The denominator of the automorphism. -/
def ballShiftDen (a x : E₄) : ℝ :=
  1 - 2 * ⟪a, x⟫ + ‖a‖ ^ 2 * ‖x‖ ^ 2

/-- The automorphism of the ball that moves `a` to the centre. -/
def ballShift (a x : E₄) : E₄ :=
  (ballShiftDen a x)⁻¹ • ((1 - ‖a‖ ^ 2) • (x - a) - ‖x - a‖ ^ 2 • a)

theorem ballShiftDen_eq (a x : E₄) :
    ballShiftDen a x = ‖x - a‖ ^ 2 + (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) := by
  rw [ballShiftDen, norm_sub_sq_real, real_inner_comm]
  ring

theorem ballShiftDen_pos {a x : E₄} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) : 0 < ballShiftDen a x := by
  have h1 : ⟪a, x⟫ ≤ ‖a‖ * ‖x‖ := real_inner_le_norm a x
  have h2 : ‖a‖ * ‖x‖ < 1 := by nlinarith [norm_nonneg a, norm_nonneg x]
  rw [ballShiftDen]
  nlinarith [sq_pos_of_pos (sub_pos.2 h2)]

/-- The points where the map is smooth. -/
theorem isOpen_setOf_ballShiftDen_ne_zero :
    IsOpen {p : E₄ × E₄ | ballShiftDen p.1 p.2 ≠ 0} := by
  refine isOpen_ne_fun ?_ continuous_const
  unfold ballShiftDen
  fun_prop

/-- It is smooth jointly. -/
theorem contDiffOn_ballShift : ContDiffOn ℝ ∞ (fun p : E₄ × E₄ => ballShift p.1 p.2)
    {p : E₄ × E₄ | ballShiftDen p.1 p.2 ≠ 0} := by
  have h₁ := contDiff_fst (𝕜 := ℝ) (E := E₄) (F := E₄) (n := ∞)
  have h₂ := contDiff_snd (𝕜 := ℝ) (E := E₄) (F := E₄) (n := ∞)
  have hd : ContDiff ℝ ∞ fun p : E₄ × E₄ => ballShiftDen p.1 p.2 :=
    (contDiff_const.sub (contDiff_const.mul (h₁.inner ℝ h₂))).add
      ((h₁.norm_sq ℝ).mul (h₂.norm_sq ℝ))
  exact (hd.contDiffOn.inv fun p hp => hp).smul
    (((contDiff_const.sub (h₁.norm_sq ℝ)).smul (h₂.sub h₁)).sub
      (((h₂.sub h₁).norm_sq ℝ).smul h₁)).contDiffOn

theorem ballShift_zero (x : E₄) : ballShift 0 x = x := by
  simp [ballShift, ballShiftDen]

theorem ballShift_self (a : E₄) : ballShift a a = 0 := by
  simp [ballShift]

theorem ballShift_neg_zero (a : E₄) : ballShift (-a) 0 = a := by
  have h : (1 - ‖a‖ ^ 2) • ((0 : E₄) - -a) - ‖(0 : E₄) - -a‖ ^ 2 • -a = a := by
    rw [zero_sub, neg_neg, smul_neg, sub_neg_eq_add, ← add_smul, sub_add_cancel, one_smul]
  rw [ballShift, norm_neg, h]
  simp [ballShiftDen]

/-- The square of the norm. -/
theorem norm_sq_ballShift {a x : E₄} (h : ballShiftDen a x ≠ 0) :
    ‖ballShift a x‖ ^ 2 = ‖x - a‖ ^ 2 / ballShiftDen a x := by
  rw [eq_div_iff h, ballShift, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_sq_real,
    norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real, inner_sub_left,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm a x]
  field_simp
  rw [ballShiftDen]
  ring

theorem one_sub_norm_sq_ballShift {a x : E₄} (h : ballShiftDen a x ≠ 0) :
    1 - ‖ballShift a x‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) / ballShiftDen a x := by
  rw [norm_sq_ballShift h, one_sub_div h, ballShiftDen_eq, add_sub_cancel_left]

theorem norm_ballShift_le_one {a x : E₄} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) : ‖ballShift a x‖ ≤ 1 := by
  have hd := ballShiftDen_pos ha hx
  have h := one_sub_norm_sq_ballShift (a := a) hd.ne'
  have : 0 ≤ 1 - ‖ballShift a x‖ ^ 2 := h ▸ div_nonneg
    (mul_nonneg (by nlinarith [norm_nonneg a]) (by nlinarith [norm_nonneg x])) hd.le
  nlinarith [norm_nonneg (ballShift a x)]

theorem norm_ballShift_eq_one_iff {a x : E₄} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) :
    ‖ballShift a x‖ = 1 ↔ ‖x‖ = 1 := by
  have hd := ballShiftDen_pos ha hx
  have h := one_sub_norm_sq_ballShift (a := a) hd.ne'
  rw [eq_div_iff hd.ne'] at h
  constructor <;> intro h1 <;> rw [h1] at h
  · have : (1 - ‖x‖ ^ 2) = 0 := by
      rcases mul_eq_zero.1 (h.symm.trans (by ring)) with h' | h'
      · nlinarith [norm_nonneg a]
      · exact h'
    nlinarith [norm_nonneg x]
  · have : 1 - ‖ballShift a x‖ ^ 2 = 0 := by
      rcases mul_eq_zero.1 (h.trans (by ring)) with h' | h'
      · exact h'
      · exact absurd h' hd.ne'
    nlinarith [norm_nonneg (ballShift a x)]

/-- The map of `-a` undoes that of `a`. -/
theorem ballShift_neg_self_of_ne {a x : E₄} (ha : ‖a‖ < 1) (hd : ballShiftDen a x ≠ 0) :
    ballShiftDen (-a) (ballShift a x) ≠ 0 ∧ ballShift (-a) (ballShift a x) = x := by
  have hA : (1 - ‖a‖ ^ 2) ≠ 0 := by nlinarith [norm_nonneg a]
  have hn := norm_sq_ballShift (a := a) hd
  have hi : ⟪a, ballShift a x⟫ =
      ((1 - ‖a‖ ^ 2) * (⟪a, x⟫ - ‖a‖ ^ 2) - ‖x - a‖ ^ 2 * ‖a‖ ^ 2) / ballShiftDen a x := by
    rw [ballShift, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_sub_right, real_inner_self_eq_norm_sq, inv_mul_eq_div]
  have hS : ‖x - a‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪a, x⟫ + ‖a‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hden : ballShiftDen (-a) (ballShift a x) = (1 - ‖a‖ ^ 2) ^ 2 / ballShiftDen a x := by
    conv_lhs => rw [ballShiftDen]
    rw [inner_neg_left, norm_neg, hn, hi, hS]
    field_simp
    rw [ballShiftDen]
    ring
  have hsum : ‖ballShift a x - -a‖ ^ 2 =
      (1 - ‖a‖ ^ 2) ^ 2 * ‖x‖ ^ 2 / ballShiftDen a x := by
    rw [norm_sub_sq_real, inner_neg_right, norm_neg, real_inner_comm, hn, hi, hS]
    field_simp
    rw [ballShiftDen]
    ring
  have hc : ‖x - a‖ ^ 2 = ballShiftDen a x - (1 - ‖a‖ ^ 2) * (1 - ‖x‖ ^ 2) := by
    rw [ballShiftDen_eq, add_sub_cancel_right]
  refine ⟨hden ▸ div_ne_zero (pow_ne_zero 2 hA) hd, ?_⟩
  conv_lhs => rw [ballShift]
  rw [hden, hsum, norm_neg]
  conv_lhs => rw [ballShift, hc]
  match_scalars
  · field_simp
  · field_simp
    ring

/-- The map of `-a` undoes that of `a` on the closed ball. -/
theorem ballShift_neg_self {a x : E₄} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) :
    ballShift (-a) (ballShift a x) = x :=
  (ballShift_neg_self_of_ne ha (ballShiftDen_pos ha hx).ne').2

theorem ballShift_self_neg {a x : E₄} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) :
    ballShift a (ballShift (-a) x) = x := by
  simpa using ballShift_neg_self (a := -a) (by simpa using ha) hx

/-- It carries the closed ball one to one onto itself. -/
theorem bijOn_ballShift {a : E₄} (ha : ‖a‖ < 1) :
    BijOn (ballShift a) (closedBall 0 1) (closedBall 0 1) := by
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  refine InvOn.bijOn (f' := ballShift (-a)) ⟨fun x hx => ballShift_neg_self ha ?_,
    fun x hx => ballShift_self_neg ha ?_⟩ (fun x hx => ?_) fun x hx => ?_
  all_goals rw [mem_closedBall_zero_iff] at *
  · exact hx
  · exact hx
  · exact norm_ballShift_le_one ha hx
  · exact norm_ballShift_le_one ha' hx

theorem contDiffAt_ballShift {a x : E₄} (h : ballShiftDen a x ≠ 0) :
    ContDiffAt ℝ ∞ (ballShift a) x :=
  (contDiffOn_ballShift.contDiffAt (x := (a, x))
    (isOpen_setOf_ballShiftDen_ne_zero.mem_nhds h)).comp x (contDiffAt_const.prodMk contDiffAt_id)

/-- Where the map is smooth the differential is invertible. -/
theorem det_fderiv_ballShift_ne_zero {a x : E₄} (ha : ‖a‖ < 1) (hx : ballShiftDen a x ≠ 0) :
    (fderiv ℝ (ballShift a) x).det ≠ 0 := by
  have d1 := (contDiffAt_ballShift hx).differentiableAt (by simp)
  have d2 := (contDiffAt_ballShift (ballShift_neg_self_of_ne ha hx).1).differentiableAt (by simp)
  have he : ballShift (-a) ∘ ballShift a =ᶠ[𝓝 x] id :=
    Filter.eventually_of_mem ((isOpen_setOf_ballShiftDen_ne_zero.preimage
      (f := fun y : E₄ => (a, y)) (by fun_prop)).mem_nhds hx)
      fun y hy => (ballShift_neg_self_of_ne ha hy).2
  have h := congrArg ContinuousLinearMap.det ((fderiv_comp x d2 d1).symm.trans he.fderiv_eq)
  simp only [ContinuousLinearMap.det, fderiv_id, ContinuousLinearMap.coe_id,
    LinearMap.det_id] at h
  replace h := (LinearMap.det_comp (fderiv ℝ (ballShift (-a)) (ballShift a x) : E₄ →ₗ[ℝ] E₄)
    (fderiv ℝ (ballShift a) x : E₄ →ₗ[ℝ] E₄)).symm.trans h
  exact fun h0 => zero_ne_one (α := ℝ) ((mul_eq_zero_of_right _ h0).symm.trans h)

/-- It keeps the orientation. -/
theorem det_fderiv_ballShift_pos {a x : E₄} (ha : ‖a‖ < 1) (hx : ‖x‖ ≤ 1) :
    0 < (fderiv ℝ (ballShift a) x).det := by
  have hc : ∀ b : E₄, ‖b‖ < 1 → ∀ y : E₄, ‖y‖ ≤ 1 →
      ContinuousAt (fun p : E₄ × E₄ => (fderiv ℝ (ballShift p.1) p.2).det) (b, y) := by
    intro b hb y hy
    have hO := isOpen_setOf_ballShiftDen_ne_zero.mem_nhds
      (show ((b, y) : E₄ × E₄) ∈ {p : E₄ × E₄ | ballShiftDen p.1 p.2 ≠ 0} from
        (ballShiftDen_pos hb hy).ne')
    have h := contDiffOn_ballShift.contDiffAt hO
    have h' : ContDiffAt ℝ 0 (fun p : E₄ × E₄ => fderiv ℝ (ballShift p.1) p.2) (b, y) :=
      ContDiffAt.fderiv (f := fun p : E₄ × E₄ => ballShift p.1) (g := Prod.snd) (n := 1)
        (((h.comp ((b, y), y) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd))).of_le
          (by simp)) contDiffAt_snd (by norm_num)
    exact ContinuousLinearMap.continuous_det.continuousAt.comp h'.continuousAt
  by_contra hle
  -- shrink both arguments to the centre
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, ‖r • a‖ < 1 ∧ ‖r • x‖ ≤ 1 := fun r hr => by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.1]
    exact ⟨lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg a) hr.2) ha,
      (mul_le_of_le_one_left (norm_nonneg x) hr.2).trans hx⟩
  have hcont : ContinuousOn
      (fun r : ℝ => (fderiv ℝ (ballShift (r • a)) (r • x)).det) (Icc 0 1) := fun r hr =>
    ((hc _ (hmem r hr).1 _ (hmem r hr).2).comp (f := fun r : ℝ => (r • a, r • x))
      (by fun_prop : Continuous fun r : ℝ => (r • a, r • x)).continuousAt).continuousWithinAt
  have h0 : (fderiv ℝ (ballShift ((0 : ℝ) • a)) ((0 : ℝ) • x)).det = 1 := by
    rw [zero_smul, show ballShift 0 = id from funext ballShift_zero, fderiv_id]
    simp [ContinuousLinearMap.det]
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' zero_le_one hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using not_lt.1 hle, by rw [h0]; exact zero_le_one⟩)
  exact det_fderiv_ballShift_ne_zero (hmem r hr).1
    (ballShiftDen_pos (hmem r hr).1 (hmem r hr).2).ne' hr0

/-- As `t` tends to `1` the map of `t z` tends to the constant `-z` away from `z`, uniformly on
compact sets. -/
theorem eventually_forall_ballShift_mem {z : E₄} (hz : ‖z‖ = 1) {K U : Set E₄} (hK : IsCompact K)
    (hzK : z ∉ K) (hU : IsOpen U) (hzU : -z ∈ U) :
    ∀ᶠ t : ℝ in 𝓝 1, ∀ x ∈ K, ballShift (t • z) x ∈ U := by
  refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
  have hd : ballShiftDen z x ≠ 0 := by
    rw [ballShiftDen_eq, hz]
    simpa [sub_eq_zero] using fun h : x = z => hzK (h ▸ hx)
  have hval : ballShift z x = -z := by
    rw [ballShift, hz, one_pow, sub_self, zero_smul, zero_sub, smul_neg, smul_smul]
    have : ballShiftDen z x = ‖x - z‖ ^ 2 := by rw [ballShiftDen_eq, hz]; ring
    rw [← this, inv_mul_cancel₀ hd, one_smul]
  have hc : ContinuousAt (fun p : ℝ × E₄ => ballShift (p.1 • z) p.2) ((1 : ℝ), x) := by
    have h := (contDiffOn_ballShift.continuousOn.continuousAt
      (isOpen_setOf_ballShiftDen_ne_zero.mem_nhds (x := (z, x)) hd))
    exact ContinuousAt.comp_of_eq (f := fun p : ℝ × E₄ => (p.1 • z, p.2)) h (by fun_prop)
      (by rw [one_smul])
  exact hc.preimage_mem_nhds (hU.mem_nhds (by rw [one_smul, hval]; exact hzU))

end FloerLinks.Ball

end
