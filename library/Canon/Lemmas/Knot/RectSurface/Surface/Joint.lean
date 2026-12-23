/-
An exact form of a map of the model at a joint.
-/
import Canon.Lemmas.Knot.RectSurface.Realise
import Canon.Lemmas.Knot.RectSurface.Surface.Coord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The exact form at a joint

Near a time `τ` of the circle `k` that is no multiple of `π`, `jointExact a k τ c N` reads a point
`x = cosh (± u + i α)` by `edgeExp`: it is the curve `c` at the time of the circle over `cos α`,
moved by `∓ u N`.  On the circle its value is `c` and its derivative in the imaginary direction is
`jointSpeed a k θ • N` (`Knot.SpineModel.hasFDerivAt_jointExact_comp_loop`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Complex
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {k : ℕ}

/-- The rate of the position `α` on the level curves along the circle `k`. -/
def jointSpeed (a : ℕ → ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  -(rad a k * Real.sin θ) /
    Real.sqrt (1 - (mid a k - rad a k * Real.cos θ) * (mid a k - rad a k * Real.cos θ))

/-- The time of the circle `k`, near `τ`, at the position `α` of the level curves. -/
def jointTime (a : ℕ → ℝ) (k : ℕ) (τ α : ℝ) : ℝ :=
  τ + (if 0 < Real.sin τ then 1 else -1) *
    (Real.arccos ((mid a k - Real.cos α) / rad a k) - Real.arccos (Real.cos τ))

/-- The exact form at the joint at the time `τ` of a circle with the curve `c`. -/
def jointExact (a : ℕ → ℝ) (k : ℕ) (τ : ℝ) (c : ℝ → EuclideanSpace ℝ (Fin 3))
    (N : EuclideanSpace ℝ (Fin 3)) (x : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  c (jointTime a k τ (edgeExp x).arg) + (-Real.log ‖edgeExp x‖) • N

/-- The first coordinates near a joint at which the exact form is smooth. -/
def jointDomain (a : ℕ → ℝ) (k : ℕ) : Set ℂ :=
  {x | 0 < (1 - x * x).re ∧ 0 < (edgeExp x).im ∧
    |mid a k - Real.cos (edgeExp x).arg| < rad a k}

theorem isOpen_jointDomain (a : ℕ → ℝ) (k : ℕ) : IsOpen (jointDomain a k) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨h1, h2, h3⟩
  have hc := (contDiffAt_edgeExp (Or.inl h1)).continuousAt
  have hw : edgeExp x ∈ slitPlane := Or.inr h2.ne'
  have h1' : ContinuousAt (fun y : ℂ => (1 - y * y).re) x := by fun_prop
  filter_upwards [h1'.eventually (eventually_gt_nhds h1),
    (continuous_im.continuousAt.comp hc).eventually (eventually_gt_nhds h2),
    (((continuousAt_const (y := mid a k)).sub (Real.continuous_cos.continuousAt.comp
      ((continuousAt_arg hw).comp hc))).abs).eventually (eventually_lt_nhds h3)] with y a1 a2 a3
  exact ⟨a1, a2, a3⟩

theorem contDiffAt_jointTime {a : ℕ → ℝ} {k : ℕ} (τ : ℝ) {α : ℝ}
    (h : |mid a k - Real.cos α| < rad a k) : ContDiffAt ℝ ∞ (jointTime a k τ) α := by
  have hr : 0 < rad a k := (abs_nonneg _).trans_lt h
  have hv : |(mid a k - Real.cos α) / rad a k| < 1 := by
    rw [abs_div, abs_of_pos hr, div_lt_one hr]
    exact h
  rw [abs_lt] at hv
  exact contDiffAt_const.add (contDiffAt_const.mul
    (((Real.contDiffAt_arccos (by linarith) (by linarith)).comp α
      ((contDiffAt_const.sub Real.contDiff_cos.contDiffAt).div_const _)).sub contDiffAt_const))

theorem contDiffAt_jointExact (τ : ℝ) {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (N : EuclideanSpace ℝ (Fin 3)) {x : ℂ} (hx : x ∈ jointDomain a k) :
    ContDiffAt ℝ ∞ (jointExact a k τ c N) x := by
  obtain ⟨h1, h2, h3⟩ := hx
  have he : ContDiffAt ℝ ∞ edgeExp x :=
    ((contDiffAt_edgeExp (Or.inl h1)).restrict_scalars ℝ).of_le (by simp)
  have hw : edgeExp x ∈ slitPlane := Or.inr h2.ne'
  have hne : edgeExp x ≠ 0 := fun h => by rw [h] at h2; simp at h2
  have hl : ContDiffAt ℝ ∞ (fun y => log (edgeExp y)) x :=
    ContDiffAt.comp (g := log) x
      (((contDiffAt_log (n := ω) hw).restrict_scalars ℝ).of_le (by simp)) he
  have harg : ContDiffAt ℝ ∞ (fun y => (edgeExp y).arg) x := by
    simp only [← log_im]
    exact ContDiffAt.comp (g := fun z : ℂ => z.im) x imCLM.contDiff.contDiffAt hl
  exact (ContDiffAt.comp (g := c) (f := fun y => jointTime a k τ (edgeExp y).arg) x hc.contDiffAt
    (ContDiffAt.comp (g := jointTime a k τ) (f := fun y => (edgeExp y).arg) x
      (contDiffAt_jointTime τ h3) harg)).add
    (((ContDiffAt.log (f := fun y : ℂ => ‖edgeExp y‖) (he.norm ℝ hne)
      (norm_ne_zero_iff.2 hne)).neg).smul contDiffAt_const)

/-- Near a time off the multiples of `π` the exact form is defined on the circle and reads off
the time. -/
theorem eventually_jointTime (hr : IsRoots g a) (hk : k < 2 * g) {τ : ℝ} (hτ : Real.sin τ ≠ 0) :
    ∀ᶠ θ : ℝ in 𝓝 τ, loopX a k θ ∈ jointDomain a k ∧
      jointTime a k τ (edgeExp (loopX a k θ)).arg = θ ∧
      mid a k - rad a k * Real.cos θ ∈ Ioo (-1 : ℝ) 1 := by
  have hrad := rad_pos hr hk
  obtain ⟨n, hn⟩ : ∃ n : ℤ, τ ∈ Ico (n * π) ((n + 1) * π) :=
    ⟨⌊τ / π⌋, by
      constructor
      · have := Int.floor_le (τ / π); rwa [le_div_iff₀ Real.pi_pos] at this
      · have := Int.lt_floor_add_one (τ / π); rwa [div_lt_iff₀ Real.pi_pos] at this⟩
  have hn' : (n : ℝ) * π < τ := lt_of_le_of_ne hn.1 fun h => hτ (h ▸ Real.sin_int_mul_pi n)
  filter_upwards [Ioo_mem_nhds hn' hn.2] with θ hθ
  have hτn : τ ∈ Ioo ((n : ℝ) * π) ((n + 1) * π) := ⟨hn', hn.2⟩
  have key : ∀ y ∈ Ioo ((n : ℝ) * π) ((n + 1) * π), |Real.cos y| < 1 ∧
      Real.arccos (Real.cos y) = (if Even n then y - n * π else (n + 1) * π - y) ∧
      (0 < Real.sin y ↔ Even n) := by
    intro y hy
    have hs : 0 < Real.sin (y - n * π) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hy.1]) (by linarith [hy.2])
    have hb : y - n * π ∈ Ioo 0 π := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hlt : |Real.cos y| < 1 := by
      have h1 : Real.sin y ≠ 0 := fun h => by
        rw [Real.sin_sub, h, Real.sin_int_mul_pi] at hs
        simp at hs
      refine lt_of_le_of_ne (Real.abs_cos_le_one y) fun h => h1 ?_
      have h2 := Real.sin_sq_add_cos_sq y
      rw [← sq_abs (Real.cos y), h] at h2
      exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    rw [Real.sin_sub_int_mul_pi] at hs
    have hc := Real.cos_sub_int_mul_pi y n
    refine ⟨hlt, ?_, ?_⟩
    · split_ifs with he
      · rw [he.neg_one_zpow, one_mul] at hc
        rw [← hc, Real.arccos_cos hb.1.le hb.2.le]
      · rw [(Int.not_even_iff_odd.1 he).neg_one_zpow, neg_one_mul] at hc
        rw [← neg_eq_iff_eq_neg.2 hc, ← Real.cos_pi_sub,
          Real.arccos_cos (by linarith [hb.2]) (by linarith [hb.1])]
        ring
    · rcases Int.even_or_odd n with he | he
      · rw [he.neg_one_zpow, one_mul] at hs
        exact iff_of_true hs he
      · rw [he.neg_one_zpow, neg_one_mul, neg_pos] at hs
        exact iff_of_false hs.not_gt (Int.not_even_iff_odd.2 he)
  obtain ⟨ht1, ht2, ht3⟩ := key τ hτn
  obtain ⟨h1, h2, -⟩ := key θ hθ
  set x : ℝ := mid a k - rad a k * Real.cos θ with hxdef
  have hxe : loopX a k θ = x := loopX_ofReal a k θ
  have hxI : x ∈ Ioo (-1 : ℝ) 1 := by
    rw [abs_lt] at h1
    have e1 := (hr.mem_Icc hk.le).1
    have e2 := (hr.mem_Icc (Nat.succ_le_of_lt hk)).2
    simp only [hxdef, mid, rad] at hrad ⊢
    constructor <;> nlinarith [mul_lt_mul_of_pos_left h1.1 hrad, mul_lt_mul_of_pos_left h1.2 hrad]
  have hac : Real.cos (Real.arccos x) = x := Real.cos_arccos hxI.1.le hxI.2.le
  have hw : edgeExp (x : ℂ) = exp (Real.arccos x * I) := by
    have hpos : 0 < (sin (Real.arccos x : ℂ)).re := by
      rw [← ofReal_sin, ofReal_re, Real.sin_arccos]
      exact Real.sqrt_pos.2 (by nlinarith [hxI.1, hxI.2])
    rw [← edgeExp_cos hpos, ← ofReal_cos, hac]
  have harg : (edgeExp (x : ℂ)).arg = Real.arccos x := by
    rw [hw, arg_exp_mul_I]
    exact (toIocMod_eq_self _).2 ⟨by linarith [Real.arccos_nonneg x, Real.pi_pos],
      by linarith [Real.arccos_le_pi x]⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hxI⟩
  · rw [hxe]
    simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    nlinarith [hxI.1, hxI.2]
  · rw [hxe, hw, exp_ofReal_mul_I_im, Real.sin_arccos]
    exact Real.sqrt_pos.2 (by nlinarith [hxI.1, hxI.2])
  · rw [hxe, harg, hac, hxdef, sub_sub_cancel, abs_mul, abs_of_pos hrad]
    exact mul_lt_of_lt_one_right hrad h1
  · rw [hxe, harg, jointTime, hac, hxdef, sub_sub_cancel, mul_div_cancel_left₀ _ hrad.ne', h2, ht2]
    by_cases he : Even n
    · rw [if_pos he, if_pos he, if_pos (ht3.2 he)]
      ring
    · rw [if_neg he, if_neg he, if_neg (mt ht3.1 he)]
      ring

theorem jointSpeed_ne_zero (hr : IsRoots g a) (hk : k < 2 * g) {θ : ℝ} (hθ : Real.sin θ ≠ 0)
    (hx : mid a k - rad a k * Real.cos θ ∈ Ioo (-1 : ℝ) 1) : jointSpeed a k θ ≠ 0 :=
  div_ne_zero (neg_ne_zero.2 (mul_ne_zero (rad_pos hr hk).ne' hθ))
    (Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])).ne'

/-- The exact form has the value `c` and the imaginary derivative `jointSpeed • N` on the
circle. -/
theorem hasFDerivAt_jointExact_comp_loop (hr : IsRoots g a) (hk : k < 2 * g) {τ : ℝ}
    (hτ : Real.sin τ ≠ 0) {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ ∞ c)
    (N : EuclideanSpace ℝ (Fin 3)) :
    ∀ᶠ θ : ℝ in 𝓝 τ, jointExact a k τ c N (loopX a k θ) = c θ ∧
      fderiv ℝ (fun ζ => jointExact a k τ c N (loopX a k ζ)) θ =
        tangentMap (deriv c θ) (jointSpeed a k θ • N) := by
  filter_upwards [(eventually_jointTime hr hk hτ).eventually_nhds] with θ hev
  obtain ⟨hdom, htime, hx⟩ := hev.self_of_nhds
  set x : ℝ := mid a k - rad a k * Real.cos θ with hxdef
  have hxe : loopX a k θ = x := loopX_ofReal a k θ
  have hnorm : ∀ y ∈ Ioo (-1 : ℝ) 1, ‖edgeExp (y : ℂ)‖ = 1 := fun y hy => by
    have hpos : 0 < (sin (Real.arccos y : ℂ)).re := by
      rw [← ofReal_sin, ofReal_re, Real.sin_arccos]
      exact Real.sqrt_pos.2 (by nlinarith [hy.1, hy.2])
    rw [← Real.cos_arccos hy.1.le hy.2.le, ofReal_cos, edgeExp_cos hpos, norm_exp_ofReal_mul_I]
  have hval : ∀ᶠ s : ℝ in 𝓝 θ, jointExact a k τ c N (loopX a k s) = c s := by
    filter_upwards [hev] with s hs
    rw [jointExact, hs.2.1, loopX_ofReal, hnorm _ hs.2.2]
    simp
  refine ⟨hval.self_of_nhds, ?_⟩
  have hlx : DifferentiableAt ℂ (loopX a k) θ :=
    (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_cos)
  have hd : DifferentiableAt ℝ (fun ζ => jointExact a k τ c N (loopX a k ζ)) (θ : ℂ) :=
    ((contDiffAt_jointExact τ hc N hdom).differentiableAt (by simp)).comp _
      (hlx.restrictScalars ℝ)
  refine tangentMap_eq ?_ ?_
  · have h1 : HasDerivAt (fun s : ℝ => jointExact a k τ c N (loopX a k s))
        (fderiv ℝ (fun ζ => jointExact a k τ c N (loopX a k ζ)) θ 1) θ :=
      HasFDerivAt.comp_hasDerivAt θ hd.hasFDerivAt ofRealCLM.hasDerivAt
    exact (h1.congr_of_eventuallyEq (hval.mono fun _ h => h.symm)).deriv.symm
  · -- the logarithm of `edgeExp` along the imaginary direction
    have hX : HasDerivAt (loopX a k) (rad a k * sin (θ : ℂ) : ℂ) θ := by
      have h := ((hasDerivAt_cos (θ : ℂ)).const_mul (rad a k : ℂ)).const_sub (mid a k : ℂ)
      simp only [mul_neg, neg_neg] at h
      exact h
    set S : ℝ := Real.sqrt (1 - x * x) with hSdef
    have hS : 0 < S := Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])
    have hsq : HasDerivAt (fun y : ℂ => sqrtC (1 - y * y)) (-(x / S) : ℂ) (x : ℂ) := by
      have hp : 0 < (1 - (x : ℂ) * x).re := by
        simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
        nlinarith [hx.1, hx.2]
      have he : sqrtC (1 - (x : ℂ) * x) = S := sqrtC_eq_of_mul_self (by simpa using hS) (by
        rw [← ofReal_mul, hSdef, Real.mul_self_sqrt (by nlinarith [hx.1, hx.2])]
        push_cast
        ring)
      have hd1 : DifferentiableAt ℂ (fun y : ℂ => sqrtC (1 - y * y)) (x : ℂ) :=
        DifferentiableAt.comp (g := sqrtC) (x : ℂ)
          ((contDiffAt_sqrtC (Or.inl hp)).differentiableAt (by simp))
          ((differentiableAt_const _).sub (differentiableAt_id.mul differentiableAt_id))
      have h2 := hd1.hasDerivAt.mul hd1.hasDerivAt
      have h3 : HasDerivAt (fun y : ℂ => sqrtC (1 - y * y) * sqrtC (1 - y * y))
          (-(2 * x) : ℂ) (x : ℂ) := by
        have h4 : HasDerivAt (fun y : ℂ => 1 - y * y) (-(2 * x) : ℂ) (x : ℂ) := by
          have := ((hasDerivAt_id (x : ℂ)).mul (hasDerivAt_id (x : ℂ))).const_sub 1
          simpa [two_mul] using this
        refine h4.congr_of_eventuallyEq ?_
        have hcn : ContinuousAt (fun y : ℂ => (1 - y * y).re) (x : ℂ) := by fun_prop
        filter_upwards [hcn.eventually (eventually_gt_nhds hp)] with y hy
        exact sqrtC_mul_self (fun h => by rw [h] at hy; simp at hy)
      have h5 := h2.unique h3
      rw [he] at h5
      have hS' : (S : ℂ) ≠ 0 := ofReal_ne_zero.2 hS.ne'
      refine hd1.hasDerivAt.congr_deriv ?_
      apply mul_right_cancel₀ hS'
      rw [neg_mul, div_mul_cancel₀ _ hS']
      linear_combination h5 / 2
    have hE : HasDerivAt (fun ζ => log (edgeExp (loopX a k ζ)))
        (-I / S * (rad a k * sin (θ : ℂ))) (θ : ℂ) := by
      have hw : edgeExp (x : ℂ) ∈ slitPlane := Or.inr (hxe ▸ hdom.2.1).ne'
      have h1 : HasDerivAt edgeExp (1 + I * -(x / S) : ℂ) (x : ℂ) :=
        (hasDerivAt_id _).add (hsq.const_mul I)
      have h2 : HasDerivAt (fun ζ => edgeExp (loopX a k ζ))
          ((1 + I * -(x / S)) * (rad a k * sin (θ : ℂ))) θ := by
        refine HasDerivAt.comp (h := loopX a k) (h₂ := edgeExp) (θ : ℂ) ?_ hX
        rwa [hxe]
      refine ((h2.clog (by rwa [hxe]))).congr_deriv ?_
      rw [hxe]
      have hS' : (S : ℂ) ≠ 0 := ofReal_ne_zero.2 hS.ne'
      have hne : edgeExp (x : ℂ) ≠ 0 := slitPlane_ne_zero hw
      have he : edgeExp (x : ℂ) = x + I * S := by
        rw [edgeExp, sqrtC_eq_of_mul_self (w := (S : ℂ)) (by simpa using hS) (by
          rw [← ofReal_mul, hSdef, Real.mul_self_sqrt (by nlinarith [hx.1, hx.2])]
          push_cast
          ring)]
      rw [he] at hne ⊢
      field_simp
      linear_combination (rad a k * sin (θ : ℂ)) * (S : ℂ) * I_mul_I
    have hγ : HasDerivAt (fun t : ℝ => (θ : ℂ) + t * I) I 0 := by
      simpa using ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).const_add (θ : ℂ)
    have hγ0 : (θ : ℂ) + (0 : ℝ) * I = θ := by simp
    have hL : HasDerivAt (fun t : ℝ => log (edgeExp (loopX a k ((θ : ℂ) + t * I))))
        ((rad a k * Real.sin θ / S : ℝ) : ℂ) 0 := by
      refine (HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
        (l := fun ζ => log (edgeExp (loopX a k ζ))) (f := fun t : ℝ => (θ : ℂ) + t * I)
        (hγ0.symm ▸ hE.hasFDerivAt.restrictScalars ℝ) hγ).congr_deriv ?_
      simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      push_cast
      rw [zero_mul, add_zero]
      linear_combination (-(rad a k * sin (θ : ℂ)) / S) * I_mul_I
    have hre := reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hL
    have him := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hL
    simp only [reCLM_apply, ofReal_re] at hre
    simp only [imCLM_apply, ofReal_im] at him
    have hjt : HasDerivAt (fun t : ℝ => c (jointTime a k τ
        (log (edgeExp (loopX a k ((θ : ℂ) + t * I)))).im)) 0 0 := by
      have h3 : |mid a k - Real.cos (log (edgeExp (loopX a k ((θ : ℂ) + (0 : ℝ) * I)))).im| <
          rad a k := by rw [hγ0, log_im]; exact hdom.2.2
      have h4 := (((hc.differentiable (by simp)) _).comp _
        ((contDiffAt_jointTime τ h3).differentiableAt (by simp))).hasDerivAt.scomp (0 : ℝ) him
      rw [zero_smul] at h4
      exact h4
    have hG : HasDerivAt (fun t : ℝ => jointExact a k τ c N (loopX a k ((θ : ℂ) + t * I)))
        (jointSpeed a k θ • N) 0 := by
      have h5 := hjt.add (hre.neg.smul_const N)
      rw [zero_add] at h5
      refine (h5.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      · rw [jointSpeed, ← hxdef, ← hSdef, neg_div]
      · simp only [jointExact, Pi.neg_apply, Function.comp_apply, reCLM_apply, log_re, log_im]
        rfl
    have hG' := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ))
      (l := fun ζ => jointExact a k τ c N (loopX a k ζ)) (f := fun t : ℝ => (θ : ℂ) + t * I)
      (hγ0.symm ▸ hd.hasFDerivAt) hγ
    rw [hγ0] at hG'
    exact hG'.unique hG

end Knot.SpineModel

end
