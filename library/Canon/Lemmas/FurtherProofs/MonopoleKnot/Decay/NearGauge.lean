/-
Pairs near a monopole where the functional is Morse are moved to it by gauge transformations near
one.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Near
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FrameLimits
import Canon.Lemmas.SeibergWitten.Generic.FreeAction

/-!
# Gauge transformations near one

Pairs that tend to a monopole where the functional is Morse are moved, by gauge transformations
`exp (i f n)` whose phases `f n` tend to zero, as near to the monopole as their gradients are to
zero.

## Main results

* `FurtherProofs.MonopoleKnot.eq_one_of_gaugeField_eq`: no other gauge transformation fixes a pair
  with a spinor.
* `FurtherProofs.MonopoleKnot.IsMorseAt.exists_gaugeField_sub_le_of_tendsto`: the phases.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer SeibergWitten SmoothConvergence

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Properties that hold eventually hold along indices that tend to infinity slowly. -/
private theorem exists_tendsto_atTop {p : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, p k n) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧ ∀ᶠ n in atTop, p (K n) n := by
  choose N hN using fun k => eventually_atTop.1 (h k)
  refine ⟨fun n => Nat.findGreatest (fun k => N k ≤ n) n, tendsto_atTop.2 fun m => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (N m)] with n h1 h2
    exact Nat.le_findGreatest h1 h2
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact hN _ n (Nat.findGreatest_spec (P := fun k => N k ≤ n) n.zero_le hn)

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {x : MonopoleFloer.Field Y}

omit [T2Space Y] [CompactSpace Y] in
/-- **A gauge transformation that fixes a pair** whose spinor is not zero is one. -/
theorem eq_one_of_gaugeField_eq {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) (hx : x.2 ≠ 0)
    (h : gaugeField he u g x = x) : g = fun _ => 1 := by
  have h1 (i : Fin 3) (y : Y) : frameDeriv e i g y = 0 := by
    have h2 : x.1 y i - 2 * ((g y)⁻¹ * frameDeriv e i g y).im = x.1 y i :=
      congrFun (congrFun (congrArg Prod.fst h) y) i
    have h3 : ((g y)⁻¹ * frameDeriv e i g y).im = 0 := by linarith
    rw [frameDeriv_eq_I_mul_im_mul hg.1 hg.2, ← inv_eq_conj hg, h3]
    simp
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.1 hx
  have h2 : g y₀ = 1 :=
    eq_one_of_spinorSMul_eq_self (hg.2 y₀) hy₀ (congrFun (congrArg Prod.snd h) y₀)
  exact funext fun y =>
    (eq_of_frameDeriv_eq_zero he (hg.1.mdifferentiable (by simp)) h1 y y₀).trans h2

variable [MeasurableSpace Y] [BorelSpace Y] {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
include hu hu0 hq

/-- **Pairs that tend to a monopole where the functional is Morse** are moved by gauge
transformations near one to pairs which are as near to the monopole as their gradients are to
zero. -/
theorem IsMorseAt.exists_gaugeField_sub_le_of_tendsto (hx : IsMorseAt he u q x) (hx0 : x.2 ≠ 0)
    {y : ℕ → MonopoleFloer.Field Y} (hy : ∀ n, IsSmoothField (y n))
    (hyx : ∀ k, Tendsto (fun n => fieldNorm e k (y n - x)) atTop (𝓝 0)) {ρ : ℕ → ℝ}
    (hρ : ∀ (k : ℕ) (C : ℝ), ∀ᶠ n in atTop, C * fieldNorm e k (gradient he u q (y n)) ≤ ρ n) :
    ∃ f : ℕ → Y → ℝ, (∀ n, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (f n)) ∧
      (∀ p, TendstoNearM (𝓡 3) atTop f (fun _ => 0) p) ∧ ∀ k, ∀ᶠ n in atTop,
        fieldNorm e k (gaugeField he u (fun p => Complex.exp (f n p * Complex.I)) (y n) - x) ≤
          ρ n := by
  have hn := contMDiff_direction he u hu hu0
  have h1 (k : ℕ) : ∀ᶠ n in atTop, ∃ g ∈ gaugeGroup Y,
      fieldNorm e (k + 2) (gaugeField he u g (y n) - x) ≤ min (ρ n) (1 / ((k : ℝ) + 1)) := by
    obtain ⟨ε, hε, C, hC⟩ := hx.exists_gaugeField_sub_le_and hu hu0 hq (k := k + 2) le_add_self
    obtain ⟨B, hB, h2⟩ := exists_fieldNorm_turnField_le (he := he) hu hu0 (k + 1)
      (ε + fieldNorm e (k + 2) x)
    filter_upwards [(hyx (k + 2)).eventually_le_const hε,
      (hyx (k + 2)).eventually_le_const (Nat.one_div_pos_of_nat (n := k)),
      hρ (k + 1) (|C| * B)] with n h3 h4 h5
    obtain ⟨g, hg, h6, h7⟩ := hC (y n) (hy n) h3
    have h8 {z : MonopoleFloer.Field Y} (hz : IsSmoothField z)
        (h : fieldNorm e (k + 2) (z - x) ≤ ε) :
        fieldNorm e (k + 1) z ≤ ε + fieldNorm e (k + 2) x := by
      have h9 := fieldNorm_add_le he (k + 2) (x := z - x)
        ⟨hz.1.sub hx.smooth.1, hz.2.sub hx.smooth.2⟩ hx.smooth
      rw [sub_add_cancel] at h9
      exact (fieldNorm_mono (by lia) z).trans (h9.trans (add_le_add h le_rfl))
    refine ⟨g, hg, le_min (h7.trans (le_trans ?_ h5)) (h6.trans h4)⟩
    rw [gradient_gaugeField hq hu0 hn hg (hy n), mul_assoc]
    exact mul_le_mul (le_abs_self C) (h2 g hg (y n) (hy n) (h8 (hy n) h3)
      (h8 (isSmoothField_gaugeField hn hg (hy n)) (h6.trans h3)) _
        (isSmoothField_apply (isSmoothMap_gradient hn hq.smooth) (hy n)))
          (Real.sqrt_nonneg _) (abs_nonneg C)
  obtain ⟨K, hK, h2⟩ := exists_tendsto_atTop h1
  -- one gauge transformation for more and more derivatives
  have h3 (n : ℕ) : ∃ g ∈ gaugeGroup Y, (∃ g ∈ gaugeGroup Y,
      fieldNorm e (K n + 2) (gaugeField he u g (y n) - x) ≤ min (ρ n) (1 / ((K n : ℝ) + 1))) →
      fieldNorm e (K n + 2) (gaugeField he u g (y n) - x) ≤ min (ρ n) (1 / ((K n : ℝ) + 1)) := by
    by_cases h : ∃ g ∈ gaugeGroup Y,
      fieldNorm e (K n + 2) (gaugeField he u g (y n) - x) ≤ min (ρ n) (1 / ((K n : ℝ) + 1))
    · exact h.imp fun g hg => ⟨hg.1, fun _ => hg.2⟩
    · exact ⟨_, const_mem_gaugeGroup norm_one, fun h' => (h h').elim⟩
  choose g hg hgn using h3
  have h4 (k : ℕ) : ∀ᶠ n in atTop, fieldNorm e k (gaugeField he u (g n) (y n) - x) ≤
      min (ρ n) (1 / ((K n : ℝ) + 1)) := by
    filter_upwards [h2, hK.eventually_ge_atTop k] with n h5 h6
    exact (fieldNorm_mono (by lia) _).trans (hgn n h5)
  have h5 (k : ℕ) : Tendsto (fun n => fieldNorm e k (gaugeField he u (g n) (y n) - x)) atTop
      (𝓝 0) :=
    squeeze_zero' (.of_forall fun n => Real.sqrt_nonneg _)
      ((h4 k).mono fun n hn => hn.trans (min_le_right _ _))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hK)
  -- the gauge transformations tend to one
  have h6 (j : ℕ) : IsSupClose e univ j atTop g fun _ _ => 1 := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    have h7 := tendsToPath_const he (fun n => hy (ns n)) hx.smooth (fun k => (hyx k).comp hns)
      (Icc 0 1)
    have h8 := tendsToPath_const he (fun n => isSmoothField_gaugeField hn (hg (ns n)) (hy (ns n)))
      hx.smooth (fun k => (h5 k).comp hns) (Icc 0 1)
    obtain ⟨φ, hφ, k, hk, h9⟩ := exists_subseq_isSupClose he hu hu0 zero_lt_one
      (fun n => isSmoothFamily_const (hy (ns n))) (isSmoothFamily_const hx.smooth)
      (isSmoothFamily_const hx.smooth) (fun n => hg (ns n)) h7 h8
    have h10 := TendsToPath.eq he (h8.comp hφ.tendsto_atTop) (tendsToPath_gaugeField he hu hu0
      (fun n => hg (ns (φ n))) hk h9 (fun n => isSmoothFamily_const (hy (ns (φ n))))
      (isSmoothFamily_const hx.smooth) (h7.comp hφ.tendsto_atTop))
      (fun n => isSmoothFamily_const (isSmoothField_gaugeField hn (hg _) (hy _)))
      (isSmoothFamily_const hx.smooth)
      (isSmoothFamily_const (isSmoothField_gaugeField hn hk hx.smooth))
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
      (left_mem_Icc.2 zero_le_one)
    exact ⟨φ, eq_one_of_gaugeField_eq hk hx0 h10.symm ▸ h9 j⟩
  have h7 : ∀ᶠ n in atTop, ∀ p, g n p ∈ Complex.slitPlane := by
    filter_upwards [(h6 0).eventually_lt_const one_pos] with n hn p
    have h8 : ‖g n p - 1‖ₑ < 1 := (enorm_le_supSize (mem_univ p)).trans_lt hn
    rw [← ofReal_norm, ENNReal.ofReal_lt_one] at h8
    simpa using Complex.mem_slitPlane_of_norm_lt_one h8
  have hlog : ContDiffOn ℝ ∞ (fun z : ℂ => (Complex.log z).im) Complex.slitPlane := fun z hz =>
    (Complex.imCLM.contDiff.contDiffAt.comp z
      ((Complex.contDiffAt_log hz).restrict_scalars ℝ)).contDiffWithinAt
  classical
  set f : ℕ → Y → ℝ := fun n =>
    if ∀ p, g n p ∈ Complex.slitPlane then fun p => (Complex.log (g n p)).im else fun _ => 0
  have hf (n : ℕ) (h : ∀ p, g n p ∈ Complex.slitPlane) : f n = fun p => (Complex.log (g n p)).im :=
    if_pos h
  refine ⟨f, fun n => ?_, fun p => ?_, fun k => ?_⟩
  · by_cases h : ∀ p, g n p ∈ Complex.slitPlane
    · rw [hf n h]
      exact fun p => (hlog.contDiffAt (Complex.isOpen_slitPlane.mem_nhds (h p))).contMDiffAt.comp p
        ((hg n).1 p)
    · rw [show f n = fun _ => 0 from if_neg h]
      exact contMDiff_const
  · refine ((tendstoNearM_of_isSupClose he (fun n => (hg n).1) contMDiff_const univ_mem h6).comp
      Complex.isOpen_slitPlane hlog Complex.one_mem_slitPlane).congr univ_mem
        (h7.mono fun n hn p _ => congrFun (hf n hn) p) fun p _ => ?_
    simp
  · filter_upwards [h7, h4 k] with n h8 h9
    have h10 : (fun p => Complex.exp (f n p * Complex.I)) = g n := funext fun p => by
      simpa [hf n h8, (hg n).2 p, Complex.log_im] using Complex.norm_mul_exp_arg_mul_I (g n p)
    rw [h10]
    exact h9.trans (min_le_left _ _)

end FurtherProofs.MonopoleKnot
