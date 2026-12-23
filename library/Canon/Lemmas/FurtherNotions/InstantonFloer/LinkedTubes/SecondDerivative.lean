/-
The derivative of the gradient of a perturbation from a quadratic approximation of its function.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.TermDerivative
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Second derivatives of perturbations

The derivative of the gradient of a perturbation is a symmetric operator.  Its quadratic form is
twice the quadratic part of the function.

## Main results

* `FurtherNotions.InstantonFloer.LinkedTubes.integral_inner_toFun_eq_zero`: the gradient.
* `FurtherNotions.InstantonFloer.LinkedTubes.integral_inner_deriv_self`: the quadratic form.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology NNReal
open Set Filter MeasureTheory FurtherProofs.InstantonKnot

noncomputable section

namespace FurtherNotions.InstantonFloer.LinkedTubes

private theorem tendsto_const_mul_abs (a : ℝ) :
    Tendsto (fun s : ℝ => a * |s|) (𝓝[≠] 0) (𝓝 0) := by
  simpa using ((continuous_const.mul continuous_abs).tendsto (0 : ℝ)).mono_left
    (nhdsWithin_le_nhds (s := {0}ᶜ)) (f := fun s : ℝ => a * |s|)

private theorem const_nonneg {f : ℝ → ℝ} {q C : ℝ}
    (h : ∀ s, |s| ≤ 1 → |f s - f 0 - s ^ 2 * q| ≤ C * |s| ^ 3) : 0 ≤ C := by
  simpa using (abs_nonneg _).trans (h 1 (by simp))

/-- The derivative from a quadratic approximation. -/
theorem eq_zero_of_abs_sub_le {f : ℝ → ℝ} {d q C : ℝ} (hf : HasDerivAt f d 0)
    (h : ∀ s, |s| ≤ 1 → |f s - f 0 - s ^ 2 * q| ≤ C * |s| ^ 3) : d = 0 := by
  refine tendsto_nhds_unique hf.tendsto_slope_zero
    (squeeze_zero_norm' (a := fun s => (|q| + C) * |s|) ?_ (tendsto_const_mul_abs _))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with s hs hs'
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hs'
  have h1 := h s hs'
  have h2 : 0 < |s| := abs_pos.2 hs
  have h3 : |f s - f 0| ≤ |s| ^ 2 * |q| + C * |s| ^ 3 := by
    have h4 := abs_add_le (f s - f 0 - s ^ 2 * q) (s ^ 2 * q)
    rw [sub_add_cancel, abs_mul, abs_pow] at h4
    linarith
  have h4 : C * |s| ^ 3 ≤ C * |s| ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h2.le hs' (by norm_num)) (const_nonneg h)
  rw [zero_add, norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, inv_mul_le_iff₀ h2]
  nlinarith

/-- A bound of the second derivative from a quadratic approximation. -/
private theorem le_two_mul_of_abs_sub_le {f f' : ℝ → ℝ} {d q C : ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hd : HasDerivAt f' d 0)
    (h : ∀ s, |s| ≤ 1 → |f s - f 0 - s ^ 2 * q| ≤ C * |s| ^ 3) : d ≤ 2 * q := by
  by_contra! hn
  set e := d - 2 * q with he
  have h1 (s : ℝ) : HasDerivAt (fun s => f s - s ^ 2 * (q + e / 4))
      (f' s - 2 * s * (q + e / 4)) s :=
    ((hf s).sub ((hasDerivAt_pow 2 s).mul_const (q + e / 4))).congr_deriv (by simp)
  have h2 : HasDerivAt (fun s => f' s - 2 * s * (q + e / 4)) (d - 2 * (q + e / 4)) 0 := by
    have h3 := hd.sub (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (q + e / 4))
    rw [mul_one] at h3
    exact h3
  have h3 := isLocalMin_of_deriv_deriv_pos (f := fun s => f s - s ^ 2 * (q + e / 4)) (x₀ := 0)
    (by rw [funext fun s => (h1 s).deriv, h2.deriv]; linarith)
    (by rw [(h1 0).deriv, eq_zero_of_abs_sub_le (hf 0) h]; simp) (h1 0).continuousAt
  have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), e / 4 ≤ C * |s| := by
    filter_upwards [h3.filter_mono nhdsWithin_le_nhds, Ioc_mem_nhdsGT zero_lt_one] with s hs hs'
    have h5 := (abs_le.1 (h s (abs_le.2 ⟨by linarith [hs'.1], hs'.2⟩))).2
    rw [abs_of_pos hs'.1] at h5 ⊢
    refine le_of_mul_le_mul_left (a := s ^ 2) ?_ (pow_pos hs'.1 2)
    nlinarith
  linarith [ge_of_tendsto ((tendsto_const_mul_abs C).mono_left (nhdsGT_le_nhdsNE 0)) h4]

/-- The second derivative from a quadratic approximation. -/
theorem eq_two_mul_of_abs_sub_le {f f' : ℝ → ℝ} {d q C : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s)
    (hd : HasDerivAt f' d 0) (h : ∀ s, |s| ≤ 1 → |f s - f 0 - s ^ 2 * q| ≤ C * |s| ^ 3) :
    d = 2 * q := by
  have h1 := le_two_mul_of_abs_sub_le (f := fun s => -f s) (f' := fun s => -f' s) (d := -d)
    (q := -q) (C := C) (fun s => (hf s).neg) hd.neg fun s hs => by
      rw [← abs_neg]
      convert h s hs using 2
      ring
  exact le_antisymm (le_two_mul_of_abs_sub_le hf hd h) (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [TopologicalSpace N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] in
private theorem deriv_line (A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (s : ℝ) :
    (fun x => deriv (fun s : ℝ => (A + s • a) x) s) = a := funext fun x =>
  (((hasDerivAt_id s).smul_const (a x)).const_add (A x)).deriv.trans (one_smul ℝ (a x))

omit [I.Boundaryless] [CompactSpace N] in
private theorem hasDerivAt_function_line (S : SliceTerm F) (hA : F.IsConnection A)
    (ha : F.IsConnection a) (s : ℝ) : HasDerivAt (fun s : ℝ => S.function (A + s • a))
      (∫ x, ⟪S.toFun (A + s • a) x, a x⟫ ∂T.volume) s := by
  simpa only [congrFun (deriv_line A a s)] using S.hasDerivAt_function s (hA.line ha)

omit [I.Boundaryless] [CompactSpace N] in
/-- **The gradient** is orthogonal to the directions in which the function is quadratic. -/
theorem integral_inner_toFun_eq_zero (S : SliceTerm F) (hA : F.IsConnection A)
    (ha : F.IsConnection a) {q C : ℝ} (h : ∀ s : ℝ, |s| ≤ 1 →
      |S.function (A + s • a) - S.function A - s ^ 2 * q| ≤ C * |s| ^ 3) :
    ∫ x, ⟪S.toFun A x, a x⟫ ∂T.volume = 0 := by
  have h1 := hasDerivAt_function_line S hA ha 0
  rw [zero_smul, add_zero] at h1
  exact eq_zero_of_abs_sub_le h1 fun s hs => by simpa using h s hs

/-- **The quadratic form** of the derivative of the gradient from a quadratic approximation of the
function. -/
theorem integral_inner_deriv_self (S : SliceTerm F) (hA : F.IsConnection A) (ha : F.IsConnection a)
    {q C : ℝ} (h : ∀ s : ℝ, |s| ≤ 1 →
      |S.function (A + s • a) - S.function A - s ^ 2 * q| ≤ C * |s| ^ 3) :
    ∫ x, ⟪S.deriv A a x, a x⟫ ∂T.volume = 2 * q := by
  have hi {c : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hc : F.IsConnection c) :
      Integrable (fun x => ⟪c x, a x⟫) T.volume :=
    (hc.1.contMDiff_inner ha.1).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs (s : ℝ) := (hA.line ha).isConnection s
  obtain ⟨R, hR⟩ := ha.1.exists_orderSize_le 0
  have hb (s : ℝ) (x : N) : ‖⟪S.deriv (A + s • a) a x, a x⟫‖ ≤ R * S.bound * R := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ (enorm_le_coe.1 (hR x)) (norm_nonneg _)
      (by positivity))
    have h1 : ‖S.deriv (A + s • a) a x‖ₑ ≤ (R * S.bound : ℝ≥0) := by
      refine (S.enorm_deriv_le x (hs s) ha).trans ((S.majorant.mono (h := fun _ => R * 1)
        (fun y => (hR y).trans_eq (mul_one _).symm) x).trans ?_)
      rw [S.majorant.smul R measurable_const, ENNReal.coe_mul]
      exact mul_le_mul_right (S.majorant_one_le x) _
    exact enorm_le_coe.1 h1
  refine eq_two_mul_of_abs_sub_le (f := fun s => S.function (A + s • a))
    (f' := fun s => ∫ x, ⟪S.toFun (A + s • a) x, a x⟫ ∂T.volume) (C := C)
    (hasDerivAt_function_line S hA ha) ?_ fun s hs => by simpa using h s hs
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    (bound := fun _ => R * S.bound * R) (F' := fun s x => ⟪S.deriv (A + s • a) a x, a x⟫)
    univ_mem (.of_forall fun s => (hi (SliceTerm.isConnection (hs s))).1)
    (hi (SliceTerm.isConnection (hs 0))) (hi (SliceTerm.isConnection_deriv (hs 0) ha)).1
    (ae_of_all _ fun x s _ => hb s x)
    (continuous_const.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun x s _ => ?_)).2).congr_deriv (by simp)
  have h3 := S.hasDerivAt s x (hA.line ha)
  rw [deriv_line] at h3
  simpa using h3.inner ℝ (hasDerivAt_const s (a x))

end FurtherNotions.InstantonFloer.LinkedTubes
