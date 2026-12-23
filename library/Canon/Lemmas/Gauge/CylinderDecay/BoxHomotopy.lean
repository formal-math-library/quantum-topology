/-
Primitives of one-forms on coordinate boxes by axis integrals averaged over the base point.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Integral
import Canon.Lemmas.Analysis.ParametricInterval
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The homotopy operator of a coordinate box

On a box of `ℝ³` a one-form has the primitive that is the mean over the base point of its
integrals along paths following the three axes.  Both the primitive and the failure of its
differential to equal the form are bounded in `L²`, by the form and by its rotation.

## Main results

* `Gauge.CylinderDecay.exists_box_primitive`: the bounded approximate primitive.
* `Gauge.CylinderDecay.exists_box_poincare`: the Poincaré inequality of a box.
-/

open scoped RealInnerProductSpace ContDiff Topology
open Filter Set MeasureTheory Function

noncomputable section

namespace Gauge.CylinderDecay

variable {i j : Fin 3} {L R : ℝ} {f g : Coord → Fib} {x : Coord} {lo hi : Coord}

/-- The mean of `f` over the `i`-th coordinate in `[L, R]`. -/
def axisMean (i : Fin 3) (L R : ℝ) (f : Coord → Fib) (x : Coord) : Fib :=
  (R - L)⁻¹ • ∫ t in L..R, f (update x i t)

/-- The mean over the base point `b` in `[L, R]` of the integral of `f` along the `i`-th axis from
`b` to the point. -/
def axisPrimitive (i : Fin 3) (L R : ℝ) (f : Coord → Fib) (x : Coord) : Fib :=
  (R - L)⁻¹ • ∫ b in L..R, ∫ t in b..x i, f (update x i t)

/-- A partial derivative is a derivative along a coordinate line. -/
theorem hasDerivAt_update_pd (hf : Differentiable ℝ f) (x : Coord) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => f (update x i s)) (pd i f (update x i t)) t :=
  (hf (update x i t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)

/-- A partial derivative read off the coordinate line. -/
theorem pd_eq_deriv_update (hf : Differentiable ℝ f) (x : Coord) (i : Fin 3) :
    pd i f x = deriv (fun s => f (update x i s)) (x i) := by
  rw [(hasDerivAt_update_pd hf x i (x i)).deriv, update_eq_self]

/-- Replacing a coordinate is smooth in the point and the new value. -/
theorem contDiff_update_coord (i : Fin 3) :
    ContDiff ℝ ∞ fun p : Coord × ℝ => update p.1 i p.2 := by
  refine contDiff_pi.2 fun k => ?_
  rcases eq_or_ne k i with h | h
  · subst h
    simpa using contDiff_snd
  · simp only [update_of_ne h]
    exact (contDiff_apply ℝ ℝ k).comp contDiff_fst

/-- Partial derivatives pass under an integral with a smooth integrand. -/
theorem pd_intervalIntegral {h : Coord × ℝ → Fib} (hh : ContDiff ℝ ∞ h) (j : Fin 3) (x : Coord) :
    pd j (fun y => ∫ t in L..R, h (y, t)) x = ∫ t in L..R, pd j (fun y => h (y, t)) x := by
  have hd : Continuous fun t : ℝ =>
      (fderiv ℝ h (x, t)).comp (ContinuousLinearMap.inl ℝ Coord ℝ) :=
    ((hh.continuous_fderiv (by simp)).comp (by fun_prop)).clm_comp continuous_const
  rw [pd, (ParametricInterval.hasFDerivAt_integral isOpen_univ
    (hh.contDiffOn.of_le (by simp)) (mem_univ x)).fderiv,
    ContinuousLinearMap.intervalIntegral_apply (hd.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h1 := (hh.differentiable (by simp) (x, t)).hasFDerivAt
  exact congrArg (· (Pi.single j 1))
    (HasFDerivAt.comp x h1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv.symm

/-- An axis mean of a smooth function is smooth. -/
theorem contDiff_axisMean (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (axisMean i L R f) :=
  (contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral (a := L) (b := R) isOpen_univ
    (hf.comp (contDiff_update_coord i)).contDiffOn)).const_smul _

/-- The integral along an axis in the unit parameter. -/
theorem intervalIntegral_update_eq (x : Coord) (b : ℝ) (f : Coord → Fib) :
    ∫ t in b..x i, f (update x i t) =
      ∫ s in (0 : ℝ)..1, (x i - b) • f (update x i (b + (x i - b) * s)) := by
  rw [intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_add_mul (fun t => f (update x i t))]
  simp

/-- The integrand of an axis primitive in unit parameters is smooth. -/
theorem contDiff_axisIntegrand (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ fun p : (Coord × ℝ) × ℝ =>
      (p.1.1 i - p.1.2) • f (update p.1.1 i (p.1.2 + (p.1.1 i - p.1.2) * p.2)) := by
  have h1 : ContDiff ℝ ∞ fun p : (Coord × ℝ) × ℝ => p.1.1 :=
    contDiff_fst.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : (Coord × ℝ) × ℝ => p.1.2 :=
    contDiff_snd.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : (Coord × ℝ) × ℝ => p.1.1 i - p.1.2 :=
    ((contDiff_apply ℝ ℝ i).comp h1).sub h2
  exact h3.smul (hf.comp ((contDiff_update_coord i).comp
    (h1.prodMk (h2.add (h3.mul contDiff_snd)))))

/-- The inner integral of an axis primitive is smooth in the point and the base point. -/
theorem contDiff_axisInner (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ fun p : Coord × ℝ => ∫ t in p.2..p.1 i, f (update p.1 i t) := by
  have h := contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral (a := 0) (b := 1)
    isOpen_univ (contDiff_axisIntegrand hf i).contDiffOn)
  convert h using 2 with p
  exact intervalIntegral_update_eq p.1 p.2 f

/-- An axis primitive of a smooth function is smooth. -/
theorem contDiff_axisPrimitive (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (axisPrimitive i L R f) :=
  (contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral (a := L) (b := R) isOpen_univ
    (contDiff_axisInner hf i).contDiffOn)).const_smul _

/-- An axis mean commutes with the derivatives along the other axes. -/
theorem pd_axisMean_of_ne (hf : ContDiff ℝ ∞ f) (hij : j ≠ i) (x : Coord) :
    pd j (axisMean i L R f) x = axisMean i L R (pd j f) x := by
  have h1 : ContDiff ℝ ∞ fun p : Coord × ℝ => f (update p.1 i p.2) :=
    hf.comp (contDiff_update_coord i)
  have hd : DifferentiableAt ℝ (fun y => ∫ t in L..R, f (update y i t)) x :=
    ((contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral isOpen_univ
      h1.contDiffOn)).differentiable (by simp)) x
  show fderiv ℝ (fun y => (R - L)⁻¹ • ∫ t in L..R, f (update y i t)) x _ = _
  rw [fderiv_fun_const_smul hd, axisMean, smul_apply]
  congr 1
  refine (pd_intervalIntegral h1 j x).trans (intervalIntegral.integral_congr fun t _ => ?_)
  show pd j (fun y => f (update y i t)) x = pd j f (update x i t)
  have h2 : ContDiff ℝ ∞ fun y => f (update y i t) :=
    h1.comp (contDiff_id.prodMk contDiff_const)
  rw [pd_eq_deriv_update (h2.differentiable (by simp)) x j,
    pd_eq_deriv_update (hf.differentiable (by simp)) (update x i t) j, update_of_ne hij]
  simp_rw [update_comm hij.symm]

/-- An axis mean does not depend on its coordinate. -/
theorem pd_axisMean_self (hf : ContDiff ℝ ∞ f) (x : Coord) :
    pd i (axisMean i L R f) x = 0 := by
  rw [pd_eq_deriv_update ((contDiff_axisMean hf).differentiable (by simp)) x i]
  simp [axisMean, update_idem]

/-- An axis primitive differentiates back to the function along its axis. -/
theorem pd_axisPrimitive_self (hf : ContDiff ℝ ∞ f) (hLR : L < R) (x : Coord) :
    pd i (axisPrimitive i L R f) x = f x := by
  set g : ℝ → Fib := fun t => f (update x i t) with hg
  have hgc : Continuous g :=
    hf.continuous.comp (continuous_const.update i continuous_id)
  set G : ℝ → Fib := fun y => ∫ t in L..y, g t with hG
  have hGd : ∀ y, HasDerivAt G (g y) y := fun y => hgc.integral_hasStrictDerivAt L y |>.hasDerivAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun y => (hGd y).continuousAt
  have he : (fun y => axisPrimitive i L R f (update x i y)) =
      fun y => G y - (R - L)⁻¹ • ∫ b in L..R, G b := by
    funext y
    simp only [axisPrimitive, update_self, update_idem]
    have hb : ∀ b, ∫ t in b..y, f (update x i t) = G y - G b := fun b =>
      (intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable _ _)
        (hgc.intervalIntegrable _ _)).symm
    simp only [hb]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hGc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_sub, smul_smul,
      inv_mul_cancel₀ (sub_ne_zero.2 hLR.ne'), one_smul]
  rw [pd_eq_deriv_update ((contDiff_axisPrimitive hf).differentiable (by simp)) x i, he,
    ((hGd (x i)).sub_const _).deriv, hg]
  simp

/-- An axis primitive commutes with the derivatives along the other axes. -/
theorem pd_axisPrimitive_of_ne (hf : ContDiff ℝ ∞ f) (hij : j ≠ i) (x : Coord) :
    pd j (axisPrimitive i L R f) x = axisPrimitive i L R (pd j f) x := by
  have h1 := contDiff_axisInner hf i
  have hd : DifferentiableAt ℝ (fun y => ∫ b in L..R, ∫ t in b..y i, f (update y i t)) x :=
    ((contDiffOn_univ.1 (ParametricInterval.contDiffOn_integral isOpen_univ
      h1.contDiffOn)).differentiable (by simp)) x
  show fderiv ℝ (fun y => (R - L)⁻¹ • ∫ b in L..R, ∫ t in b..y i, f (update y i t)) x _ = _
  rw [fderiv_fun_const_smul hd, axisPrimitive, smul_apply]
  congr 1
  refine (pd_intervalIntegral h1 j x).trans (intervalIntegral.integral_congr fun b _ => ?_)
  have h2 : ContDiff ℝ ∞ fun p : Coord × ℝ =>
      (p.1 i - b) • f (update p.1 i (b + (p.1 i - b) * p.2)) :=
    (contDiff_axisIntegrand hf i).comp
      ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  show pd j (fun y => ∫ t in b..y i, f (update y i t)) x = ∫ t in b..x i, pd j f (update x i t)
  rw [intervalIntegral_update_eq x b (pd j f)]
  simp only [intervalIntegral_update_eq _ b f]
  refine (pd_intervalIntegral h2 j x).trans (intervalIntegral.integral_congr fun s _ => ?_)
  show pd j (fun y => (y i - b) • f (update y i (b + (y i - b) * s))) x = _
  have h3 : ContDiff ℝ ∞ fun y : Coord => (y i - b) • f (update y i (b + (y i - b) * s)) :=
    h2.comp (contDiff_id.prodMk contDiff_const)
  rw [pd_eq_deriv_update (h3.differentiable (by simp)) x j,
    pd_eq_deriv_update (hf.differentiable (by simp)) _ j, update_of_ne hij]
  simp only [update_of_ne hij.symm, update_comm hij.symm]
  have h4 := (hasDerivAt_update_pd (hf.differentiable (by simp))
    (update x i (b + (x i - b) * s)) j (x j)).differentiableAt
  simp only [update_comm hij.symm] at h4
  exact deriv_fun_const_smul _ h4

/-- The fundamental theorem of calculus for an axis primitive. -/
theorem axisPrimitive_pd_self (hf : ContDiff ℝ ∞ f) (hLR : L < R) (x : Coord) :
    axisPrimitive i L R (pd i f) x = f x - axisMean i L R f x := by
  have hc : Continuous fun b => f (update x i b) :=
    hf.continuous.comp (continuous_const.update i continuous_id)
  have hc' : Continuous fun b => pd i f (update x i b) :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_const.update i continuous_id)
  have he : ∀ b, ∫ t in b..x i, pd i f (update x i t) = f x - f (update x i b) := fun b => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_update_pd (hf.differentiable (by simp)) x i t)
      (hc'.intervalIntegrable _ _), update_eq_self]
  simp only [axisPrimitive, axisMean, he]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_sub, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.2 hLR.ne'), one_smul]

/-- Axis means respect differences. -/
theorem axisMean_sub (hf : Continuous f) (hg : Continuous g) (x : Coord) :
    axisMean i L R (fun y => f y - g y) x = axisMean i L R f x - axisMean i L R g x := by
  have hu : Continuous fun t => update x i t := continuous_const.update i continuous_id
  have h1 : IntervalIntegrable (fun t => f (update x i t)) volume L R :=
    (hf.comp hu).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t => g (update x i t)) volume L R :=
    (hg.comp hu).intervalIntegrable _ _
  simp only [axisMean]
  rw [intervalIntegral.integral_sub h1 h2, smul_sub]

/-- Axis primitives respect differences. -/
theorem axisPrimitive_sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Coord) :
    axisPrimitive i L R (fun y => f y - g y) x =
      axisPrimitive i L R f x - axisPrimitive i L R g x := by
  have hu : Continuous fun t => update x i t := continuous_const.update i continuous_id
  simp only [axisPrimitive]
  have he : ∀ b, ∫ t in b..x i, (f (update x i t) - g (update x i t)) =
      (∫ t in b..x i, f (update x i t)) - ∫ t in b..x i, g (update x i t) := fun b =>
    intervalIntegral.integral_sub ((hf.continuous.comp hu).intervalIntegrable _ _)
      ((hg.continuous.comp hu).intervalIntegrable _ _)
  simp only [he]
  rw [intervalIntegral.integral_sub, smul_sub]
  exacts [((contDiff_axisInner hf i).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _,
    ((contDiff_axisInner hg i).continuous.comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _]

/-- The square of an integral over an interval is at most the length times the integral of the
square. -/
theorem sq_intervalIntegral_le {h : ℝ → ℝ} (hh : Continuous h) (hLR : L < R) :
    (∫ t in L..R, h t) ^ 2 ≤ (R - L) * ∫ t in L..R, h t ^ 2 := by
  have hl : 0 < R - L := sub_pos.2 hLR
  set m := (∫ t in L..R, h t) / (R - L) with hm
  have h0 : 0 ≤ ∫ t in L..R, (h t - m) ^ 2 :=
    intervalIntegral.integral_nonneg hLR.le fun t _ => sq_nonneg _
  have he : ∫ t in L..R, (h t - m) ^ 2 =
      (∫ t in L..R, h t ^ 2) - 2 * m * (∫ t in L..R, h t) + (R - L) * m ^ 2 := by
    have : (fun t => (h t - m) ^ 2) = fun t => h t ^ 2 - 2 * m * h t + m ^ 2 := by
      funext t; ring
    rw [this, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] <;>
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hP : (∫ t in L..R, h t) = m * (R - L) := by rw [hm]; field_simp
  rw [he, hP] at h0
  rw [hP]
  nlinarith

/-- An axis primitive is bounded by the integral of the norm over the whole interval. -/
theorem norm_axisPrimitive_sq_le (hf : Continuous f) (hLR : L < R) (hx : x i ∈ Icc L R) :
    ‖axisPrimitive i L R f x‖ ^ 2 ≤ (R - L) * ∫ t in L..R, ‖f (update x i t)‖ ^ 2 := by
  have hc : Continuous fun t => ‖f (update x i t)‖ :=
    (hf.comp (continuous_const.update i continuous_id)).norm
  have hb : ∀ b ∈ uIoc L R,
      ‖∫ t in b..x i, f (update x i t)‖ ≤ ∫ t in L..R, ‖f (update x i t)‖ := by
    intro b hb
    rw [uIoc_of_le hLR.le] at hb
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    rw [intervalIntegral.integral_of_le hLR.le]
    exact setIntegral_mono_set hc.integrableOn_Ioc (ae_of_all _ fun t => norm_nonneg _)
      (LE.le.eventuallyLE (Ioc_subset_Ioc (le_min hb.1.le hx.1) (max_le hb.2 hx.2)))
  have h1 : ‖axisPrimitive i L R f x‖ ≤ ∫ t in L..R, ‖f (update x i t)‖ := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [axisPrimitive, norm_smul, Real.norm_eq_abs, abs_inv]
    rw [mul_comm _ |R - L|] at this
    exact inv_mul_le_of_le_mul₀ (abs_nonneg _)
      (intervalIntegral.integral_nonneg hLR.le fun t _ => norm_nonneg _) this
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sq_intervalIntegral_le hc hLR)

/-- An axis mean is bounded by the mean of the square of the norm. -/
theorem norm_axisMean_sq_le (hf : Continuous f) (hLR : L < R) (x : Coord) :
    ‖axisMean i L R f x‖ ^ 2 ≤ (R - L)⁻¹ * ∫ t in L..R, ‖f (update x i t)‖ ^ 2 := by
  have hc : Continuous fun t => ‖f (update x i t)‖ :=
    (hf.comp (continuous_const.update i continuous_id)).norm
  have hl : 0 < R - L := sub_pos.2 hLR
  rw [axisMean, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl), mul_pow]
  calc (R - L)⁻¹ ^ 2 * ‖∫ t in L..R, f (update x i t)‖ ^ 2
      ≤ (R - L)⁻¹ ^ 2 * ((R - L) * ∫ t in L..R, ‖f (update x i t)‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (sq_intervalIntegral_le hc hLR))
          (by positivity)
        exact pow_le_pow_left₀ (norm_nonneg _)
          (intervalIntegral.norm_integral_le_integral_norm hLR.le) 2
    _ = _ := by field_simp

/-- Fubini's theorem on a box, one coordinate singled out. -/
theorem setIntegral_box_eq {F : Coord → ℝ} (hF : Continuous F) (i : Fin 3) :
    ∫ x in Icc lo hi, F x = ∫ y in Icc (i.removeNth lo) (i.removeNth hi),
      ∫ s in Icc (lo i) (hi i), F (i.insertNth s y) := by
  set e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm with he
  have he' : ∀ p : ℝ × (Fin 2 → ℝ), e p = i.insertNth p.1 p.2 := fun p => by
    simp [he, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hmp : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm _
  have hset : e ⁻¹' Icc lo hi =
      Icc (lo i) (hi i) ×ˢ Icc (i.removeNth lo) (i.removeNth hi) := by
    ext p
    simp only [mem_preimage, he', mem_prod, Fin.insertNth_mem_Icc]
    rfl
  have hc : Continuous fun p : ℝ × (Fin 2 → ℝ) => F (i.insertNth p.1 p.2) :=
    hF.comp (Continuous.finInsertNth (A := fun _ => ℝ) i continuous_fst continuous_snd)
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding F, hset]
  simp only [he']
  have hint : IntegrableOn (fun p : ℝ × (Fin 2 → ℝ) => F (i.insertNth p.1 p.2))
      (Icc (lo i) (hi i) ×ˢ Icc (i.removeNth lo) (i.removeNth hi)) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hint]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  exact hint

/-- Averaging over a coordinate keeps integrals over the box. -/
theorem setIntegral_box_axis {F : Coord → ℝ} (hF : Continuous F) (h : lo i < hi i) :
    ∫ x in Icc lo hi, ∫ t in lo i..hi i, F (update x i t) =
      (hi i - lo i) * ∫ x in Icc lo hi, F x := by
  have hc : Continuous fun x : Coord => ∫ t in lo i..hi i, F (update x i t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => F (update x i t)) (hF.comp (contDiff_update_coord i).continuous) _ _
  rw [setIntegral_box_eq hc i, setIntegral_box_eq hF i, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Fin.update_insertNth]
  rw [setIntegral_const, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, intervalIntegral.integral_of_le h.le,
    integral_Icc_eq_integral_Ioc]

/-- A bound for the axis operators of a box. -/
def boxBound (lo hi : Coord) : ℝ :=
  1 + (∑ i, |hi i - lo i|) ^ 2

/-- The bound of a box is at least one. -/
theorem one_le_boxBound : 1 ≤ boxBound lo hi := by
  simp only [boxBound, le_add_iff_nonneg_right]
  positivity

/-- Axis primitives are bounded in `L²` of the box. -/
theorem integral_axisPrimitive_sq_le (hf : ContDiff ℝ ∞ f) (h : ∀ i, lo i < hi i) (i : Fin 3) :
    ∫ x in Icc lo hi, ‖axisPrimitive i (lo i) (hi i) f x‖ ^ 2 ≤
      boxBound lo hi * ∫ x in Icc lo hi, ‖f x‖ ^ 2 := by
  have hc : Continuous fun x => ‖f x‖ ^ 2 := hf.continuous.norm.pow 2
  calc ∫ x in Icc lo hi, ‖axisPrimitive i (lo i) (hi i) f x‖ ^ 2
      ≤ ∫ x in Icc lo hi, (hi i - lo i) * ∫ t in lo i..hi i, ‖f (update x i t)‖ ^ 2 := by
        refine setIntegral_mono_on
          ((contDiff_axisPrimitive hf).continuous.norm.pow 2).integrableOn_Icc ?_
          measurableSet_Icc fun x hx =>
            norm_axisPrimitive_sq_le hf.continuous (h i) ⟨hx.1 i, hx.2 i⟩
        exact (continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun x t => ‖f (update x i t)‖ ^ 2)
            (hc.comp (contDiff_update_coord i).continuous) _ _)).integrableOn_Icc
    _ = (hi i - lo i) ^ 2 * ∫ x in Icc lo hi, ‖f x‖ ^ 2 := by
        rw [integral_const_mul, setIntegral_box_axis hc (h i)]; ring
    _ ≤ boxBound lo hi * ∫ x in Icc lo hi, ‖f x‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => by positivity)
        have h1 : |hi i - lo i| ≤ ∑ k, |hi k - lo k| :=
          Finset.single_le_sum (f := fun k => |hi k - lo k|) (fun k _ => abs_nonneg _)
            (Finset.mem_univ i)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        simp only [boxBound]
        linarith

/-- Axis means are contractions of `L²` of the box. -/
theorem integral_axisMean_sq_le (hf : ContDiff ℝ ∞ f) (h : ∀ i, lo i < hi i) (i : Fin 3) :
    ∫ x in Icc lo hi, ‖axisMean i (lo i) (hi i) f x‖ ^ 2 ≤ ∫ x in Icc lo hi, ‖f x‖ ^ 2 := by
  have hc : Continuous fun x => ‖f x‖ ^ 2 := hf.continuous.norm.pow 2
  calc ∫ x in Icc lo hi, ‖axisMean i (lo i) (hi i) f x‖ ^ 2
      ≤ ∫ x in Icc lo hi, (hi i - lo i)⁻¹ * ∫ t in lo i..hi i, ‖f (update x i t)‖ ^ 2 := by
        refine setIntegral_mono_on
          ((contDiff_axisMean hf).continuous.norm.pow 2).integrableOn_Icc ?_
          measurableSet_Icc fun x _ => norm_axisMean_sq_le hf.continuous (h i) x
        exact (continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun x t => ‖f (update x i t)‖ ^ 2)
            (hc.comp (contDiff_update_coord i).continuous) _ _)).integrableOn_Icc
    _ = _ := by
        rw [integral_const_mul, setIntegral_box_axis hc (h i), ← mul_assoc,
          inv_mul_cancel₀ (sub_ne_zero.2 (h i).ne'), one_mul]

/-- The square of the norm of a sum is at most twice the sum of the squares. -/
theorem norm_add_sq_le_two (v w : Fib) : ‖v + w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2).trans
    (by nlinarith [sq_nonneg (‖v‖ - ‖w‖)])

/-- The integral of the square of a sum over a box. -/
theorem integral_add_sq_le (hf : Continuous f) (hg : Continuous g) :
    ∫ x in Icc lo hi, ‖f x + g x‖ ^ 2 ≤
      2 * (∫ x in Icc lo hi, ‖f x‖ ^ 2) + 2 * ∫ x in Icc lo hi, ‖g x‖ ^ 2 := by
  have h1 : Continuous fun x => 2 * ‖f x‖ ^ 2 := by fun_prop
  have h2 : Continuous fun x => 2 * ‖g x‖ ^ 2 := by fun_prop
  have h3 : Continuous fun x => ‖f x + g x‖ ^ 2 := by fun_prop
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add h1.integrableOn_Icc h2.integrableOn_Icc]
  exact setIntegral_mono_on h3.integrableOn_Icc (h1.fun_add h2).integrableOn_Icc measurableSet_Icc
    fun x _ => norm_add_sq_le_two (f x) (g x)

/-- A function all of whose partial derivatives vanish is constant. -/
theorem eq_of_pd_eq_zero (hf : Differentiable ℝ f) (h : ∀ i x, pd i f x = 0) (x y : Coord) :
    f x = f y := by
  refine is_const_of_fderiv_eq_zero hf (fun z => ?_) x y
  refine ContinuousLinearMap.coe_injective
    (LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_)
  simpa [pd] using h k z

/-- A one-form on a box is, up to its rotation, the differential of a function bounded by it. -/
theorem exists_box_primitive {lo hi : Coord} (h : ∀ i, lo i < hi i) :
    ∃ C : ℝ, ∀ (u : Fin 3 → Coord → Fib), (∀ i, ContDiff ℝ ∞ (u i)) →
      ∃ ξ : Coord → Fib, ContDiff ℝ ∞ ξ ∧
        (∫ x in Icc lo hi, ‖ξ x‖ ^ 2) ≤ C * ∫ x in Icc lo hi, ∑ i, ‖u i x‖ ^ 2 ∧
        (∑ i, ∫ x in Icc lo hi, ‖pd i ξ x - u i x‖ ^ 2) ≤
          C * ∑ i, ∫ x in Icc lo hi, ‖pd (i + 1) (u (i + 2)) x - pd (i + 2) (u (i + 1)) x‖ ^ 2 := by
  refine ⟨8 * boxBound lo hi, fun u hu => ?_⟩
  set M := boxBound lo hi
  have hM : 0 ≤ M := zero_le_one.trans one_le_boxBound
  let J : Fin 3 → (Coord → Fib) → Coord → Fib := fun i f => axisPrimitive i (lo i) (hi i) f
  let A : Fin 3 → (Coord → Fib) → Coord → Fib := fun i f => axisMean i (lo i) (hi i) f
  have hJ : ∀ i f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (J i f) := fun i f hf => contDiff_axisPrimitive hf
  have hA : ∀ i f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (A i f) := fun i f hf => contDiff_axisMean hf
  have hJi : ∀ i f, ContDiff ℝ ∞ f →
      ∫ x in Icc lo hi, ‖J i f x‖ ^ 2 ≤ M * ∫ x in Icc lo hi, ‖f x‖ ^ 2 :=
    fun i f hf => integral_axisPrimitive_sq_le hf h i
  have hAi : ∀ i f, ContDiff ℝ ∞ f →
      ∫ x in Icc lo hi, ‖A i f x‖ ^ 2 ≤ ∫ x in Icc lo hi, ‖f x‖ ^ 2 :=
    fun i f hf => integral_axisMean_sq_le hf h i
  let r : Fin 3 → Coord → Fib := fun i x => pd (i + 1) (u (i + 2)) x - pd (i + 2) (u (i + 1)) x
  have hr : ∀ i, ContDiff ℝ ∞ (r i) := fun i =>
    (contDiff_pd (hu _) _).sub (contDiff_pd (hu _) _)
  have d0 : ContDiff ℝ ∞ (J 0 (A 1 (A 2 (u 0)))) := hJ _ _ (hA _ _ (hA _ _ (hu 0)))
  have d1 : ContDiff ℝ ∞ (J 1 (A 2 (u 1))) := hJ _ _ (hA _ _ (hu 1))
  have d2 : ContDiff ℝ ∞ (J 2 (u 2)) := hJ _ _ (hu 2)
  let ξ : Coord → Fib := fun x => J 0 (A 1 (A 2 (u 0))) x + J 1 (A 2 (u 1)) x + J 2 (u 2) x
  refine ⟨ξ, (d0.add d1).add d2, ?_, ?_⟩
  · have hint : ∀ i, IntegrableOn (fun x => ‖u i x‖ ^ 2) (Icc lo hi) := fun i =>
      ((hu i).continuous.norm.pow 2).integrableOn_Icc
    rw [integral_finsetSum _ fun i _ => hint i, Fin.sum_univ_three]
    have n : ∀ i, 0 ≤ ∫ x in Icc lo hi, ‖u i x‖ ^ 2 := fun i =>
      integral_nonneg fun x => by positivity
    have e0 := (hJi 0 _ (hA _ _ (hA _ _ (hu 0)))).trans (mul_le_mul_of_nonneg_left
      ((hAi 1 _ (hA _ _ (hu 0))).trans (hAi 2 _ (hu 0))) hM)
    have e1 := (hJi 1 _ (hA _ _ (hu 1))).trans (mul_le_mul_of_nonneg_left (hAi 2 _ (hu 1)) hM)
    have e2 := hJi 2 _ (hu 2)
    have s1 := integral_add_sq_le (lo := lo) (hi := hi) (d0.continuous.add d1.continuous)
      d2.continuous
    have s2 := integral_add_sq_le (lo := lo) (hi := hi) d0.continuous d1.continuous
    have m0 := mul_nonneg hM (n 0)
    have m1 := mul_nonneg hM (n 1)
    have m2 := mul_nonneg hM (n 2)
    simp only [Pi.add_apply] at s1
    simp only [ξ]
    nlinarith
  · have q2 : ∀ x, pd 2 ξ x = u 2 x := by
      intro x
      have z0' : pd 2 (A 2 (u 0)) = fun _ => 0 := funext fun z => pd_axisMean_self (hu 0) z
      have z0 : pd 2 (A 1 (A 2 (u 0))) = fun _ => 0 := by
        funext y
        rw [pd_axisMean_of_ne (hA _ _ (hu 0)) (by decide) y, z0']
        simp [axisMean]
      have z1 : pd 2 (A 2 (u 1)) = fun _ => 0 := funext fun z => pd_axisMean_self (hu 1) z
      simp only [ξ]
      rw [pd_add ((d0.add d1).differentiable (by simp) x) (d2.differentiable (by simp) x),
        pd_add (d0.differentiable (by simp) x) (d1.differentiable (by simp) x),
        pd_axisPrimitive_of_ne (hA _ _ (hA _ _ (hu 0))) (by decide) x,
        pd_axisPrimitive_of_ne (hA _ _ (hu 1)) (by decide) x,
        pd_axisPrimitive_self (hu 2) (h 2) x, z0, z1]
      simp [axisPrimitive]
    have q1 : ∀ x, pd 1 ξ x - u 1 x = J 2 (r 0) x := by
      intro x
      have z0 : pd 1 (A 1 (A 2 (u 0))) = fun _ => 0 :=
        funext fun z => pd_axisMean_self (hA _ _ (hu 0)) z
      simp only [ξ, r, J, zero_add]
      rw [pd_add ((d0.add d1).differentiable (by simp) x) (d2.differentiable (by simp) x),
        pd_add (d0.differentiable (by simp) x) (d1.differentiable (by simp) x),
        pd_axisPrimitive_of_ne (hA _ _ (hA _ _ (hu 0))) (by decide) x,
        pd_axisPrimitive_self (hA _ _ (hu 1)) (h 1) x,
        pd_axisPrimitive_of_ne (hu 2) (by decide) x, z0,
        axisPrimitive_sub (contDiff_pd (hu 2) 1) (contDiff_pd (hu 1) 2),
        axisPrimitive_pd_self (hu 1) (h 2) x]
      simp [axisPrimitive, A]
      abel
    have y1 : pd 0 (A 2 (u 1)) = axisMean 2 (lo 2) (hi 2) (pd 0 (u 1)) :=
      funext fun y => pd_axisMean_of_ne (hu 1) (by decide) y
    have y2 : pd 1 (A 2 (u 0)) = axisMean 2 (lo 2) (hi 2) (pd 1 (u 0)) :=
      funext fun y => pd_axisMean_of_ne (hu 0) (by decide) y
    have y3 : (axisMean 2 (lo 2) (hi 2) fun x => pd 0 (u 1) x - pd 1 (u 0) x) = fun y =>
        axisMean 2 (lo 2) (hi 2) (pd 0 (u 1)) y - axisMean 2 (lo 2) (hi 2) (pd 1 (u 0)) y :=
      funext fun y =>
        axisMean_sub (contDiff_pd (hu 1) 0).continuous (contDiff_pd (hu 0) 1).continuous y
    have q0 : ∀ x, pd 0 ξ x - u 0 x = J 1 (A 2 (r 2)) x + (-J 2 (r 1) x) := by
      intro x
      simp only [ξ, r, J, A, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
      rw [pd_add ((d0.add d1).differentiable (by simp) x) (d2.differentiable (by simp) x),
        pd_add (d0.differentiable (by simp) x) (d1.differentiable (by simp) x),
        pd_axisPrimitive_self (hA _ _ (hA _ _ (hu 0))) (h 0) x,
        pd_axisPrimitive_of_ne (hA _ _ (hu 1)) (by decide) x,
        pd_axisPrimitive_of_ne (hu 2) (by decide) x,
        axisPrimitive_sub (contDiff_pd (hu 0) 2) (contDiff_pd (hu 2) 0),
        axisPrimitive_pd_self (hu 0) (h 2) x,
        y1, y3,
        axisPrimitive_sub (contDiff_axisMean (contDiff_pd (hu 1) 0))
          (contDiff_axisMean (contDiff_pd (hu 0) 1)),
        ← y2, axisPrimitive_pd_self (hA _ _ (hu 0)) (h 1) x]
      simp only [A]
      abel
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [q0, q1, q2, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, integral_zero, add_zero]
    have e0 := integral_add_sq_le (lo := lo) (hi := hi)
      (hJ 1 _ (hA 2 _ (hr 2))).continuous (hJ 2 _ (hr 1)).continuous.fun_neg
    simp only [norm_neg] at e0
    have e1 := (hJi 1 _ (hA 2 _ (hr 2))).trans (mul_le_mul_of_nonneg_left (hAi 2 _ (hr 2)) hM)
    have e2 := hJi 2 _ (hr 1)
    have e3 := hJi 2 _ (hr 0)
    have n : ∀ i, 0 ≤ M * ∫ x in Icc lo hi, ‖r i x‖ ^ 2 := fun i =>
      mul_nonneg hM (integral_nonneg fun x => by positivity)
    change _ ≤ 8 * M * ((∫ x in Icc lo hi, ‖r 0 x‖ ^ 2) + (∫ x in Icc lo hi, ‖r 1 x‖ ^ 2) +
      ∫ x in Icc lo hi, ‖r 2 x‖ ^ 2)
    nlinarith [n 0, n 1, n 2]

/-- The Poincaré inequality of a box. -/
theorem exists_box_poincare {lo hi : Coord} (h : ∀ i, lo i < hi i) :
    ∃ C : ℝ, ∀ k : Coord → Fib, ContDiff ℝ ∞ k →
      ∃ z : Fib, (∫ x in Icc lo hi, ‖k x - z‖ ^ 2) ≤
        C * ∑ i, ∫ x in Icc lo hi, ‖pd i k x‖ ^ 2 := by
  refine ⟨8 * boxBound lo hi, fun k hk => ?_⟩
  set M := boxBound lo hi
  have hM : 0 ≤ M := zero_le_one.trans one_le_boxBound
  have a2 : ContDiff ℝ ∞ (axisMean 2 (lo 2) (hi 2) k) := contDiff_axisMean hk
  have a1 : ContDiff ℝ ∞ (axisMean 1 (lo 1) (hi 1) (axisMean 2 (lo 2) (hi 2) k)) :=
    contDiff_axisMean a2
  set P := axisMean 0 (lo 0) (hi 0) (axisMean 1 (lo 1) (hi 1) (axisMean 2 (lo 2) (hi 2) k))
    with hP
  have hP1 : ∀ i x, pd i P x = 0 := by
    intro i x
    have z1 : pd 1 (axisMean 1 (lo 1) (hi 1) (axisMean 2 (lo 2) (hi 2) k)) = fun _ => 0 :=
      funext fun y => pd_axisMean_self a2 y
    have z2 : pd 2 (axisMean 1 (lo 1) (hi 1) (axisMean 2 (lo 2) (hi 2) k)) = fun _ => 0 := by
      funext y
      rw [pd_axisMean_of_ne a2 (by decide) y,
        funext fun z => pd_axisMean_self (i := 2) (L := lo 2) (R := hi 2) hk z]
      simp [axisMean]
    fin_cases i
    · exact pd_axisMean_self a1 x
    · show pd 1 P x = 0
      rw [hP, pd_axisMean_of_ne a1 (by decide) x, z1]
      simp [axisMean]
    · show pd 2 P x = 0
      rw [hP, pd_axisMean_of_ne a1 (by decide) x, z2]
      simp [axisMean]
  refine ⟨P lo, ?_⟩
  let f0 := axisPrimitive 0 (lo 0) (hi 0) (axisMean 1 (lo 1) (hi 1)
    (axisMean 2 (lo 2) (hi 2) (pd 0 k)))
  let f1 := axisPrimitive 1 (lo 1) (hi 1) (axisMean 2 (lo 2) (hi 2) (pd 1 k))
  let f2 := axisPrimitive 2 (lo 2) (hi 2) (pd 2 k)
  have he : ∀ x, k x - P lo = f0 x + f1 x + f2 x := by
    intro x
    have := eq_of_pd_eq_zero (f := P) ((contDiff_axisMean a1).differentiable (by simp)) hP1 lo x
    rw [this]
    simp only [f0, f1, f2, P]
    rw [← funext fun y => pd_axisMean_of_ne (i := 2) (j := 0) (L := lo 2) (R := hi 2) hk
        (by decide) y,
      ← funext fun y => pd_axisMean_of_ne (i := 1) (j := 0) (L := lo 1) (R := hi 1) a2
        (by decide) y,
      axisPrimitive_pd_self a1 (h 0),
      ← funext fun y => pd_axisMean_of_ne (i := 2) (j := 1) (L := lo 2) (R := hi 2) hk
        (by decide) y,
      axisPrimitive_pd_self a2 (h 1), axisPrimitive_pd_self hk (h 2)]
    abel
  have c0 : ContDiff ℝ ∞ f0 :=
    contDiff_axisPrimitive (contDiff_axisMean (contDiff_axisMean (contDiff_pd hk 0)))
  have c1 : ContDiff ℝ ∞ f1 := contDiff_axisPrimitive (contDiff_axisMean (contDiff_pd hk 1))
  have c2 : ContDiff ℝ ∞ f2 := contDiff_axisPrimitive (contDiff_pd hk 2)
  have p0 := (integral_axisPrimitive_sq_le (contDiff_axisMean (i := 1) (L := lo 1) (R := hi 1)
      (contDiff_axisMean (i := 2) (L := lo 2) (R := hi 2) (contDiff_pd hk 0))) h 0).trans
    (mul_le_mul_of_nonneg_left ((integral_axisMean_sq_le
      (contDiff_axisMean (contDiff_pd hk 0)) h 1).trans
        (integral_axisMean_sq_le (contDiff_pd hk 0) h 2)) hM)
  have p1 := (integral_axisPrimitive_sq_le (contDiff_axisMean (i := 2) (L := lo 2) (R := hi 2)
      (contDiff_pd hk 1)) h 1).trans
    (mul_le_mul_of_nonneg_left (integral_axisMean_sq_le (contDiff_pd hk 1) h 2) hM)
  have p2 := integral_axisPrimitive_sq_le (contDiff_pd hk 2) h 2
  have s1 := integral_add_sq_le (lo := lo) (hi := hi) (c0.continuous.add c1.continuous)
    c2.continuous
  have s2 := integral_add_sq_le (lo := lo) (hi := hi) c0.continuous c1.continuous
  have n : ∀ i, 0 ≤ M * ∫ x in Icc lo hi, ‖pd i k x‖ ^ 2 := fun i =>
    mul_nonneg hM (integral_nonneg fun x => by positivity)
  simp only [Pi.add_apply] at s1
  simp only [he, Fin.sum_univ_three]
  change ∫ x in Icc lo hi, ‖f0 x‖ ^ 2 ≤ _ at p0
  change ∫ x in Icc lo hi, ‖f1 x‖ ^ 2 ≤ _ at p1
  change ∫ x in Icc lo hi, ‖f2 x‖ ^ 2 ≤ _ at p2
  nlinarith [n 0, n 1, n 2]

end Gauge.CylinderDecay

end
