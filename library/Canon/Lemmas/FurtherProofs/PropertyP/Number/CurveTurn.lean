/-
A function with two zeros on the product of the plane and a covering of a curve.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.FlatEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveStart
import Canon.Lemmas.FurtherProofs.PropertyP.Number.VerticalPoint

/-!
# The turn between the ends of the first connection

The first connection on the cylinder is zero on the left and flat on the right.  In the direction of
the circle an exponential function carries one end to the other.  It grows with the time, so one
plus this function is close to one on the left and to the function on the right.  It vanishes only
at two points, over the points of the curve where the map to the sphere is vertical, and the
determinant of its derivatives is negative there.

## Main definition

* `FurtherProofs.PropertyP.curveTurn`: the function.

## Main results

* `FurtherProofs.PropertyP.exists_forall_curveTurn_eq_neg_one_iff`: it is minus one at two points.
* `FurtherProofs.PropertyP.det_frameDeriv_curveTurn_neg`: the sign of the determinant there.
* `FurtherProofs.PropertyP.isStripFun_curveTurn`: when it is a function on the cylinder.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- The exponential function with the angle of the first connection. -/
def turnFun (w : ℂ) : ℂ :=
  Complex.I * Complex.exp (Real.pi * (w.re + windingAngle w.im * Complex.I))

private theorem contDiff_turnFun : ContDiff ℝ ∞ turnFun :=
  contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul
    ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_windingAngle.comp Complex.imCLM.contDiff)).mul
        contDiff_const))))

private theorem fderiv_turnFun (w c : ℂ) : fderiv ℝ turnFun w c =
    Real.pi * (c.re + (deriv windingAngle w.im * c.im : ℝ) * Complex.I) * turnFun w := by
  have h1 : HasFDerivAt (fun z : ℂ => windingAngle z.im) _ w :=
    (contDiff_windingAngle.differentiable (by simp) w.im).hasDerivAt.hasFDerivAt.comp w
      Complex.imCLM.hasFDerivAt
  have h2 : HasFDerivAt turnFun _ w :=
    ((((Complex.ofRealCLM.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt).add
      ((Complex.ofRealCLM.hasFDerivAt.comp w h1).mul_const Complex.I)).const_mul
        (Real.pi : ℂ)).cexp).const_mul Complex.I
  rw [h2.fderiv]
  simp [turnFun]
  ring

/-- The plane of the quaternions `j` and `k`. -/
def rootQuaternion : ℂ →L[ℝ] ℍ[ℝ] :=
  -Complex.reCLM.smulRight unitJ + Complex.imCLM.smulRight (unitI * unitJ)

/-- **The function** with two zeros, less one. -/
def curveTurn (z : ℂ × curveRoots.Cover) : ℍ[ℝ] :=
  turnedBy (coverNormal z.2) (turnFun z.1) * rootQuaternion (curveRoots.root 0 z.2)

private theorem contMDiff_root_zero : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (curveRoots.root 0) :=
  RootData.contMDiff_root (contMDiff_curveFun 0)

/-- The function is smooth. -/
theorem contMDiff_curveTurn : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ curveTurn :=
  contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    (contMDiff_turnedBy (contMDiff_coverNormal.comp contMDiff_snd)
      (contDiff_turnFun.comp_contMDiff contMDiff_fst))
    (rootQuaternion.contDiff.comp_contMDiff (contMDiff_root_zero.comp contMDiff_snd))

private theorem frameDeriv_curveTurn (i : Fin 4) (z : ℂ × curveRoots.Cover) :
    frameDeriv (coverFrame n u) i curveTurn z =
      turnedBy (coverNormal z.2) (turnFun z.1) *
          rootQuaternion (frameDeriv (coverFrame n u) i (fun z => curveRoots.root 0 z.2) z) +
        (turnedBy (coverNormal z.2)
            (fderiv ℝ turnFun z.1 (frameDeriv (coverFrame n u) i Prod.fst z)) +
          (turnFun z.1).re • frameDeriv (coverFrame n u) i (fun z => coverNormal z.2) z) *
            rootQuaternion (curveRoots.root 0 z.2) := by
  have h0 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℂ × curveRoots.Cover → V},
      ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) ∞ f →
        MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) f z := fun hf =>
    (hf z).mdifferentiableAt (by simp)
  have h1 := contMDiff_coverNormal.comp (contMDiff_snd (I := 𝓘(ℝ, ℂ)) (M := ℂ))
  have h2 := contDiff_turnFun.comp_contMDiff
    (contMDiff_fst (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (N := curveRoots.Cover))
  have h3 := contMDiff_root_zero.comp (contMDiff_snd (I := 𝓘(ℝ, ℂ)) (M := ℂ))
  have hre : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞
      fun z : ℂ × curveRoots.Cover => (turnFun z.1).re := Complex.reCLM.contDiff.comp_contMDiff h2
  have him : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞
      fun z : ℂ × curveRoots.Cover => (turnFun z.1).im := Complex.imCLM.contDiff.comp_contMDiff h2
  have h4 := frameDeriv_comp_fderiv (e := coverFrame n u) contDiff_turnFun contMDiff_fst i z
  have h5 := (frameDeriv_clm_apply (coverFrame n u) i Complex.reCLM (h0 h2)).trans
    (congrArg Complex.re h4)
  have h6 := (frameDeriv_clm_apply (coverFrame n u) i Complex.imCLM (h0 h2)).trans
    (congrArg Complex.im h4)
  have h7 := (frameDeriv_fun_add (coverFrame n u) i (h0 (hre.smul h1))
    (h0 (him.smul (contMDiff_const (c := (1 : ℍ[ℝ])))))).trans
      (congrArg₂ (· + ·) (frameDeriv_fun_smul (coverFrame n u) i (h0 hre) (h0 h1))
        (frameDeriv_fun_smul (coverFrame n u) i (h0 him) (h0 contMDiff_const)))
  refine (frameDeriv_fun_mul (coverFrame n u) i
    (h0 (contMDiff_turnedBy h1 h2)) (h0 (rootQuaternion.contDiff.comp_contMDiff h3))).trans
      (congrArg₂ (· + ·)
        (congrArg _ (frameDeriv_clm_apply (coverFrame n u) i rootQuaternion (h0 h3)))
        (congrArg (· * _) (h7.trans ?_)))
  rw [frameDeriv_fun_const, smul_zero, zero_add]
  refine (congrArg₂ (fun a b : ℝ => _ + a • _ + b • (1 : ℍ[ℝ])) h5 h6).trans ?_
  rw [add_assoc, add_comm]
  rfl

/-- The determinant of four quaternions, the first of which is real. -/
private theorem det_of_apply_zero {a : ℝ} {Y : Fin 4 → ℍ[ℝ]} (h : Y 0 = (a : ℍ[ℝ])) :
    quaternionBasis.det Y = a * (Matrix.of fun i k : Fin 3 =>
      (![(Y k.succ).imI, (Y k.succ).imJ, (Y k.succ).imK] : Fin 3 → ℝ) i).det := by
  rw [Module.Basis.det_apply, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h1 : ∀ i, quaternionBasis.toMatrix Y i 0 = ![a, 0, 0, 0] i := fun i => by
    rw [Module.Basis.toMatrix_apply, coe_quaternionBasis_repr, h]
    fin_cases i <;> simp
  simp only [h1]
  rw [Finset.sum_eq_zero fun i _ => by fin_cases i <;> simp]
  simp only [Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, add_zero]
  refine congrArg (a * Matrix.det ·) (Matrix.ext fun i k => ?_)
  rw [Matrix.submatrix_apply, Module.Basis.toMatrix_apply, coe_quaternionBasis_repr]
  fin_cases i <;> rfl

/-- The sign of the determinant at a zero. -/
private theorem det_neg {a ν E : ℝ} {Y : Fin 4 → ℍ[ℝ]} (ha : a < 0) (hν : ν * ν = 1) (hE : 0 < E)
    {s x y : Fin 3 → ℝ} (h0 : Y 0 = (a : ℍ[ℝ])) (hI : ∀ k : Fin 3, (Y k.succ).imI = E * ν * y k)
    (hJ : ∀ k : Fin 3, (Y k.succ).imJ = -ν * x k)
    (hK : ∀ k : Fin 3, (Y k.succ).imK = -a * ν * s k)
    (h1 : ∀ k, ν * y k = s (k + 1) * x (k + 2) - s (k + 2) * x (k + 1)) (h2 : ∃ k, y k ≠ 0) :
    quaternionBasis.det Y < 0 := by
  rw [det_of_apply_zero h0, Matrix.det_fin_three]
  simp [hI, hJ, hK]
  have a0 := h1 0
  have a1 := h1 1
  have a2 := h1 2
  simp only [Fin.reduceAdd, zero_add] at a0 a1 a2
  obtain ⟨k, hk⟩ := h2
  have h3 : 0 < ∑ k, y k ^ 2 :=
    Finset.sum_pos' (fun k _ => sq_nonneg (y k)) ⟨k, Finset.mem_univ k, by positivity⟩
  rw [Fin.sum_univ_three] at h3
  have h4 : 0 < a ^ 2 * E * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) :=
    mul_pos (mul_pos (sq_pos_of_neg ha) hE) h3
  refine lt_of_eq_of_lt ?_ (neg_neg_of_pos h4)
  linear_combination a ^ 2 * E * ν ^ 3 * (y 0 * a0 + y 1 * a1 + y 2 * a2) -
    a ^ 2 * E * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * (ν * ν + 1) * hν

/-! ### The zeros -/

/-- The norm of a turned number. -/
theorem norm_turnedBy {N : ℍ[ℝ]} (hN : N * N = -1) (c : ℂ) : ‖turnedBy N c‖ = ‖c‖ := by
  have h0 := Quaternion.re_eq_zero_of_mul_self hN
  have h1 := congrArg QuaternionAlgebra.re hN
  simp [h0] at h1
  refine (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Quaternion.normSq_eq_norm_mul_self, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply,
    Quaternion.normSq_def']
  simp [turnedBy, h0]
  linear_combination -(c.re ^ 2) * h1

private theorem rootQuaternion_components (c : ℂ) :
    (rootQuaternion c).re = 0 ∧ (rootQuaternion c).imI = 0 ∧
      (rootQuaternion c).imJ = -c.re ∧ (rootQuaternion c).imK = c.im := by
  have hI : unitI.re = 0 ∧ unitI.imI = 1 ∧ unitI.imJ = 0 ∧ unitI.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hJ : unitJ.re = 0 ∧ unitJ.imI = 0 ∧ unitJ.imJ = 1 ∧ unitJ.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  simp [rootQuaternion, hI, hJ]

private theorem norm_rootQuaternion (c : ℂ) : ‖rootQuaternion c‖ = ‖c‖ := by
  refine (mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← Quaternion.normSq_eq_norm_mul_self, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply,
    Quaternion.normSq_def']
  simp [rootQuaternion_components]
  ring

private theorem norm_turnFun (w : ℂ) : ‖turnFun w‖ = Real.exp (Real.pi * w.re) := by
  rw [turnFun, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
  simp

/-- The norm of the function. -/
theorem norm_curveTurn (z : ℂ × curveRoots.Cover) :
    ‖curveTurn z‖ = Real.exp (Real.pi * z.1.re) * ‖curveRoots.root 0 z.2‖ := by
  rw [curveTurn, norm_mul, norm_turnedBy (coverNormal_mul_self z.2), norm_turnFun,
    norm_rootQuaternion]

private theorem turnFun_re (w : ℂ) :
    (turnFun w).re = -(Real.exp (Real.pi * w.re) * Real.sin (Real.pi * windingAngle w.im)) := by
  simp [turnFun, Complex.exp_im]

private theorem turnFun_im (w : ℂ) :
    (turnFun w).im = Real.exp (Real.pi * w.re) * Real.cos (Real.pi * windingAngle w.im) := by
  simp [turnFun, Complex.exp_re]

private theorem windingAngle_zero : windingAngle 0 = 1 / 2 := by
  rw [windingAngle_of_abs_le (by norm_num), add_zero]

/-- The angle of the first root is imaginary only on the real line. -/
private theorem im_eq_zero_of_turnFun {w : ℂ} (h : (turnFun w).im = 0) : w.im = 0 := by
  have h1 : Real.cos (Real.pi * windingAngle w.im) = 0 :=
    (mul_eq_zero.1 ((turnFun_im w).symm.trans h)).resolve_left (Real.exp_pos _).ne'
  have h2 : Real.sin (Real.pi * (windingAngle w.im - 1 / 2)) = 0 := by
    rw [mul_sub, mul_one_div, Real.sin_sub_pi_div_two, h1, neg_zero]
  have h3 := abs_le.1 (abs_windingAngle_sub_le w.im)
  have h4 := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])).1 h2
  have h5 : windingAngle w.im = 1 / 2 :=
    sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left Real.pi_pos.ne')
  have h6 : |w.im| < 1 / 8 := by
    by_contra! h6
    exact windingAngle_ne h6 h5
  rw [windingAngle_of_abs_le h6.le] at h5
  linarith

private theorem turnFun_of_im_eq_zero {w : ℂ} (h : w.im = 0) :
    turnFun w = (-Real.exp (Real.pi * w.re) : ℝ) := by
  refine Complex.ext ?_ ?_
  · rw [turnFun_re, h, windingAngle_zero, mul_one_div, Real.sin_pi_div_two, mul_one,
      Complex.ofReal_re]
  · rw [turnFun_im, h, windingAngle_zero, mul_one_div, Real.cos_pi_div_two, mul_zero,
      Complex.ofReal_im]

/-- **The zeros** lie over the two vertical points. -/
theorem curveTurn_eq_neg_one_iff (z : ℂ × curveRoots.Cover) : curveTurn z = -1 ↔
    z.1.im = 0 ∧ IsVertical z.2 ∧ Real.exp (Real.pi * z.1.re) * ‖curveRoots.root 0 z.2‖ = 1 := by
  have hN := coverNormal_mul_self z.2
  have h0 := Quaternion.re_eq_zero_of_mul_self hN
  have hNr := congrArg QuaternionAlgebra.re hN
  simp [h0] at hNr
  have hE := Real.exp_pos (Real.pi * z.1.re)
  have hJ := imJ_coverNormal z.2
  constructor
  · intro h
    have h1 := norm_curveTurn z
    rw [h, norm_neg, norm_one] at h1
    rw [curveTurn] at h
    have h2 := congrArg QuaternionAlgebra.re h
    have h3 := congrArg QuaternionAlgebra.imI h
    have h4 := congrArg QuaternionAlgebra.imJ h
    have h5 := congrArg QuaternionAlgebra.imK h
    simp [turnedBy, h0, rootQuaternion_components] at h2 h3 h4 h5
    have hr : (curveRoots.root 0 z.2).re ^ 2 + (curveRoots.root 0 z.2).im ^ 2 ≠ 0 := by
      have h6 := Complex.normSq_pos.2 (RootData.root_ne_zero 0 z.2)
      rw [Complex.normSq_apply] at h6
      nlinarith
    have h6 : (turnFun z.1).im = 0 := (mul_eq_zero.1 (show (turnFun z.1).im *
      ((curveRoots.root 0 z.2).re ^ 2 + (curveRoots.root 0 z.2).im ^ 2) = 0 by
        linear_combination (curveRoots.root 0 z.2).im * h5 -
          (curveRoots.root 0 z.2).re * h4)).resolve_right hr
    have h7 := im_eq_zero_of_turnFun h6
    rw [h6] at h4 h5
    rw [turnFun_of_im_eq_zero h7, Complex.ofReal_re] at h2 h3 h4 h5
    have h8 : (coverNormal z.2).imI = 0 := (mul_eq_zero.1 (show Real.exp (Real.pi * z.1.re) *
      ((curveRoots.root 0 z.2).re ^ 2 + (curveRoots.root 0 z.2).im ^ 2) *
        (coverNormal z.2).imI = 0 by
          linear_combination (curveRoots.root 0 z.2).im * h4 +
            (curveRoots.root 0 z.2).re * h5)).resolve_left (mul_ne_zero hE.ne' hr)
    have h9 : (curveRoots.root 0 z.2).re = 0 := by
      by_contra h9
      have h10 : (coverNormal z.2).imK = 2 * (curveRoots.root 0 z.2).im := by
        rw [hJ] at h3
        have h11 : Real.exp (Real.pi * z.1.re) * (curveRoots.root 0 z.2).re *
          ((coverNormal z.2).imK - 2 * (curveRoots.root 0 z.2).im) = 0 := by
            linear_combination -h3
        exact sub_eq_zero.1 ((mul_eq_zero.1 h11).resolve_left (mul_ne_zero hE.ne' h9))
      rw [hJ, h10] at h2
      nlinarith [mul_nonneg hE.le (sq_nonneg (curveRoots.root 0 z.2).re),
        mul_nonneg hE.le (sq_nonneg (curveRoots.root 0 z.2).im)]
    refine ⟨h7, ⟨h8, by rw [hJ, h9, mul_zero], ?_⟩, h1.symm⟩
    rw [h9] at h2
    nlinarith
  · rintro ⟨h1, h2, h3⟩
    have h4 : Real.exp (Real.pi * z.1.re) *
        ((coverNormal z.2).imK * (curveRoots.root 0 z.2).im) = -1 := by
      rw [h2.imK_mul_im, mul_neg, h3]
    rw [curveTurn, turnFun_of_im_eq_zero h1]
    ext <;> simp [turnedBy, h0, h2.1, h2.2.1, h2.re_root, h4, rootQuaternion_components,
      -Complex.ofReal_neg, -Complex.ofReal_exp]

/-- **There are two zeros.** -/
theorem exists_forall_curveTurn_eq_neg_one_iff : ∃ (t : ℝ) (p : curveRoots.Cover), ∀ z,
    curveTurn z = -1 ↔ z = ((t : ℂ), p) ∨ z = ((t : ℂ), (![-1, 1] : Fin 2 → ℤˣ) • p) := by
  obtain ⟨p, hp⟩ := exists_isVertical_iff
  have h0 := norm_pos_iff.2 (RootData.root_ne_zero 0 p)
  have h1 : ‖curveRoots.root 0 ((![-1, 1] : Fin 2 → ℤˣ) • p)‖ = ‖curveRoots.root 0 p‖ := by
    rw [RootData.root_smul, norm_mul]
    simp
  have h2 : ∀ t : ℝ, Real.exp (Real.pi * t) * ‖curveRoots.root 0 p‖ = 1 ↔
      t = -Real.log ‖curveRoots.root 0 p‖ / Real.pi := fun t => by
    rw [eq_div_iff Real.pi_pos.ne', ← eq_div_iff h0.ne', one_div, ← Real.exp_log (inv_pos.2 h0),
      Real.exp_eq_exp, Real.log_inv, mul_comm]
  refine ⟨-Real.log ‖curveRoots.root 0 p‖ / Real.pi, p, fun z => ?_⟩
  rw [curveTurn_eq_neg_one_iff, hp]
  constructor
  · rintro ⟨h3, h4, h5⟩
    have h6 : ‖curveRoots.root 0 z.2‖ = ‖curveRoots.root 0 p‖ := by
      rcases h4 with h4 | h4 <;> rw [h4]
      exact h1
    exact h4.imp (Prod.ext (Complex.ext ((h2 _).1 (h6 ▸ h5)) h3))
      (Prod.ext (Complex.ext ((h2 _).1 (h6 ▸ h5)) h3))
  · rintro (rfl | rfl)
    · exact ⟨rfl, Or.inl rfl, (h2 _).2 rfl⟩
    · exact ⟨rfl, Or.inr rfl, h1.symm ▸ (h2 _).2 rfl⟩

private theorem frameDeriv_coverFrame_root (i : Fin 4) (z : ℂ × curveRoots.Cover) :
    frameDeriv (coverFrame n u) i (fun z => curveRoots.root 0 z.2) z =
      (Fin.cons 0 fun k => frameDeriv (curveRoots.liftFrame u) k (curveRoots.root 0) z.2 :
        Fin 4 → ℂ) i :=
  frameDeriv_stableFrame_comp_snd ((contMDiff_root_zero z.2).mdifferentiableAt (by simp)) i

private theorem deriv_windingAngle_zero : deriv windingAngle 0 = 1 := by
  have h1 : windingAngle =ᶠ[𝓝 0] fun s => 1 / 2 + s := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt continuousAt_const
      (show |(0 : ℝ)| < 1 / 8 by norm_num)] with s hs
    exact windingAngle_of_abs_le (le_of_lt hs)
  rw [h1.deriv_eq, deriv_const_add, deriv_id'']

/-- The derivative at a zero in the direction of the time. -/
private theorem frameDeriv_curveTurn_zero {z : ℂ × curveRoots.Cover} (hz : curveTurn z = -1) :
    frameDeriv (coverFrame n u) 0 curveTurn z = ((-Real.pi : ℝ) : ℍ[ℝ]) := by
  have h1 : fderiv ℝ turnFun z.1 1 = Real.pi • turnFun z.1 := by
    rw [fderiv_turnFun]
    simp
  have h2 : turnedBy (coverNormal z.2) (Real.pi • turnFun z.1) =
      Real.pi • turnedBy (coverNormal z.2) (turnFun z.1) := by
    simp [turnedBy, mul_smul]
  rw [frameDeriv_curveTurn, frameDeriv_coverFrame_root, frameDeriv_coverFrame_fst,
    frameDeriv_coverFrame_snd]
  simp only [Fin.cons_zero, map_zero, mul_zero, smul_zero, zero_add, add_zero, h1, h2,
    smul_mul_assoc]
  refine (congrArg (Real.pi • ·) hz).trans ?_
  ext <;> simp

private theorem imJ_frameDeriv_coverNormal (k : Fin 3) (p : curveRoots.Cover) :
    (frameDeriv (curveRoots.liftFrame u) k coverNormal p).imJ =
      -2 * (frameDeriv (curveRoots.liftFrame u) k (curveRoots.root 0) p).re := by
  have h1 := frameDeriv_clm_apply (curveRoots.liftFrame u) k (quaternionPart 1)
    ((contMDiff_coverNormal p).mdifferentiableAt (by simp))
  have h2 := frameDeriv_clm_apply (curveRoots.liftFrame u) k ((-2 : ℝ) • Complex.reCLM)
    ((contMDiff_root_zero p).mdifferentiableAt (by simp))
  rw [quaternionPart_apply] at h1
  refine h1.symm.trans (Eq.trans ?_ h2)
  congr 1
  funext p
  rw [quaternionPart_apply]
  exact imJ_coverNormal p

/-- The other derivatives at a zero. -/
private theorem frameDeriv_curveTurn_succ {z : ℂ × curveRoots.Cover} (hz : curveTurn z = -1)
    (k : Fin 3) :
    (frameDeriv (coverFrame n u) k.succ curveTurn z).imI =
        (1 + Real.exp (Real.pi * z.1.re) / 2) * (coverNormal z.2).imK *
          (frameDeriv (curveRoots.liftFrame u) k coverNormal z.2).imJ ∧
      (frameDeriv (coverFrame n u) k.succ curveTurn z).imJ =
        -(coverNormal z.2).imK * (frameDeriv (curveRoots.liftFrame u) k coverNormal z.2).imI ∧
      (frameDeriv (coverFrame n u) k.succ curveTurn z).imK =
        Real.pi * (coverNormal z.2).imK * n k (curveRoots.proj z.2) := by
  obtain ⟨h1, h2, h3⟩ := (curveTurn_eq_neg_one_iff z).1 hz
  have h6 : fderiv ℝ turnFun z.1 (n k (curveRoots.proj z.2) * Complex.I) =
      ((-Real.pi * n k (curveRoots.proj z.2) * Real.exp (Real.pi * z.1.re) : ℝ) : ℂ) *
        Complex.I := by
    rw [fderiv_turnFun, h1, deriv_windingAngle_zero, turnFun_of_im_eq_zero h1]
    simp
    ring
  have h0 := Quaternion.re_eq_zero_of_mul_self (coverNormal_mul_self z.2)
  have h4 : Real.exp (Real.pi * z.1.re) * (curveRoots.root 0 z.2).im = -(coverNormal z.2).imK := by
    linear_combination (coverNormal z.2).imK * (Real.exp (Real.pi * z.1.re) * h2.imK_mul_im - h3) -
      Real.exp (Real.pi * z.1.re) * (curveRoots.root 0 z.2).im * h2.imK_mul_self
  have h5 := re_of_anticommute (coverNormal_mul_self z.2)
    (frameDeriv_mul_eq_neg (e := curveRoots.liftFrame u) contMDiff_coverNormal coverNormal_mul_self
      k z.2)
  have h7 := imJ_frameDeriv_coverNormal (u := u) k z.2
  rw [frameDeriv_curveTurn, frameDeriv_coverFrame_root, frameDeriv_coverFrame_fst,
    frameDeriv_coverFrame_snd]
  simp only [Fin.cons_succ, h6, turnFun_of_im_eq_zero h1]
  simp [turnedBy, h0, h2.1, h2.2.1, h2.re_root, h5, rootQuaternion_components, -Complex.ofReal_neg,
    -Complex.ofReal_exp]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -(frameDeriv (curveRoots.liftFrame u) k coverNormal z.2).imJ * h4 -
      Real.exp (Real.pi * z.1.re) * (coverNormal z.2).imK / 2 * h7
  · linear_combination (frameDeriv (curveRoots.liftFrame u) k coverNormal z.2).imI * h4
  · linear_combination -Real.pi * n k (curveRoots.proj z.2) * h4

variable (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)

include hn hu in
/-- **The determinant at a zero is negative.** -/
theorem det_frameDeriv_curveTurn_neg {z : ℂ × curveRoots.Cover} (hz : curveTurn z = -1) :
    quaternionBasis.det (fun l => frameDeriv (coverFrame n u) l curveTurn z) < 0 := by
  obtain ⟨h1, h2, h3⟩ := (curveTurn_eq_neg_one_iff z).1 hz
  have h4 := frameDeriv_curveTurn_succ (n := n) (u := u) hz
  have h5 := fun k => coverNormal_mul_frameDeriv hu k z.2
  have h0 := Quaternion.re_eq_zero_of_mul_self (coverNormal_mul_self z.2)
  have h6 : ∀ k, (coverNormal z.2).imK *
      (frameDeriv (curveRoots.liftFrame u) k coverNormal z.2).imJ =
        n (k + 1) (curveRoots.proj z.2) *
            (frameDeriv (curveRoots.liftFrame u) (k + 2) coverNormal z.2).imI -
          n (k + 2) (curveRoots.proj z.2) *
            (frameDeriv (curveRoots.liftFrame u) (k + 1) coverNormal z.2).imI := fun k => by
    have h7 := congrArg QuaternionAlgebra.imI (h5 k)
    simp [h0, h2.1, h2.2.1] at h7
    linarith
  refine det_neg (neg_neg_of_pos Real.pi_pos) h2.imK_mul_self
    (E := 1 + Real.exp (Real.pi * z.1.re) / 2) (by positivity) (frameDeriv_curveTurn_zero hz)
    (fun k => (h4 k).1) (fun k => (h4 k).2.1) (s := fun k => n k (curveRoots.proj z.2))
    (fun k => ?_) h6 ?_
  · rw [neg_neg]
    exact (h4 k).2.2
  · by_contra! h7
    have h8 : ∀ k, frameDeriv (curveRoots.liftFrame u) k coverNormal z.2 = 0 := fun k => by
      have h9 := frameDeriv_mul_eq_neg (e := curveRoots.liftFrame u) contMDiff_coverNormal
        coverNormal_mul_self k z.2
      have h10 := re_of_anticommute (coverNormal_mul_self z.2) h9
      have h11 := congrArg QuaternionAlgebra.imJ (h5 k)
      have h12 := congrArg QuaternionAlgebra.re h9
      have hK : (coverNormal z.2).imK ≠ 0 := left_ne_zero_of_mul (h2.2.2.ne)
      simp [h0, h2.1, h2.2.1, h7, h10] at h11 h12
      have h13 : (coverNormal z.2).imK *
          (frameDeriv (curveRoots.liftFrame u) k coverNormal z.2).imK = 0 := by linarith
      exact Quaternion.ext _ _ h10 (h11.resolve_left hK) (h7 k)
        ((mul_eq_zero.1 h13).resolve_left hK)
    refine mfderiv_coverNormal_ne_zero h2.1 h2.2.1 (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨c, rfl⟩ := (hn.liftFrame curveRoots).exists_eq z.2 v
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul]
    exact (congrArg (fun q : ℍ[ℝ] => c i • q) (h8 i)).trans (smul_zero (c i))

/-! ### The direction of the circle -/

include hn in
/-- The derivatives in the direction of the normal. -/
private theorem sum_smul_frameDeriv_liftFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : curveRoots.Cover → V) (p : curveRoots.Cover) :
    ∑ k, n k (curveRoots.proj p) • frameDeriv (curveRoots.liftFrame u) k f p = 0 := by
  have h1 := congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f p) ((hn.liftFrame curveRoots).sum_smul p)
  rw [map_sum, map_zero] at h1
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1
  exact (map_smul (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f p) _ _).symm

include hn in
/-- The derivative of the function in the direction of the circle. -/
theorem sum_smul_frameDeriv_curveTurn (z : ℂ × curveRoots.Cover) :
    ∑ k, n k (curveRoots.proj z.2) • frameDeriv (coverFrame n u) k.succ curveTurn z =
      -(Real.pi * deriv windingAngle z.1.im) • (coverNormal z.2 * curveTurn z) := by
  have h1 := sum_smul_frameDeriv_liftFrame hn (curveRoots.root 0) z.2
  have h2 := sum_smul_frameDeriv_liftFrame hn coverNormal z.2
  have h3 := hn.sum_mul_self (curveRoots.proj z.2)
  have h4 : ∀ k, n k (curveRoots.proj z.2) • frameDeriv (coverFrame n u) k.succ curveTurn z =
      turnedBy (coverNormal z.2) (turnFun z.1) * rootQuaternion (n k (curveRoots.proj z.2) •
          frameDeriv (curveRoots.liftFrame u) k (curveRoots.root 0) z.2) +
        (((n k (curveRoots.proj z.2) * n k (curveRoots.proj z.2)) •
            turnedBy (coverNormal z.2) (fderiv ℝ turnFun z.1 Complex.I)) +
          ((turnFun z.1).re • n k (curveRoots.proj z.2) •
            frameDeriv (curveRoots.liftFrame u) k coverNormal z.2)) *
              rootQuaternion (curveRoots.root 0 z.2) := fun k => by
    have h5 : turnedBy (coverNormal z.2)
        (fderiv ℝ turnFun z.1 (n k (curveRoots.proj z.2) * Complex.I)) =
          n k (curveRoots.proj z.2) •
            turnedBy (coverNormal z.2) (fderiv ℝ turnFun z.1 Complex.I) := by
      rw [← Complex.real_smul, map_smul, turnedBy, turnedBy, Complex.smul_re, Complex.smul_im,
        smul_add, smul_smul, smul_smul, smul_eq_mul, smul_eq_mul]
    rw [frameDeriv_curveTurn, frameDeriv_coverFrame_root, frameDeriv_coverFrame_fst,
      frameDeriv_coverFrame_snd]
    simp only [Fin.cons_succ, h5, map_smul]
    rw [smul_add, mul_smul_comm]
    refine congrArg₂ (· + ·) rfl ?_
    rw [← smul_mul_assoc, smul_add, mul_smul, smul_comm (turnFun z.1).re]
  have h5 : turnedBy (coverNormal z.2) (fderiv ℝ turnFun z.1 Complex.I) =
      -(Real.pi * deriv windingAngle z.1.im) •
        (coverNormal z.2 * turnedBy (coverNormal z.2) (turnFun z.1)) := by
    rw [fderiv_turnFun]
    simp [turnedBy, mul_add, coverNormal_mul_self]
    module
  rw [Finset.sum_congr rfl fun k _ => h4 k, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, h1,
    map_zero, mul_zero, zero_add, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_smul, h3,
    one_smul, ← Finset.smul_sum, h2, smul_zero, add_zero, h5, smul_mul_assoc, mul_assoc]
  rfl

include hn in
/-- The connection in the direction of the circle. -/
theorem sum_smul_stripStart (z : ℂ × curveRoots.Cover) :
    ∑ k, n k (curveRoots.proj z.2) • stripStart n u k.succ z =
      -(windingRate z.1).re • coverNormal z.2 := by
  have h2 := sum_smul_frameDeriv_liftFrame hn coverNormal z.2
  have h3 := hn.sum_mul_self (curveRoots.proj z.2)
  have h4 : ∀ k, n k (curveRoots.proj z.2) • stripStart n u k.succ z =
      (n k (curveRoots.proj z.2) * n k (curveRoots.proj z.2)) •
          (-(windingRate z.1).re • coverNormal z.2) +
        turnedBy (coverNormal z.2) ((windingFun z.1 - 1) / 2) * (n k (curveRoots.proj z.2) •
          frameDeriv (curveRoots.liftFrame u) k coverNormal z.2) := fun k => by
    have h5 : conjForm (coverFrame n u) Prod.fst windingRate k.succ z =
        n k (curveRoots.proj z.2) * -(windingRate z.1).re := by
      rw [conjForm, frameDeriv_coverFrame_fst]
      simp
      ring
    rw [stripStart, pairForm, sphereForm, h5, frameDeriv_coverFrame_snd]
    simp only [Fin.cons_succ]
    rw [smul_add, smul_smul, smul_smul, mul_smul_comm, mul_assoc]
  rw [Finset.sum_congr rfl fun k _ => h4 k, Finset.sum_add_distrib, ← Finset.sum_smul, h3, one_smul,
    ← Finset.mul_sum, h2, mul_zero, add_zero]

/-- The function lives on the cylinder if the turn of the circle changes the sign of the first
root. -/
theorem isStripFun_curveTurn {a : Fin 2 → ℤˣ} (ha : a 0 = -1) : IsStripFun a curveTurn :=
  fun w p h1 h2 => by
    have h3 : windingAngle w.im = 0 := windingAngle_of_le (by linarith)
    have h4 : windingAngle (w + Complex.I).im = 1 := windingAngle_of_ge (by
      rw [Complex.add_im, Complex.I_im]
      linarith)
    have h5 := turnFun_re w
    have h6 := turnFun_im w
    have h7 := turnFun_re (w + Complex.I)
    have h8 := turnFun_im (w + Complex.I)
    rw [h3, mul_zero, Real.sin_zero, mul_zero, neg_zero] at h5
    rw [h3, mul_zero, Real.cos_zero, mul_one] at h6
    rw [h4, mul_one, Real.sin_pi, mul_zero, neg_zero] at h7
    rw [h4, mul_one, Real.cos_pi, mul_neg_one, Complex.add_re, Complex.I_re, add_zero] at h8
    simp only [curveTurn, turnedBy, h5, h6, h7, h8, RootData.root_smul, ha]
    simp

/-- The norm is larger than one on the right, and less than one on the left. -/
theorem exists_forall_norm_curveTurn : ∃ R : ℝ, 3 / 2 ≤ R ∧ ∀ z : ℂ × curveRoots.Cover,
    (R < z.1.re → 1 < ‖curveTurn z‖) ∧ (z.1.re < -R → ‖curveTurn z‖ < 1) := by
  have h0 : ∀ p : curveRoots.Cover, ‖curveRoots.root 0 p‖ ≠ 0 := fun p =>
    norm_ne_zero_iff.2 (RootData.root_ne_zero 0 p)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (((RootData.continuous_root (a := curveRoots) 0).norm.log h0).continuousOn (s := univ))
  have h1 : ∀ z : ℂ × curveRoots.Cover, ‖curveTurn z‖ =
      Real.exp (Real.pi * z.1.re + Real.log ‖curveRoots.root 0 z.2‖) := fun z => by
    rw [norm_curveTurn, Real.exp_add, Real.exp_log (norm_pos_iff.2 (RootData.root_ne_zero 0 z.2))]
  have hπ := Real.pi_gt_three
  refine ⟨max (3 / 2) C, le_max_left _ _, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have h2 := abs_le.1 (hC z.2 (mem_univ _))
    have h3 := max_lt_iff.1 hz
    rw [h1]
    exact Real.one_lt_exp_iff.2 (by nlinarith)
  · have h2 := abs_le.1 (hC z.2 (mem_univ _))
    have h3 := max_lt_iff.1 (lt_neg_of_lt_neg hz)
    rw [h1]
    exact Real.exp_lt_one_iff.2 (by nlinarith)

end FurtherProofs.PropertyP
