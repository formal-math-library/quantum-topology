/-
The gauge transformation which turns the right end of the first connection into zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveTurn

/-!
# The right end of the first connection

On the right end the first connection on the cylinder is flat.  On the covering it is the derivative
of a map to the unit quaternions, divided by this map.  The translation by `i`, together with the
half turn that belongs to it, changes the sign of this map.

## Main definition

* `FurtherProofs.PropertyP.rightGauge`: the map.

## Main results

* `FurtherProofs.PropertyP.rightGauge_add_one`: the translation.
* `FurtherProofs.PropertyP.frameDeriv_rightGauge`: its derivative.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

/-- The rotation about `m` by the angle of the first connection at the height `t`. -/
def heightTurn (m : ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] :=
  turnedBy m (Complex.I * Complex.exp (-(Real.pi * windingAngle t : ℝ) * Complex.I))

theorem heightTurn_eq (m : ℍ[ℝ]) (t : ℝ) : heightTurn m t =
    Real.sin (Real.pi * windingAngle t) • m + Real.cos (Real.pi * windingAngle t) • 1 := by
  rw [heightTurn, turnedBy, Complex.I_mul_re, Complex.I_mul_im, ← Complex.ofReal_neg,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.cos_neg, neg_neg]

theorem heightTurn_of_le (m : ℍ[ℝ]) {t : ℝ} (ht : t ≤ -1 / 4) : heightTurn m t = 1 := by
  simp [heightTurn_eq, windingAngle_of_le ht]

theorem heightTurn_of_ge (m : ℍ[ℝ]) {t : ℝ} (ht : 1 / 4 ≤ t) : heightTurn m t = -1 := by
  simp [heightTurn_eq, windingAngle_of_ge ht]

theorem norm_heightTurn {m : ℍ[ℝ]} (hm : m * m = -1) (t : ℝ) : ‖heightTurn m t‖ = 1 := by
  rw [heightTurn, norm_turnedBy hm, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_neg,
    Complex.norm_exp_ofReal_mul_I]

private theorem contDiff_angleFun : ContDiff ℝ ∞ fun w : ℂ =>
    Complex.I * Complex.exp (-(Real.pi * windingAngle w.im : ℝ) * Complex.I) :=
  contDiff_const.mul (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (contDiff_windingAngle.comp Complex.imCLM.contDiff))).neg.mul
      contDiff_const))

theorem contMDiff_heightTurn : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun z : ℂ × curveRoots.Cover => heightTurn (coverNormal z.2) z.1.im :=
  contMDiff_turnedBy (contMDiff_coverNormal.comp contMDiff_snd)
    (contDiff_angleFun.comp_contMDiff contMDiff_fst)

/-- The derivative of the product with a complex function of the plane. -/
theorem frameDeriv_turnedBy {e : Fin 4 → (z : ℂ × curveRoots.Cover) →
      TangentSpace (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) z} {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (i : Fin 4)
    (z : ℂ × curveRoots.Cover) :
    frameDeriv e i (fun z => turnedBy (coverNormal z.2) (g z.1)) z =
      turnedBy (coverNormal z.2) (fderiv ℝ g z.1 (frameDeriv e i Prod.fst z)) +
        (g z.1).re • frameDeriv e i (fun z => coverNormal z.2) z := by
  have h0 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℂ × curveRoots.Cover → V},
      ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) ∞ f →
        MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) f z := fun hf =>
    (hf z).mdifferentiableAt (by simp)
  have h1 := contMDiff_coverNormal.comp (contMDiff_snd (I := 𝓘(ℝ, ℂ)) (M := ℂ))
  have h2 := hg.comp_contMDiff
    (contMDiff_fst (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (N := curveRoots.Cover))
  have hre : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞
      fun z : ℂ × curveRoots.Cover => (g z.1).re := Complex.reCLM.contDiff.comp_contMDiff h2
  have him : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ) ∞
      fun z : ℂ × curveRoots.Cover => (g z.1).im := Complex.imCLM.contDiff.comp_contMDiff h2
  have h4 := frameDeriv_comp_fderiv (e := e) hg contMDiff_fst i z
  have h5 := (frameDeriv_clm_apply e i Complex.reCLM (h0 h2)).trans (congrArg Complex.re h4)
  have h6 := (frameDeriv_clm_apply e i Complex.imCLM (h0 h2)).trans (congrArg Complex.im h4)
  refine (frameDeriv_fun_add e i (h0 (hre.smul h1))
    (h0 (him.smul (contMDiff_const (c := (1 : ℍ[ℝ])))))).trans
      ((congrArg₂ (· + ·) (frameDeriv_fun_smul e i (h0 hre) (h0 h1))
        (frameDeriv_fun_smul e i (h0 him) (h0 contMDiff_const))).trans ?_)
  rw [frameDeriv_fun_const, smul_zero, zero_add]
  refine (congrArg₂ (fun a b : ℝ => _ + a • _ + b • (1 : ℍ[ℝ])) h5 h6).trans ?_
  rw [add_assoc, add_comm]
  rfl

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- The derivative of the rotation. -/
theorem frameDeriv_heightTurn (i : Fin 4) {z : ℂ × curveRoots.Cover} (hz : 3 / 2 < z.1.re) :
    frameDeriv (coverFrame n u) i (fun z => heightTurn (coverNormal z.2) z.1.im) z =
      heightTurn (coverNormal z.2) z.1.im * stripStart n u i z := by
  set N := coverNormal z.2
  set θ := Real.pi * windingAngle z.1.im with hθ
  have hN : N * N = -1 := coverNormal_mul_self z.2
  have h1 : HasFDerivAt (fun w : ℂ => windingAngle w.im) _ z.1 :=
    (contDiff_windingAngle.differentiable (by simp) z.1.im).hasDerivAt.hasFDerivAt.comp z.1
      Complex.imCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => Complex.I *
      Complex.exp (-(Real.pi * windingAngle w.im : ℝ) * Complex.I)) _ z.1 :=
    (((Complex.ofRealCLM.hasFDerivAt.comp z.1 (h1.const_mul Real.pi)).neg.mul_const
      Complex.I).cexp).const_mul Complex.I
  set ζ : ℂ := frameDeriv (coverFrame n u) i Prod.fst z with hζ
  set dN := frameDeriv (coverFrame n u) i (fun z => coverNormal z.2) z with hdN
  set r := Real.pi * (deriv windingAngle z.1.im * ζ.im) with hr
  have h3 : fderiv ℝ (fun w : ℂ => Complex.I *
      Complex.exp (-(Real.pi * windingAngle w.im : ℝ) * Complex.I)) z.1 ζ =
        r * Complex.exp (-(θ : ℝ) * Complex.I) := by
    rw [h2.fderiv]
    simp [hr, hθ]
    linear_combination -(Real.pi * (deriv windingAngle z.1.im * ζ.im) *
      Complex.exp (-(Real.pi * windingAngle z.1.im * Complex.I)) : ℂ) * Complex.I_sq
  have h4 : stripStart n u i z = r • N +
      (-(Real.sin θ ^ 2) • N + (Real.sin θ * Real.cos θ) • (1 : ℍ[ℝ])) * dN := by
    have h5 : Complex.exp (2 * Real.pi * windingAngle z.1.im * Complex.I) =
        Complex.exp ((2 * θ : ℝ) * Complex.I) := by
      rw [hθ]
      push_cast
      ring_nf
    simp only [stripStart, pairForm, sphereForm, conjForm, windingRate_of_lt_re hz,
      windingFun_of_le_re hz.le, ← hζ, ← hdN, h5, turnedBy]
    congr 2
    · rw [Complex.im_ofReal_mul, Complex.conj_im, hr]
      ring
    · congr 2
      · rw [Complex.div_ofNat_re, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul',
          Complex.one_re, Real.cos_sq']
        ring
      · rw [Complex.div_ofNat_im, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Real.sin_two_mul,
          Complex.one_im]
        ring
  have h5 : turnedBy N (r * Complex.exp (-(θ : ℝ) * Complex.I)) =
      (r * Real.cos θ) • N - (r * Real.sin θ) • (1 : ℍ[ℝ]) := by
    rw [turnedBy, Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.cos_neg, mul_neg,
      neg_smul, sub_eq_add_neg]
  have h7 : (Complex.I * Complex.exp (-(θ : ℝ) * Complex.I)).re = Real.sin θ := by
    rw [Complex.I_mul_re, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg, neg_neg]
  refine (frameDeriv_turnedBy (e := coverFrame n u) contDiff_angleFun i z).trans ?_
  rw [← hζ, h3, h5, h4, heightTurn_eq, ← hθ, h7]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, ← mul_assoc, hN, neg_mul]
  linear_combination (norm := module) -(Real.sin θ * Real.sin_sq_add_cos_sq θ) • dN

/-! ### All heights -/

/-- **The gauge transformation** of the right end: the rotation, continued such that it changes its
sign under the translation by `i` and the element `a`. -/
def rightGauge (a : Fin 2 → ℤˣ) (t : ℝ) (p : curveRoots.Cover) : ℍ[ℝ] :=
  (-1 : ℝ) ^ round t • heightTurn (coverNormal (a ^ (-round t) • p)) (t - round t)

variable (a : Fin 2 → ℤˣ)

/-- The gauge transformation near the height `k`. -/
theorem rightGauge_eq {t : ℝ} {k : ℤ} (h : |t - k| < 3 / 4) (p : curveRoots.Cover) :
    rightGauge a t p = (-1 : ℝ) ^ k • heightTurn (coverNormal (a ^ (-k) • p)) (t - k) := by
  have h1 := abs_le.1 (abs_sub_round t)
  have h2 := abs_lt.1 h
  rw [rightGauge]
  have h3 : round t = k - 1 ∨ round t = k ∨ round t = k + 1 := by
    have h4 : ((k - 2 : ℤ) : ℝ) < round t := by push_cast; linarith
    have h5 : (round t : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
    have h6 := Int.cast_lt.1 h4
    have h7 := Int.cast_lt.1 h5
    omega
  rcases h3 with h3 | h3 | h3
  · rw [h3] at h1 ⊢
    push_cast at h1 ⊢
    rw [heightTurn_of_ge _ (by linarith), heightTurn_of_le _ (by linarith),
      zpow_sub_one₀ (by norm_num)]
    simp
  · rw [h3]
  · rw [h3] at h1 ⊢
    push_cast at h1 ⊢
    rw [heightTurn_of_le _ (by linarith), heightTurn_of_ge _ (by linarith),
      zpow_add_one₀ (by norm_num)]
    simp

theorem norm_rightGauge (t : ℝ) (p : curveRoots.Cover) : ‖rightGauge a t p‖ = 1 := by
  rw [rightGauge, norm_smul, norm_heightTurn (coverNormal_mul_self _), norm_zpow]
  simp

/-- **The translation** changes the sign. -/
theorem rightGauge_add_one (t : ℝ) (p : curveRoots.Cover) :
    rightGauge a (t + 1) (a • p) = -rightGauge a t p := by
  rw [rightGauge, rightGauge, round_add_one, zpow_add_one₀ (by norm_num), smul_smul,
    ← zpow_add_one, neg_add, neg_add_cancel_right]
  push_cast
  rw [add_sub_add_right_eq_sub]
  simp

/-- The gauge transformation is twisted. -/
theorem rightGauge_smul (g : Fin 2 → ℤˣ) (t : ℝ) (p : curveRoots.Cover) :
    rightGauge a t (g • p) = pairTwist g * rightGauge a t p * (pairTwist g)⁻¹ := by
  have h0 : pairTwist g ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_pairTwist]; exact one_ne_zero)
  rw [rightGauge, rightGauge, smul_smul, mul_comm, ← smul_smul, coverNormal_smul, heightTurn,
    turnedBy_conj h0, heightTurn, mul_smul_comm, smul_mul_assoc]

/-- The translation by a multiple of `i` with the power of `a` that belongs to it. -/
private def shift (k : ℤ) (z : ℂ × curveRoots.Cover) : ℂ × curveRoots.Cover :=
  (z.1 + (-k : ℤ) * Complex.I, a ^ (-k) • z.2)

private theorem contMDiff_shift (k : ℤ) :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (shift a k) :=
  ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk
    ((RootData.contMDiff_smul _).comp contMDiff_snd)

/-- The gauge transformation near a point. -/
private theorem eventually_rightGauge_eq (z : ℂ × curveRoots.Cover) :
    (fun z : ℂ × curveRoots.Cover => rightGauge a z.1.im z.2) =ᶠ[𝓝 z] fun w =>
      (-1 : ℝ) ^ round z.1.im •
        heightTurn (coverNormal (shift a (round z.1.im) w).2) (shift a (round z.1.im) w).1.im := by
  have h1 : ContinuousAt (fun w : ℂ × curveRoots.Cover => |w.1.im - round z.1.im|) z := by fun_prop
  filter_upwards [h1.eventually_lt continuousAt_const
    (show |z.1.im - round z.1.im| < 3 / 4 by linarith [abs_sub_round z.1.im])] with w hw
  rw [rightGauge_eq a hw]
  simp [shift, sub_eq_add_neg]

theorem contMDiff_rightGauge : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞
    fun z : ℂ × curveRoots.Cover => rightGauge a z.1.im z.2 := fun z =>
  (((-1 : ℝ) ^ round z.1.im • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp
    (contMDiff_heightTurn.comp (contMDiff_shift a (round z.1.im))) z).congr_of_eventuallyEq
      (eventually_rightGauge_eq a z)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {P : ℂ × curveRoots.Cover → M} {a} (hP : IsStripCover a (coverFrame n u) e τ P)

/-- **The first connection on the right end** is the derivative of the gauge transformation, divided
by it. -/
theorem frameDeriv_rightGauge (i : Fin 4) {z : ℂ × curveRoots.Cover} (hz : 3 / 2 < z.1.re) :
    frameDeriv (coverFrame n u) i (fun z => rightGauge a z.1.im z.2) z =
      rightGauge a z.1.im z.2 * curveStart hP i (P z) := by
  set k := round z.1.im
  have h1 : P (shift a k z) = P z := eq_add_intCast_mul_I hP.add_I (-k) z.1 z.2
  have hs := (contMDiff_shift a k z).mdifferentiableAt (by simp)
  have h2 : mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (shift a k) z
      (coverFrame n u i z) = coverFrame n u i (shift a k z) := by
    refine ((hP.isLocalDiffeomorph (shift a k z)).mfderivToContinuousLinearEquiv
      (by simp)).injective ?_
    have h3 : P ∘ shift a k = P := funext fun z => eq_add_intCast_mul_I hP.add_I (-k) z.1 z.2
    have h4 := mfderiv_comp z ((hP.isLocalDiffeomorph.contMDiff _).mdifferentiableAt (by simp)) hs
    rw [h3] at h4
    refine (congrArg (fun L => L (coverFrame n u i z)) h4).symm.trans ?_
    refine (hP.mfderiv_eq z i).trans (Eq.trans ?_ (hP.mfderiv_eq (shift a k z) i).symm)
    rw [h1]
  have h3 : |(shift a k z).1.im| < 3 / 4 := by
    have h4 := abs_sub_round z.1.im
    simp only [shift, Complex.add_im, Complex.mul_I_im, Complex.intCast_re]
    push_cast
    rw [← sub_eq_add_neg]
    linarith
  have h4 : 3 / 2 < (shift a k z).1.re := by simpa [shift] using hz
  have h5 : frameDeriv (coverFrame n u) i (fun z => rightGauge a z.1.im z.2) z =
      frameDeriv (coverFrame n u) i (fun w => (-1 : ℝ) ^ k •
        heightTurn (coverNormal (shift a k w).2) (shift a k w).1.im) z := by
    rw [frameDeriv, frameDeriv, (eventually_rightGauge_eq a z).mfderiv_eq]
    rfl
  have h6 := contMDiff_heightTurn.comp (contMDiff_shift a k)
  rw [h5]
  refine (frameDeriv_clm_apply (coverFrame n u) i ((-1 : ℝ) ^ k • ContinuousLinearMap.id ℝ ℍ[ℝ])
    ((h6 z).mdifferentiableAt (by simp))).trans ?_
  refine (congrArg ((-1 : ℝ) ^ k • · : ℍ[ℝ] → ℍ[ℝ]) ((frameDeriv_eq_of_mfderiv hs h2
    ((contMDiff_heightTurn _).mdifferentiableAt (by simp))).trans
      (frameDeriv_heightTurn i h4))).trans ?_
  rw [← h1, curveStart, hP.descend_apply (isStripFun_stripStart a i) h3, ← smul_mul_assoc]
  exact congrArg (· * _) (eventually_rightGauge_eq a z).self_of_nhds.symm

end FurtherProofs.PropertyP
