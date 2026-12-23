/-
The boundary conditions of a short axis in the frame of its tangent, normal and covector.
-/
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.KnotContact.WeightUnique
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Flow
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.Signs

/-!
# The frame of a chord on a line through the origin

Let the structure at the ends of a chord be that carried by the Reeb flow, and let the tangents of
the knot there be opposite.  In the complex frame of the unit tangent `T`, of the product `N` of `T`
and the covector, and of the covector, both boundary conditions are diagonal.  If the chord has
degree one, then from its start to its end the line of `T` can turn by less than `π`, that of `N` by
an angle between `-2 π` and `-π`, and that of the covector not at all.  A symmetry that fixes the
chord acts on the three vectors by signs.

## Main definition

* `KnotContact.KnotIsometry.frameSign`: the signs.

## Main results

* `KnotContact.exists_turns_of_axis`: the turns.
* `KnotContact.KnotIsometry.map_axisFrame`, `KnotContact.KnotIsometry.coordinates_realFrame`: the
  action of a symmetry.
-/

open Set
open scoped RealInnerProductSpace
open Complex (I)

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {x : Phase} {c : ReebChord K}
  {b : Fin 3 → Space} {R : Vec ≃L[ℂ] Vec}

/-- A basis of space is a complex frame. -/
theorem exists_realFrame (hb : LinearIndependent ℝ b) :
    ∃ R : Vec ≃L[ℂ] Vec, ∀ ζ i, R ζ i = ∑ j, ζ j * (b j i : ℂ) := by
  have hli : LinearIndependent ℂ fun j : Fin 3 => (fun i => (b j i : ℂ) : Vec) := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have h (L : ℂ →L[ℝ] ℝ) (hL : ∀ (z : ℂ) (t : ℝ), L (z * t) = L z * t) : ∀ i, L (g i) = 0 := by
      refine Fintype.linearIndependent_iff.1 hb _ (PiLp.ext fun i => ?_)
      simpa [hL] using congrArg L (congrFun hg i)
    exact fun i => Complex.ext (h Complex.reCLM (fun z t => by simp) i)
      (h Complex.imCLM (fun z t => by simp) i)
  refine ⟨(basisOfLinearIndependentOfCardEqFinrank hli
    (by simp)).equivFun.symm.toContinuousLinearEquiv, fun ζ i => ?_⟩
  simp [Module.Basis.equivFun_symm_apply]

namespace KnotIsometry

variable (σ : KnotSymmetry K)

/-- The signs by which a symmetry acts on the frame of the cone. -/
def frameSign (i : Fin 3) : ℝˣ :=
  ![σ.slope, σ.slope * σ.sign, 1] i

theorem frameSign_mul_self (i : Fin 3) : (σ.frameSign i : ℝ) * σ.frameSign i = 1 := by
  rw [← Units.val_mul, Units.val_eq_one]
  fin_cases i
  · exact σ.slope_mul_self
  · exact (mul_mul_mul_comm _ _ _ _).trans (by rw [σ.slope_mul_self, σ.sign_mul_self, one_mul])
  · exact one_mul 1

variable {σ}

/-- A symmetry that acts on a basis by signs does so on the complex frame. -/
theorem coordinates_realFrame (hR : ∀ ζ i, R ζ i = ∑ j, ζ j * (b j i : ℂ))
    (hb : ∀ j, σ.map (b j) = (σ.frameSign j : ℝ) • b j) (ζ : Vec) :
    σ.coordinates (R ζ) = R fun j => σ.frameSign j * ζ j := by
  have h (y : Space) : σ.coordinates (fun i => (y i : ℂ)) = fun i => (σ.map y i : ℂ) := by
    funext i
    simp [coordinates, complexAction_apply, isometry_apply σ.map y i]
  have h1 : R ζ = ∑ j, ζ j • (fun i => (b j i : ℂ) : Vec) := by
    funext i
    simp [hR]
  rw [h1, map_sum]
  funext i
  simp only [map_smul, h, hb, Finset.sum_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, hR]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem symm_coordinates_realFrame (hR : ∀ ζ i, R ζ i = ∑ j, ζ j * (b j i : ℂ))
    (hb : ∀ j, σ.map (b j) = (σ.frameSign j : ℝ) • b j) (y : Vec) (j : Fin 3) :
    R.symm (σ.coordinates.symm y) j = σ.frameSign j * R.symm y j := by
  obtain ⟨ζ, rfl⟩ := σ.coordinates.surjective y
  obtain ⟨ζ, rfl⟩ := R.surjective ζ
  rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply,
    coordinates_realFrame hR hb, ContinuousLinearEquiv.symm_apply_apply, ← mul_assoc,
    ← Complex.ofReal_mul, σ.frameSign_mul_self, Complex.ofReal_one, one_mul]

/-- **A symmetry that fixes a chord** acts on the tangent, the normal and the covector by signs. -/
theorem map_axisFrame (hσ : σ.chord c = c) {T : Space} {t : ℝ}
    (hT : T = t • deriv (K 0) (parameter K c.start.1)) (j : Fin 3) :
    σ.map (![T, cross T c.start.2, c.start.2] j) =
      (σ.frameSign j : ℝ) • ![T, cross T c.start.2, c.start.2] j := by
  have hst : σ.lift c.start = c.start := congrArg ReebChord.start hσ
  have hq : σ.map c.start.1 = c.start.1 := congrArg Prod.fst hst
  have hp : σ.map c.start.2 = c.start.2 := congrArg Prod.snd hst
  have hv : σ.map T = (σ.slope : ℝ) • T := by
    obtain ⟨s, hs, -⟩ := c.start_mem
    have h := (σ.deriv_parameter_map (q := c.start.1) ⟨s, hs⟩).1
    rw [hq] at h
    have h1 : σ.map (deriv (K 0) (parameter K c.start.1)) =
        (σ.slope : ℝ) • deriv (K 0) (parameter K c.start.1) := by
      nth_rw 2 [h]
      rw [smul_smul, σ.slope_mul_slope, one_smul]
    rw [hT, map_smul, h1, smul_comm]
  have hN : σ.map (cross T c.start.2) = ((σ.slope : ℝ) * σ.sign) • cross T c.start.2 := by
    have h := σ.map_cross T c.start.2
    have hs : (σ.sign : ℝ) * σ.sign = 1 := by rw [← Units.val_mul, σ.sign_mul_self, Units.val_one]
    have hc : cross ((σ.slope : ℝ) • T) c.start.2 = (σ.slope : ℝ) • cross T c.start.2 := by
      simp [cross]
    rw [hv, hp, hc, Units.smul_def] at h
    rw [mul_comm, mul_smul, h, smul_smul, hs, one_smul]
  fin_cases j
  · exact hv
  · exact hN
  · exact hp.trans (one_smul ℝ _).symm

end KnotIsometry

/-- The complex frame at a point of a line through the origin. -/
theorem inverse_complexFrame_line (hJ : J x = flowStructure x) (hn : ‖x.2‖ = 1) {h : ℝ}
    (hx : x.1 = h • x.2) (u : Space) {w : Space} (hw : ⟪x.2, w⟫ = 0) (t : ℝ) :
    (complexFrame J x).inverse (u, w + t • x.2) =
      fun i => u i - (h + I) * w i - I * t * x.2 i := by
  have hx0 : x.2 ≠ 0 := fun e => by simp [e] at hn
  have hc : complexFrame J x = complexFrame flowStructure x := by
    rw [complexFrame, complexFrame, hJ]
  rw [hc]
  refine inverse_complexFrame_flowStructure hx0 ?_
  have hl : ⟪x.2, x.1⟫ = h := by
    rw [hx, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  have hr : (horizontalRe fun i => u i - (h + I) * w i - I * t * x.2 i).1 = u - h • w := by
    ext i
    simp [horizontalRe]
  have hi : (horizontalIm fun i => u i - (h + I) * w i - I * t * x.2 i).1 = -(w + t • x.2) := by
    ext i
    simp [horizontalIm]
    ring
  have hp : ⟪x.2, -(w + t • x.2)⟫ = -t := by
    rw [inner_neg_right, inner_add_right, hw, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
      one_pow, mul_one, zero_add]
  rw [complexFrame_flowStructure, flowStructure_horizontal, hr, hi, hl, hn, hp]
  refine Prod.ext ?_ ?_ <;> module

/-- The boundary condition at a point of a line through the origin.  The velocity of the knot is
`m • T`, and `ε • N` is its product with the covector, divided by its length. -/
theorem coneCondition_line (hK : x ∈ conormalCone K) (hJ : J x = flowStructure x) (hn : ‖x.2‖ = 1)
    {h : ℝ}
    (hx : x.1 = h • x.2) {T N : Space} (hR : ∀ ζ i, R ζ i = ∑ j, ζ j * (![T, N, x.2] j i : ℂ))
    (hT : ⟪x.2, T⟫ = 0) (hN : ⟪x.2, N⟫ = 0) {m ε κ : ℝ}
    (hv : deriv (K 0) (parameter K x.1) = m • T) (hε : cross (‖m • T‖⁻¹ • m • T) x.2 = ε • N)
    (hκ : κ = -⟪x.2, deriv (deriv (K 0)) (parameter K x.1)⟫ / ⟪m • T, m • T⟫) (v : Fin 3 → ℝ) :
    coneCondition K J x v =
      R fun i => v i * ![m * (1 - κ * (h + I)), -(ε * (h + I)), -I] i := by
  have hw : ⟪x.2, (v 0 * κ * m) • T + (v 1 * ε) • N⟫ = 0 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hT, hN, mul_zero, mul_zero,
      add_zero]
  have he : coneFrame K x v =
      ((v 0 * m) • T, ((v 0 * κ * m) • T + (v 1 * ε) • N) + v 2 • x.2) := by
    simp only [FurtherNotions.ConormalCone.coneFrame_eq hK, hv, hε, ← hκ]
    simp [Fin.sum_univ_three, smul_smul, mul_assoc]
  rw [coneCondition, ContinuousLinearMap.comp_apply, he, inverse_complexFrame_line hJ hn hx _ hw]
  funext i
  rw [hR, Fin.sum_univ_three]
  simp
  ring

/-- An exponential that turns by less than `π` carries a number to one on its left. -/
theorem exists_mul_exp_eq {z z' : ℂ} (h : 0 < (z' * (starRingEnd ℂ) z).im) :
    z ≠ 0 ∧ ∃ κ : ℂ, 0 < κ.im ∧ κ.im < 1 ∧ z * Complex.exp (Real.pi * κ) = z' := by
  have hz : z ≠ 0 := by
    rintro rfl
    simp at h
  have hz' : z' ≠ 0 := by
    rintro rfl
    simp at h
  have him : 0 < (z' / z).im := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, Complex.im_mul_ofReal]
    exact mul_pos h (inv_pos.2 (Complex.normSq_pos.2 hz))
  have h0 : 0 < (z' / z).arg := (Complex.arg_nonneg_iff.2 him.le).lt_of_ne fun e =>
    him.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨hz, Complex.log (z' / z) / Real.pi, ?_, ?_, ?_⟩
  · rw [Complex.div_ofReal_im, Complex.log_im]
    exact div_pos h0 Real.pi_pos
  · rw [Complex.div_ofReal_im, Complex.log_im, div_lt_one Real.pi_pos]
    exact Complex.arg_lt_pi_iff.2 (Or.inr him.ne')
  · rw [mul_div_cancel₀ _ hpi, Complex.exp_log (div_ne_zero hz' hz), mul_div_cancel₀ _ hz]

/-- The unit tangent, the normal and the covector at the start of a chord are a basis. -/
theorem linearIndependent_axisFrame {T : Space} (hT : T =
    ‖deriv (K 0) (parameter K c.start.1)‖⁻¹ • deriv (K 0) (parameter K c.start.1)) :
    ‖T‖ = 1 ∧ ⟪c.start.2, T⟫ = 0 ∧ LinearIndependent ℝ ![T, cross T c.start.2, c.start.2] := by
  have h0 := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 (parameter K c.start.1))
  have hT1 : ‖T‖ = 1 := by rw [hT, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  have hT0 : T ≠ 0 := fun e => by simp [e] at hT1
  have hp0 := chord_covector_ne_zero c
  have hTp : ⟪c.start.2, T⟫ = 0 := by
    obtain ⟨s, hs, -, hps⟩ := c.start_mem
    rw [← (deriv_parameter K s).1, hs] at hps
    rw [hT, real_inner_smul_right, hps, mul_zero]
  have hN0 : cross T c.start.2 ≠ 0 := fun e => by
    have h := inner_cross_cross T c.start.2 c.start.2
    rw [e, inner_zero_left, hTp, mul_zero, sub_zero] at h
    simp [hT0, hp0] at h
  obtain ⟨i1, i2⟩ := inner_self_cross T c.start.2
  refine ⟨hT1, hTp, linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) (fun i => ?_)
    fun i j hij => ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> fin_cases j <;> simp at hij <;>
      first | assumption | exact (real_inner_comm _ _).trans (by assumption)

/-- **The boundary conditions at the two ends of a short axis.** -/
theorem exists_turns_of_axis {a b : ℝ} (hdeg : c.degree = 1) (ha : c.start.1 = a • c.start.2)
    (hb : 0 < b)
    (hw : deriv (K 0) (parameter K c.finish.1) = -(b • deriv (K 0) (parameter K c.start.1)))
    (h0 : J c.start = flowStructure c.start) (h1 : J c.finish = flowStructure c.finish) {T : Space}
    (hT : T = ‖deriv (K 0) (parameter K c.start.1)‖⁻¹ • deriv (K 0) (parameter K c.start.1))
    (hR : ∀ ζ i, R ζ i = ∑ j, ζ j * (![T, cross T c.start.2, c.start.2] j i : ℂ)) :
    ∃ γ κ : Fin 3 → ℂ, γ 0 ≠ 0 ∧ (γ 1).im ≠ 0 ∧ γ 2 = -I ∧ 0 < (κ 0).im ∧ (κ 0).im < 1 ∧
      -2 < (κ 1).im ∧ (κ 1).im < -1 ∧ κ 2 = 0 ∧
      (∀ v, coneCondition K J c.start v = R fun i => v i * γ i) ∧
      ∀ v, coneCondition K J c.finish v =
        R fun i => v i * (γ i * Complex.exp (Real.pi * κ i)) := by
  have hn := norm_chord_covector c
  obtain ⟨hnT, hp1, -⟩ := linearIndependent_axisFrame hT
  set v := deriv (K 0) (parameter K c.start.1)
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 (K.deriv_ne_zero 0 _)
  have hp2 : ⟪c.start.2, cross T c.start.2⟫ = 0 := (inner_self_cross _ _).2
  have hT1 : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hnT, one_pow]
  have hv : v = ‖v‖ • T := by rw [hT, smul_inv_smul₀ hnv.ne']
  have hw' : deriv (K 0) (parameter K c.finish.1) = (-(b * ‖v‖)) • T := by
    rw [hw, neg_smul, mul_smul, ← hv]
  have hfin : c.finish.1 = (a + c.length) • c.finish.2 := by
    change c.start.1 + c.length • c.start.2 = (a + c.length) • c.start.2
    rw [ha, add_smul]
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀, κ₀ = -⟪c.start.2, deriv (deriv (K 0)) (parameter K c.start.1)⟫ /
    ⟪‖v‖ • T, ‖v‖ • T⟫ := ⟨_, rfl⟩
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁, κ₁ = -⟪c.finish.2, deriv (deriv (K 0)) (parameter K c.finish.1)⟫ /
    ⟪(-(b * ‖v‖)) • T, (-(b * ‖v‖)) • T⟫ := ⟨_, rfl⟩
  have hs := coneCondition_line (FurtherNotions.ConormalCone.start_mem c) h0 hn ha hR hp1 hp2 hv (ε := 1)
    (by rw [norm_smul, norm_norm, hnT, mul_one, inv_smul_smul₀ hnv.ne', one_smul]) hκ₀
  have hf := coneCondition_line (FurtherNotions.ConormalCone.finish_mem c) h1 hn hfin hR hp1 hp2 hw' (ε := -1) (by
    have hbv : 0 < b * ‖v‖ := mul_pos hb hnv
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hbv.le, hnT, mul_one, smul_smul, mul_neg,
      inv_mul_cancel₀ hbv.ne', neg_one_smul, neg_one_smul]
    simp only [cross, WithLp.ofLp_neg, map_neg, LinearMap.neg_apply, WithLp.toLp_neg]
    rfl) hκ₁
  have hneg : κ₀ - κ₁ - c.length * κ₀ * κ₁ < 0 := by
    have hdet : c.hessian.det < 0 := by
      by_contra h
      rw [ReebChord.degree, if_neg h] at hdeg
      split_ifs at hdeg
      omega
    have hd : c.start.1 - c.finish.1 = -(c.length • c.start.2) := by
      simp [ReebChord.finish, reebFlow]
    have hvT : ⟪v, T⟫ = ‖v‖ := by rw [hv, real_inner_smul_left, hT1, mul_one, ← hv]
    have g0 : ⟪c.start.2, deriv (deriv (K 0)) (parameter K c.start.1)⟫ = -(κ₀ * ‖v‖ ^ 2) := by
      rw [hκ₀, real_inner_smul_left, real_inner_smul_right, hT1]
      field_simp
    have g1 : ⟪c.start.2, deriv (deriv (K 0)) (parameter K c.finish.1)⟫ =
        -(κ₁ * (b * ‖v‖) ^ 2) := by
      rw [hκ₁, real_inner_smul_left, real_inner_smul_right, hT1]
      have := hb.ne'
      field_simp
      rfl
    simp only [ReebChord.hessian, Matrix.det_fin_two_of, hw', hd, inner_neg_left,
      real_inner_smul_left, real_inner_smul_right, hT1, g0, g1] at hdet
    change (⟪v, v⟫ + _) * _ - (-(_ * ⟪v, T⟫)) * (-(_ * ⟪v, T⟫)) < 0 at hdet
    rw [hvT, real_inner_self_eq_norm_sq] at hdet
    by_contra! h
    have hl := c.length_pos
    have := mul_nonneg (show 0 ≤ b ^ 2 * ‖v‖ ^ 4 * c.length by positivity) h
    linarith
  have hbv : 0 < ‖v‖ * (b * ‖v‖) := by positivity
  obtain ⟨hγ, κa, a0, a1, a2⟩ := exists_mul_exp_eq (z := ‖v‖ * (1 - κ₀ * (a + I)))
    (z' := (-(b * ‖v‖) : ℝ) * (1 - κ₁ * ((a + c.length : ℝ) + I))) (by
      have := mul_pos_of_neg_of_neg (neg_neg_of_pos hbv) hneg
      refine this.trans_eq ?_
      simp
      ring)
  obtain ⟨-, κb, b0, b1, b2⟩ := exists_mul_exp_eq (z := -((1 : ℝ) * (a + I)))
    (z' := -((-1 : ℝ) * ((a + c.length : ℝ) + I))) (by
      refine c.length_pos.trans_eq ?_
      simp)
  refine ⟨![‖v‖ * (1 - κ₀ * (a + I)), -((1 : ℝ) * (a + I)), -I], ![κa, κb - 2 * I, 0], hγ, by simp,
    rfl, a0, a1, ?_, ?_, rfl, hs, fun u => (hf u).trans (congrArg R (funext fun i => ?_))⟩
  · simp [b0]
  · simp
    linarith
  · have e : Complex.exp (Real.pi * (κb - 2 * I)) = Complex.exp (Real.pi * κb) := by
      rw [mul_sub, show (Real.pi : ℂ) * (2 * I) = 2 * Real.pi * I by ring,
        Complex.exp_periodic.sub_eq]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, a2]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, e, b2]
    · simp

end KnotContact

end
