/-
A surface of finite area is compact apart from its cusps.
-/
import Canon.Lemmas.Kleinian.FiniteArea.Cusps
import Canon.Lemmas.Kleinian.Uniformisation.HalfPlaneAutomorphism

/-!
# Compact apart from cusps

In a discrete subgroup of `SL(2, ℝ)` with a set of finite area meeting all orbits, every point of
the plane is within a bounded distance of the orbit of `i` or in the horodisc of a cusp.  Otherwise
points nearer to `i` than to the rest of its orbit would go to a boundary point at which, put at
`∞`, no point of the orbit is higher than `i`; so there is a translation and the points are in
its horodisc.

## Main results

* `Kleinian.FiniteArea.exists_eq_rotationAtI_smul_imAxis`: polar coordinates about `i`.
* `Kleinian.FiniteArea.exists_dist_le_or_mem_horodisc`: compact apart from cusps.
-/

open Matrix Filter Topology UpperHalfPlane MeasureTheory Set
open Kleinian.Uniformisation (rotationAtI)
open scoped MatrixGroups ENNReal Real

noncomputable section

namespace Kleinian.FiniteArea

/-- The entries of a rotation. -/
theorem val_rotationAtI (t : ℝ) :
    (rotationAtI t).val = !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] :=
  rfl

/-- Rotations add. -/
theorem rotationAtI_add (s t : ℝ) : rotationAtI (s + t) = rotationAtI s * rotationAtI t := by
  refine sl_ext ?_ ?_ ?_ ?_ <;>
    simp [val_rotationAtI, Matrix.mul_apply, Real.cos_add, Real.sin_add] <;> ring

/-- No rotation. -/
theorem rotationAtI_zero : rotationAtI 0 = 1 := by
  refine sl_ext ?_ ?_ ?_ ?_ <;> simp [val_rotationAtI]

/-- The inverse of a rotation. -/
theorem rotationAtI_inv (t : ℝ) : (rotationAtI t)⁻¹ = rotationAtI (-t) := by
  rw [inv_eq_iff_mul_eq_one, ← rotationAtI_add, add_neg_cancel, rotationAtI_zero]

/-- Rotations fix `i`. -/
theorem rotationAtI_smul_I (t : ℝ) : rotationAtI t • I = I := by
  rw [smul_eq_self_iff_fixQuadratic, fixQuadratic]
  simp [val_rotationAtI]

/-- Rotations depend continuously on the angle. -/
theorem continuous_rotationAtI : Continuous rotationAtI := by
  refine continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j => ?_)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The real part of an image. -/
theorem re_smul_sl (g : SL(2, ℝ)) (z : ℍ) :
    (g • z).re = ((g 0 0 * z.re + g 0 1) * (g 1 0 * z.re + g 1 1) + g 0 0 * g 1 0 * z.im ^ 2) /
      ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) := by
  show ((g • z : ℍ) : ℂ).re = _
  rw [coe_specialLinearGroup_apply]
  simp [Complex.div_re, Complex.normSq_apply]
  ring

/-- The point `i e ^ t` seen from `i`. -/
theorem dist_I_imAxis (t : ℝ) : dist I (imAxis t) = |t| := by
  have hI : (I : ℍ) = imAxis 0 :=
    UpperHalfPlane.ext (Complex.ext (by simp) (by simp [imAxis]))
  rw [hI, isometry_imAxis.dist_eq, Real.dist_eq, zero_sub, abs_neg]

/-- **Polar coordinates** about `i`. -/
theorem exists_eq_rotationAtI_smul_imAxis (z : ℍ) :
    ∃ φ ∈ Icc (-π) 0, z = rotationAtI φ • imAxis (dist I z) := by
  obtain ⟨θ, hθ, hre⟩ : ∃ θ ∈ Icc (0 : ℝ) (π / 2), (rotationAtI θ • z).re = 0 := by
    set N : ℝ → ℝ := fun t => (Real.cos t * z.re + Real.sin t) * (-Real.sin t * z.re + Real.cos t) +
      Real.cos t * -Real.sin t * z.im ^ 2
    have hN : ContinuousOn N (uIcc 0 (π / 2)) :=
      Continuous.continuousOn (by simp only [N]; fun_prop)
    have h0 : (0 : ℝ) ∈ uIcc (N 0) (N (π / 2)) := by
      simp only [N, Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
        neg_zero, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, neg_mul]
      rcases le_total 0 z.re with h | h
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, h⟩)
      · exact mem_uIcc.2 (Or.inl ⟨h, by linarith⟩)
    obtain ⟨θ, hθ, h⟩ := intermediate_value_uIcc hN h0
    rw [uIcc_of_le (by positivity)] at hθ
    refine ⟨θ, hθ, ?_⟩
    rw [re_smul_sl]
    simp only [N] at h
    simp [val_rotationAtI]
    left
    linear_combination h
  set s := Real.log (rotationAtI θ • z).im
  have hs : rotationAtI θ • z = imAxis s := eq_imAxis_of_re_eq_zero hre
  have hd : dist I z = |s| := by
    rw [← dist_smul (rotationAtI θ), rotationAtI_smul_I, hs, dist_I_imAxis]
  rcases le_total 0 s with h | h
  · refine ⟨-θ, ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩, ?_⟩
    rw [hd, abs_of_nonneg h, ← hs, ← rotationAtI_inv, inv_smul_smul]
  · refine ⟨-θ + -(π / 2), ⟨by linarith [hθ.2], by linarith [hθ.1, Real.pi_pos]⟩, ?_⟩
    have hq : rotationAtI (-(π / 2)) = slHalfTurn := by
      refine sl_ext ?_ ?_ ?_ ?_ <;> simp [val_rotationAtI, slHalfTurn]
    rw [hd, abs_of_nonpos h, rotationAtI_add, mul_smul, hq, slHalfTurn_smul_imAxis, neg_neg, ← hs,
      ← rotationAtI_inv, inv_smul_smul]

/-- Each orbit has a point nearest to `i`. -/
theorem exists_forall_dist_le (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (z : ℍ) :
    ∃ γ ∈ Γ, ∀ x ∈ Γ, dist (γ • I) z ≤ dist (x • I) z := by
  have hfin : {γ : SL(2, ℝ) | γ ∈ Γ ∧ dist (γ • I) z ≤ dist I z}.Finite :=
    (Gluing.finite_setOf_dist_le Γ I (2 * dist I z)).subset fun γ hγ =>
      ⟨hγ.1, by linarith [dist_triangle I z (γ • I), hγ.2, dist_comm z (γ • I)]⟩
  obtain ⟨γ, ⟨hγ, hle⟩, hmin⟩ :=
    Set.exists_min_image _ (fun γ : SL(2, ℝ) => dist (γ • I) z) hfin ⟨1, one_mem _, by simp⟩
  refine ⟨γ, hγ, fun x hx => ?_⟩
  by_cases h : dist (x • I) z ≤ dist I z
  · exact hmin x ⟨hx, h⟩
  · linarith

/-- A point above `i` on the axis is no nearer to `u` than to `i` only if `u` is low. -/
theorem mul_sub_le_sq_of_le_dist {u : ℍ} {t : ℝ} (ht : 0 ≤ t) (h : t ≤ dist u (imAxis t)) :
    (u.im - 1) * (Real.exp t ^ 2 - u.im) ≤ u.re ^ 2 := by
  have hc : Real.cosh t ≤ Real.cosh (dist u (imAxis t)) :=
    Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg ht, abs_of_nonneg dist_nonneg])
  rw [UpperHalfPlane.cosh_dist', re_imAxis, im_imAxis, Real.cosh_eq, Real.exp_neg] at hc
  have hy := u.im_pos
  field_simp at hc
  nlinarith

/-- If the group has a translation by `b`, a point nearest to `i` is within `|b| / 2` of the
axis. -/
theorem abs_re_le_of_translation {Γ : Subgroup SL(2, ℝ)} {x : SL(2, ℝ)} (hx : x ∈ Γ)
    (h10 : x 1 0 = 0) (hd : x 0 0 = x 1 1) {w : ℍ}
    (hw : ∀ y ∈ Γ, dist I w ≤ dist (y • I) w) :
    |2 * (x 0 1 * x 0 0) * w.re| ≤ (x 0 1 * x 0 0) ^ 2 := by
  have key : ∀ y ∈ Γ, y 1 0 = 0 → y 0 0 = y 1 1 →
      2 * (y 0 1 * y 0 0) * w.re ≤ (y 0 1 * y 0 0) ^ 2 := by
    intro y hy y10 yd
    obtain ⟨hre, him⟩ := smul_of_translation y10 yd I
    have h := Real.cosh_le_cosh.2 (show |dist I w| ≤ |dist (y • I) w| by
      rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]; exact hw y hy)
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', hre, him] at h
    simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, zero_add, zero_sub] at h
    rw [div_le_div_iff_of_pos_right (by positivity)] at h
    nlinarith
  have h1 := key x hx h10 hd
  have h2 := key x⁻¹ (inv_mem hx) (by simp [Matrix.adjugate_fin_two, h10])
    (by simp [Matrix.adjugate_fin_two, hd])
  simp [Matrix.adjugate_fin_two, ← hd] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- Rotated high points of the axis are far from `0`. -/
theorem lt_normSq_rotationAtI_smul_imAxis {ψ t K : ℝ} (hK : 0 < K)
    (hs : 4 * K * Real.sin ψ ^ 2 ≤ 1) (hc : 1 / 2 < Real.cos ψ ^ 2)
    (ht : 4 * K < Real.exp t ^ 2) :
    K < Complex.normSq ((rotationAtI ψ • imAxis t : ℍ) : ℂ) := by
  rw [coe_specialLinearGroup_apply, map_div₀]
  have hexp := Real.exp_pos t
  simp [val_rotationAtI, coe_imAxis, Complex.normSq_apply, -Complex.ofReal_sin,
    -Complex.ofReal_cos]
  have hc1 : Real.cos ψ ^ 2 ≤ 1 := by nlinarith [Real.cos_sq_add_sin_sq ψ, sq_nonneg (Real.sin ψ)]
  rw [lt_div_iff₀ (by nlinarith [mul_self_nonneg (Real.sin ψ * Real.exp t)])]
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.exp t)),
    mul_le_mul_of_nonneg_left hc1 hK.le, mul_lt_mul_of_pos_right hc (pow_pos hexp 2),
    sq_nonneg (Real.sin ψ)]

/-- **Compact apart from cusps.** -/
theorem exists_dist_le_or_mem_horodisc (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] {D : Set ℍ}
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤) (hmeet : ∀ z, ∃ γ ∈ Γ, γ • z ∈ D) :
    ∃ C : ℝ, ∀ z, (∃ γ ∈ Γ, dist (γ • I) z ≤ C) ∨ ∃ g, IsCuspChart Γ g ∧ z ∈ horodisc g := by
  by_contra hcon
  push Not at hcon
  -- points nearest to `i` in their orbits, far away and outside the horodiscs
  have hex : ∀ n : ℕ, ∃ (φ : ℝ) (t : ℝ), φ ∈ Icc (-π) 0 ∧ (n : ℝ) ≤ t ∧
      (∀ x ∈ Γ, dist I (rotationAtI φ • imAxis t) ≤ dist (x • I) (rotationAtI φ • imAxis t)) ∧
      dist I (rotationAtI φ • imAxis t) = t ∧
      ∀ g, IsCuspChart Γ g → rotationAtI φ • imAxis t ∉ horodisc g := by
    intro n
    obtain ⟨z, hz, hzh⟩ := hcon n
    obtain ⟨γ, hγ, hmin⟩ := exists_forall_dist_le Γ z
    obtain ⟨φ, hφ, heq⟩ := exists_eq_rotationAtI_smul_imAxis (γ⁻¹ • z)
    have hd : dist I (γ⁻¹ • z) = dist (γ • I) z := by
      rw [← dist_smul γ, smul_inv_smul]
    refine ⟨φ, dist I (γ⁻¹ • z), hφ, by rw [hd]; exact (hz γ hγ).le, ?_, ?_, ?_⟩
    · intro x hx
      rw [← heq, hd, ← dist_smul γ (x • I), smul_inv_smul, ← mul_smul]
      exact hmin _ (mul_mem hγ hx)
    · rw [← heq]
    · intro g hg hmem
      rw [← heq] at hmem
      refine hzh _ (hg.mul_left hγ) ?_
      rwa [horodisc, mem_ofPred_eq, _root_.mul_inv_rev, mul_smul]
  choose φ t hφ htn hmin hdist hout using hex
  obtain ⟨a, -, σ, hσ, hlim⟩ := isCompact_Icc.tendsto_subseq (x := φ) hφ
  -- the limit direction at `∞`
  set k := rotationAtI a
  set Γ' := inCoords Γ k
  set w : ℕ → ℍ := fun n => rotationAtI (φ (σ n) - a) • imAxis (t (σ n))
  have hkw : ∀ n, k • w n = rotationAtI (φ (σ n)) • imAxis (t (σ n)) := fun n => by
    rw [← mul_smul, ← rotationAtI_add, add_sub_cancel]
  have hψ : Tendsto (fun n => φ (σ n) - a) atTop (𝓝 0) := by
    simpa using hlim.sub_const a
  have htlim : Tendsto (fun n => Real.exp (t (σ n)) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have h1 : (n : ℝ) ≤ t (σ n) := le_trans (by exact_mod_cast hσ.id_le n) (htn (σ n))
    have h2 := Real.add_one_le_exp (t (σ n))
    nlinarith
  have hI : ∀ (s : ℝ) (p : ℍ), dist I (rotationAtI s • p) = dist I p := fun s p => by
    nth_rw 1 [← rotationAtI_smul_I s]
    exact dist_smul _ _ _
  have hmin' : ∀ x ∈ Γ', ∀ n, dist I (w n) ≤ dist (x • I) (w n) := by
    intro x hx n
    rw [← hI a, hkw, ← dist_smul k (x • I), hkw]
    have e : k • x • I = (k * x * k⁻¹) • I := by
      rw [mul_smul, mul_smul, rotationAtI_inv, rotationAtI_smul_I]
    rw [e]
    exact hmin (σ n) _ (mem_inCoords.1 hx)
  have hlow : ∀ x ∈ Γ', (x • I).im ≤ 1 := by
    intro x hx
    by_contra hlt
    rw [not_le] at hlt
    set u : ℕ → ℍ := fun n => (rotationAtI (φ (σ n) - a))⁻¹ • x • I
    have hu : Tendsto u atTop (𝓝 (x • I)) := by
      have h0 : Tendsto (fun n => -(φ (σ n) - a)) atTop (𝓝 0) := by simpa using hψ.neg
      have h := ((continuous_rotationAtI.tendsto 0).comp h0).smul_const (x • I)
      simpa [u, rotationAtI_inv, rotationAtI_zero, Function.comp_def] using h
    have hure := (UpperHalfPlane.continuous_re.tendsto _).comp hu
    have huim := (UpperHalfPlane.continuous_im.tendsto _).comp hu
    have hineq : ∀ n, ((u n).im - 1) * (Real.exp (t (σ n)) ^ 2 - (u n).im) ≤ (u n).re ^ 2 := by
      intro n
      have ht0 : 0 ≤ t (σ n) := le_trans (Nat.cast_nonneg _) (htn _)
      refine mul_sub_le_sq_of_le_dist ht0 ?_
      have h := hmin' x hx n
      rw [hI, dist_I_imAxis, abs_of_nonneg ht0] at h
      rwa [← dist_smul (rotationAtI (φ (σ n) - a)), smul_inv_smul]
    -- the bound on the orbit point is exceeded
    have hbound : Tendsto (fun n => (u n).im + (u n).re ^ 2 / ((u n).im - 1)) atTop
        (𝓝 ((x • I).im + (x • I).re ^ 2 / ((x • I).im - 1))) :=
      huim.add ((hure.pow 2).div (huim.sub_const 1) (by linarith))
    obtain ⟨n, hn1, hn2, hn3⟩ := ((huim.eventually (eventually_gt_nhds hlt)).and
      ((htlim.eventually_gt_atTop ((x • I).im + (x • I).re ^ 2 / ((x • I).im - 1) + 1)).and
      (hbound.eventually (eventually_lt_nhds (lt_add_one _))))).exists
    have h := hineq n
    simp only [Function.comp_apply] at hn1
    have : (u n).im + (u n).re ^ 2 / ((u n).im - 1) < Real.exp (t (σ n)) ^ 2 := hn3.trans hn2
    rw [← sub_pos] at hn1
    have h' : Real.exp (t (σ n)) ^ 2 - (u n).im ≤ (u n).re ^ 2 / ((u n).im - 1) := by
      rw [le_div_iff₀ hn1]; linarith
    linarith
  -- so there is a translation and the points are high
  have hD' : MeasurableSet ((k • ·) ⁻¹' D) :=
    (continuous_const_smul k).measurable hD
  have hfin' : volume ((k • ·) ⁻¹' D) ≠ ⊤ := by
    rwa [show volume ((k • ·) ⁻¹' D) = volume D from
      SMulInvariantMeasure.measure_preimage_smul (k : GL (Fin 2) ℝ) hD]
  have hmeet' : ∀ z, ∃ γ ∈ Γ', γ • z ∈ (k • ·) ⁻¹' D := fun z => by
    obtain ⟨γ, hγ, h⟩ := hmeet (k • z)
    refine ⟨k⁻¹ * γ * k, by simpa [Γ', mem_inCoords, mul_assoc] using hγ, ?_⟩
    simpa [mul_smul] using h
  obtain ⟨x, hx, x10, xd, x01⟩ := exists_translation_of_im_le_one Γ' hD' hfin' hmeet' hlow
  obtain ⟨b, hb, hchart⟩ := exists_isCuspChart_of_translation Γ' hx x10 xd x01
  set B := x 0 1 * x 0 0 with hB
  have hB0 : B ≠ 0 := mul_ne_zero x01 fun h => by
    simpa [h] using sq_apply_zero_zero_of_translation x10 xd
  set K : ℝ := B ^ 2 + 4 * (b ^ 2) ^ 2
  have hK : 0 < K := add_pos_of_pos_of_nonneg (pow_two_pos_of_ne_zero hB0) (by positivity)
  obtain ⟨n, hn1, hn2, hn3⟩ :=
    (((((Real.continuous_sin.tendsto 0).comp hψ).pow 2).const_mul (4 * K) |>.eventually
        (eventually_le_nhds (show 4 * K * Real.sin 0 ^ 2 < 1 by simp))).and
      ((((Real.continuous_cos.tendsto 0).comp hψ).pow 2).eventually
        (eventually_gt_nhds (show (1 / 2 : ℝ) < Real.cos 0 ^ 2 by norm_num)) |>.and
      (htlim.eventually_gt_atTop (4 * K)))).exists
  have hbig := lt_normSq_rotationAtI_smul_imAxis hK hn1 hn2 hn3
  have hstrip := abs_re_le_of_translation hx x10 xd fun y hy => hmin' y hy n
  rw [← hB] at hstrip
  have hre : (w n).re ^ 2 ≤ B ^ 2 := by
    rw [sq_le_sq]
    rw [abs_mul, abs_mul, abs_two, ← sq_abs B, sq, mul_comm 2 |B|, mul_assoc] at hstrip
    nlinarith [le_of_mul_le_mul_left hstrip (abs_pos.2 hB0), abs_nonneg (w n).re]
  refine hout (σ n) (k * slDilation b hb)
    (by rwa [IsCuspChart, ← inCoords_inCoords]) ?_
  rw [horodisc, mem_ofPred_eq, ← hkw, _root_.mul_inv_rev, mul_smul, inv_smul_smul]
  have him : (w n).im = b ^ 2 * ((slDilation b hb)⁻¹ • w n).im := by
    conv_lhs => rw [← smul_inv_smul (slDilation b hb) (w n)]
    have h := congrArg Complex.im (coe_slDilation_smul b hb ((slDilation b hb)⁻¹ • w n))
    rwa [Complex.im_ofReal_mul] at h
  have hw2 : (2 * b ^ 2) ^ 2 < (w n).im ^ 2 := by
    have : K < (w n).re ^ 2 + (w n).im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using hbig
    nlinarith
  have h2 := lt_of_pow_lt_pow_left₀ 2 (w n).im_pos.le hw2
  rw [him] at h2
  nlinarith [pow_two_pos_of_ne_zero hb]

end Kleinian.FiniteArea
