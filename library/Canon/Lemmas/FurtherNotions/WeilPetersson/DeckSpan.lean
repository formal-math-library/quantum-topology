/-
The deck group of a hyperbolic surface of finite area spans all matrices.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Sheet
import Canon.Lemmas.Teichmuller.Penner.CuspNormalForm

/-!
# The deck group of a surface of finite area

The deck transformations of a hyperbolic surface of finite area have no common fixed point at
infinity.  Otherwise the stretchings of the half-plane away from this point would act on the
surface and divide its area.  So some deck transformation is hyperbolic, and the deck
transformations span the algebra of `2 × 2` matrices.

## Main statements

* `FurtherNotions.WeilPetersson.exists_det_mulVec_ne_zero`: there is no common fixed point at infinity.
* `FurtherNotions.WeilPetersson.exists_two_lt_abs_trace`: there is a hyperbolic deck transformation.
* `FurtherNotions.WeilPetersson.span_deckGroup`: the deck transformations span the matrices.
-/

open UpperHalfPlane MeasureTheory Matrix
open scoped MatrixGroups Pointwise

namespace FurtherNotions.WeilPetersson

open Teichmuller

/-- The half-plane stretched by two away from the point at infinity. -/
noncomputable def stretch : ℍ ≃ₜ ℍ where
  toFun z := ⟨⟨z.re, 2 * z.im⟩, mul_pos two_pos z.im_pos⟩
  invFun z := ⟨⟨z.re, z.im / 2⟩, half_pos z.im_pos⟩
  left_inv z := UpperHalfPlane.ext_re_im rfl (mul_div_cancel_left₀ z.im two_ne_zero)
  right_inv z := UpperHalfPlane.ext_re_im rfl (mul_div_cancel₀ z.im two_ne_zero)
  continuous_toFun := by
    refine isEmbedding_coe.continuous_iff.2 ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (UpperHalfPlane.continuous_re.prodMk (continuous_const.mul UpperHalfPlane.continuous_im))
  continuous_invFun := by
    refine isEmbedding_coe.continuous_iff.2 ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (UpperHalfPlane.continuous_re.prodMk (UpperHalfPlane.continuous_im.div_const 2))

/-- Stretching halves the area. -/
theorem two_mul_volume_image_stretch {D : Set ℍ} (hD : MeasurableSet D) :
    2 * volume (stretch '' D) = volume D := by
  let L : ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    (Matrix.toLin Complex.basisOneI Complex.basisOneI !![1, 0; 0, 2])
  have hL : ∀ z : ℂ, L z = ⟨z.re, 2 * z.im⟩ := fun z => by
    simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.toLin_apply,
      Complex.coe_basisOneI_repr, Complex.coe_basisOneI, Fin.sum_univ_two]
    apply Complex.ext <;> simp [mul_comm]
  have hdet : L.det = 2 := by
    change LinearMap.det _ = _
    rw [LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin]
    simp [det_fin_two_of]
  have himg : (↑) '' (stretch '' D) = L '' ((↑) '' D : Set ℂ) := by
    simp only [Set.image_image, hL]
    rfl
  have hinj : Function.Injective L := fun z w h => by
    rw [hL, hL, Complex.mk.injEq] at h
    exact Complex.ext h.1 (by linarith [h.2])
  rw [volume_eq_lintegral, volume_eq_lintegral, himg,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (measurableEmbedding_coe.measurableSet_image.2 hD)
      (fun z _ => L.hasFDerivAt.hasFDerivWithinAt) hinj.injOn, hdet,
    ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_congr_fun (measurableEmbedding_coe.measurableSet_image.2 hD) ?_
  rintro _ ⟨z, -, rfl⟩
  have h2 : ENNReal.ofReal |2| = ((2 : NNReal) : ENNReal) := by simp
  have h2' : (2 : ENNReal) = ((2 : NNReal) : ENNReal) := rfl
  simp only [hL, h2, nnnorm_mul, Real.nnnorm_two]
  rw [h2', ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_inj]
  have := (nnnorm_ne_zero_iff.2 z.im_ne_zero)
  field_simp

/-- A stretching commutes with the maps that fix the point at infinity. -/
theorem smul_stretch {g : SL(2, ℝ)} (hg : g 1 0 = 0) (z : ℍ) : g • stretch z = stretch (g • z) := by
  have h := sl2_det g
  rw [hg, mul_zero, sub_zero] at h
  have h11 : g 1 1 ≠ 0 := right_ne_zero_of_mul (h ▸ one_ne_zero)
  have key : ∀ w : ℍ, ((g • w : ℍ) : ℂ) =
      ⟨g 0 0 / g 1 1 * w.re + g 0 1 / g 1 1, g 0 0 / g 1 1 * w.im⟩ := fun w => by
    rw [sl2_smul_coe, hg, Complex.ofReal_zero, zero_mul, zero_add, add_div, mul_div_right_comm,
      ← Complex.ofReal_div, ← Complex.ofReal_div]
    apply Complex.ext <;> simp
  apply UpperHalfPlane.ext
  rw [key]
  have h1 : (g • z).re = g 0 0 / g 1 1 * z.re + g 0 1 / g 1 1 := congrArg Complex.re (key z)
  have h2 : (g • z).im = g 0 0 / g 1 1 * z.im := congrArg Complex.im (key z)
  apply Complex.ext
  · exact h1.symm
  · change g 0 0 / g 1 1 * (2 * z.im) = 2 * (g • z).im
    rw [h2]
    ring

/-- The half-plane has positive area. -/
theorem volume_ne_zero : (volume : Measure ℍ) ≠ 0 := by
  refine fun h => absurd (volume_eq_lintegral Set.univ) (ne_of_lt ?_)
  rw [h, Measure.coe_zero, Pi.zero_apply, setLIntegral_pos_iff (by fun_prop)]
  have hopen : IsOpen (Set.range UpperHalfPlane.coe) := isOpenEmbedding_coe.isOpen_range
  refine (hopen.measure_pos volume ⟨_, I, rfl⟩).trans_le (measure_mono ?_)
  rintro _ ⟨z, rfl⟩
  refine ⟨?_, z, trivial, rfl⟩
  simpa using z.im_ne_zero

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S}

/-- **The deck transformations have no common fixed point at infinity.** -/
theorem exists_det_mulVec_ne_zero (hp : IsFiniteAreaUniformization p) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    ∃ γ ∈ deckGroup p, det (of ![v, (γ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v]) ≠ 0 := by
  by_contra! h
  obtain ⟨Δ, hΔ⟩ := id hp.1
  have hu := isUniformization_deckGroup hΔ
  have := hu.countable
  have : Countable (moebiusGroup (deckGroup p)) := (Set.countable_range _).to_subtype
  -- a coordinate in which the common fixed point is at infinity
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    by_contra h0
    refine hv (funext fun i => ?_)
    fin_cases i
    · change v 0 = 0
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    · change v 1 = 0
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  let m : SL(2, ℝ) := ⟨!![v 0, -v 1 / (v 0 ^ 2 + v 1 ^ 2); v 1, v 0 / (v 0 ^ 2 + v 1 ^ 2)], by
    rw [det_fin_two_of]
    field_simp
    ring⟩
  have hm : ∀ γ ∈ deckGroup p,
      ((m⁻¹ * γ * m : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := fun γ hγ => by
    have h0 := h γ hγ
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv]
    simp only [adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, m, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, det_fin_two, mulVec, dotProduct] at h0 ⊢
    linear_combination h0
  let τ : ℍ → ℍ := fun z => m • stretch (m⁻¹ • z)
  have hτ : ∀ γ ∈ deckGroup p, ∀ z, γ • τ z = τ (γ • z) := fun γ hγ z => by
    have h0 := smul_stretch (hm γ hγ) (m⁻¹ • z)
    simp only [mul_smul, smul_inv_smul] at h0
    rw [inv_smul_eq_iff] at h0
    exact h0
  obtain ⟨hD, hb⟩ := sheet_spec hΔ
  have himg : τ '' sheet p = m • (stretch '' (m⁻¹ • sheet p)) := by
    simp only [← Set.image_smul, Set.image_image, τ]
  have hmeas : MeasurableSet (m⁻¹ • sheet p) := hD.const_smul m⁻¹
  have hD' : MeasurableSet (τ '' sheet p) := by
    rw [himg]
    exact (stretch.measurableEmbedding.measurableSet_image.2 hmeas).const_smul m
  have hb' : Set.BijOn p (τ '' sheet p) Set.univ := by
    refine ⟨fun _ _ => Set.mem_univ _, ?_, fun s _ => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
      obtain ⟨γ, hγ, hγz⟩ := (hu.2.2.2 _ _).1 he
      rw [hτ γ hγ] at hγz
      have e : γ • z = w := by
        have := stretch.injective (MulAction.injective m hγz)
        exact MulAction.injective m⁻¹ this
      rw [hb.injOn hz hw (by rw [← e, hγ])]
    · obtain ⟨w, rfl⟩ := hu.2.1.surjective s
      obtain ⟨w', hw'⟩ := stretch.surjective (m⁻¹ • w)
      have hw : τ (m • w') = w := by simp only [τ, inv_smul_smul, hw', smul_inv_smul]
      obtain ⟨d, hd, hdw⟩ := hb.surjOn (Set.mem_univ (p (m • w')))
      obtain ⟨γ, hγ, hγd⟩ := (hu.2.2.2 _ _).1 hdw
      refine ⟨τ d, ⟨d, hd, rfl⟩, ?_⟩
      rw [← hw, ← hγd, ← hτ γ hγ, hγ]
  have heq := (isFundamentalDomain hu hD hb).measure_eq (isFundamentalDomain hu hD' hb')
  have h2 := two_mul_volume_image_stretch hmeas
  rw [himg, measure_smul] at heq
  rw [← heq, measure_smul] at h2
  have hfin := (volume_sheet_lt_top hp).ne
  have hne := (isFundamentalDomain hu hD hb).measure_ne_zero volume_ne_zero
  rw [two_mul] at h2
  exact hne ((ENNReal.add_right_inj hfin).1 (h2.trans (add_zero _).symm))

/-- No deck transformation has a small trace. -/
theorem four_le_sq_trace (hp : IsLocalHomeomorph p) {γ : SL(2, ℝ)} (hγ : γ ∈ deckGroup p) :
    4 ≤ (γ 0 0 + γ 1 1) ^ 2 := by
  by_contra! h
  obtain ⟨z, hz⟩ := exists_fix_of_trace_sq_lt γ h
  rcases sl2_eq_one_or_neg_one_of_isLocalHomeomorph p hp γ hγ z hz with rfl | rfl <;>
    norm_num at h

/-- The commutator with a parabolic matrix `a` that is not upper triangular. -/
theorem trace_commutator (a g : SL(2, ℝ)) {s : ℝ} (hs : s * s = 1) (ha : a 0 0 + a 1 1 = 2 * s)
    (hc : a 1 0 ≠ 0) : Matrix.trace ((a * g * a⁻¹ * g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      2 + (det (of ![![a 0 0 - s, a 1 0], (g : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ ![a 0 0 - s, a 1 0]]) /
        a 1 0) ^ 2 := by
  have hda := sl2_det a
  have hdg := sl2_det g
  have h11 : a 1 1 = 2 * s - a 0 0 := by linarith
  have h01 : a 0 1 = -(a 0 0 - s) ^ 2 / a 1 0 := by
    field_simp
    rw [h11] at hda
    linear_combination -hda + hs
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, det_fin_two, mulVec, dotProduct, Matrix.trace_fin_two]
  rw [h11, h01]
  generalize a 1 0 = c at *
  generalize a 0 0 = x at *
  generalize g 0 0 = g₁ at *
  generalize g 0 1 = g₂ at *
  generalize g 1 0 = g₃ at *
  generalize g 1 1 = g₄ at *
  field_simp
  linear_combination (2 * s ^ 2 * c ^ 2) * hdg + (2 * c ^ 2) * hs

/-- **Some deck transformation is hyperbolic.** -/
theorem exists_two_lt_abs_trace (hp : IsFiniteAreaUniformization p) :
    ∃ γ ∈ deckGroup p, 2 < |γ 0 0 + γ 1 1| := by
  obtain ⟨a, ha, hc⟩ := exists_det_mulVec_ne_zero hp (v := ![1, 0]) fun h => by
    simpa using congrFun h 0
  replace hc : a 1 0 ≠ 0 := by simpa [det_fin_two, mulVec, dotProduct] using hc
  by_cases h2 : 2 < |a 0 0 + a 1 1|
  · exact ⟨a, ha, h2⟩
  -- a parabolic element and one that moves its fixed point have a hyperbolic commutator
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp
  have h4 := four_le_sq_trace hΔ.2.2.1 ha
  obtain ⟨s, hs⟩ : ∃ s, a 0 0 + a 1 1 = 2 * s := ⟨(a 0 0 + a 1 1) / 2, by ring⟩
  have hss : s * s = 1 := by
    rw [hs] at h2 h4
    rw [abs_mul, abs_two] at h2
    nlinarith [sq_abs s, abs_nonneg s]
  obtain ⟨g, hg, hne⟩ := exists_det_mulVec_ne_zero hp (v := ![a 0 0 - s, a 1 0]) fun h => by
    exact hc (by simpa using congrFun h 1)
  refine ⟨a * g * a⁻¹ * g⁻¹, (deckGroup p).mul_mem ((deckGroup p).mul_mem
    ((deckGroup p).mul_mem ha hg) ((deckGroup p).inv_mem ha)) ((deckGroup p).inv_mem hg), ?_⟩
  have h := trace_commutator a g hss hs hc
  rw [Matrix.trace_fin_two] at h
  have hpos := sq_pos_of_ne_zero (div_ne_zero hne hc)
  exact (h ▸ lt_add_of_pos_right 2 hpos).trans_le (le_abs_self _)

/-- A matrix that is orthogonal to the products of the deck transformations with a matrix of
determinant zero is annihilated by the latter. -/
theorem mul_eq_zero_of_forall_trace (hp : IsFiniteAreaUniformization p)
    {N w : Matrix (Fin 2) (Fin 2) ℝ} (hN : N.det = 0)
    (hw : ∀ δ ∈ deckGroup p, Matrix.trace (w * (δ : Matrix (Fin 2) (Fin 2) ℝ) * N) = 0) :
    N * w = 0 := by
  obtain ⟨x, hx, hNx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hN
  have hx2 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := fun h => hx (funext fun i => by
    have h0 : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    fin_cases i
    · exact pow_eq_zero_iff two_ne_zero |>.1 h0
    · exact pow_eq_zero_iff two_ne_zero |>.1 h1)
  -- the matrix is the product of a column and a row
  obtain ⟨v, φ, rfl⟩ : ∃ v φ : Fin 2 → ℝ, N = vecMulVec v φ := by
    have h0 := congrFun hNx 0
    have h1 := congrFun hNx 1
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h0 h1
    refine ⟨N *ᵥ ![-x 1, x 0], (x 0 ^ 2 + x 1 ^ 2)⁻¹ • ![-x 1, x 0], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply] <;> field_simp
    · linear_combination (x 0) * h0
    · linear_combination (x 1) * h0
    · linear_combination (x 0) * h1
    · linear_combination (x 1) * h1
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨δ, hδ, hne⟩ := exists_det_mulVec_ne_zero hp hv
  have h1 := hw 1 (deckGroup p).one_mem
  have h2 := hw δ hδ
  simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, det_fin_two, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_fin_one, mulVec, dotProduct] at h1 h2 hne
  have key : ∀ j, φ 0 * w 0 j + φ 1 * w 1 j = 0 := fun j => by
    refine (mul_eq_zero.1 ?_).resolve_left hne
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · linear_combination (δ 1 0 * v 0 + δ 1 1 * v 1) * h1 - v 1 * h2
    · linear_combination -(δ 0 0 * v 0 + δ 0 1 * v 1) * h1 + v 0 * h2
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, Matrix.zero_apply]
  linear_combination (v i) * key j

/-- **The deck transformations span the matrices.** -/
theorem span_deckGroup (hp : IsFiniteAreaUniformization p) :
    Submodule.span ℝ ((fun γ : SL(2, ℝ) => (γ : Matrix (Fin 2) (Fin 2) ℝ)) '' deckGroup p) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  -- the functional is the trace against a matrix
  let w : Matrix (Fin 2) (Fin 2) ℝ := of fun i j => f (single j i 1)
  have hfw : ∀ a, f a = Matrix.trace (w * a) := fun a => by
    conv_lhs => rw [Matrix.matrix_eq_sum_single a]
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, map_add, w, of_apply]
    have h : ∀ i j (t : ℝ), f (single i j t) = t * f (single i j 1) := fun i j t => by
      rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
    rw [h 0 0, h 0 1, h 1 0, h 1 1]
    ring
  have hw : ∀ δ ∈ deckGroup p, Matrix.trace (w * (δ : Matrix (Fin 2) (Fin 2) ℝ)) = 0 :=
    fun δ hδ => by
      rw [← hfw]
      exact hle (Submodule.subset_span ⟨δ, hδ, rfl⟩)
  obtain ⟨γ, hγ, h2⟩ := exists_two_lt_abs_trace hp
  -- the two eigenvalues of the hyperbolic element
  set t := γ 0 0 + γ 1 1
  have h4 : 0 < t ^ 2 - 4 := by nlinarith [sq_abs t]
  have hr := Real.sq_sqrt h4.le
  have key : ∀ r : ℝ, r ^ 2 = t ^ 2 - 4 →
      ((γ : Matrix (Fin 2) (Fin 2) ℝ) - ((t + r) / 2) • 1) * w = 0 := fun r hr => by
    refine mul_eq_zero_of_forall_trace hp ?_ fun δ hδ => ?_
    · have := sl2_det γ
      simp only [det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, mul_zero,
        sub_zero]
      simp only [t] at hr ⊢
      linear_combination this + (1 / 4) * hr
    · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
        hw δ hδ, smul_zero, sub_zero, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul]
      exact hw _ ((deckGroup p).mul_mem hδ hγ)
  have k1 := key _ hr
  have k2 := key (-√(t ^ 2 - 4)) (by rw [neg_sq, hr])
  have hw0 : w = 0 := by
    have h : √(t ^ 2 - 4) • w = 0 := by
      rw [← sub_eq_zero.2 (k2.trans k1.symm), ← Matrix.sub_mul, sub_sub_sub_cancel_left,
        ← sub_smul, Matrix.smul_mul, Matrix.one_mul]
      congr 1
      ring
    exact (smul_eq_zero.1 h).resolve_left (Real.sqrt_pos.2 h4).ne'
  exact hf (LinearMap.ext fun a => by rw [hfw, hw0, Matrix.zero_mul, Matrix.trace_zero]; rfl)

end FurtherNotions.WeilPetersson
