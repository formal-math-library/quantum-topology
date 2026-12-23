/-
Fredholm operators on half planes with marked points and weights.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Excision

/-!
# Fredholm operators with weights

Multiplication by a weight carries the sections for it to those for the weight `1`, and it changes
the term of order zero by `weightTerm`.  So operators on sections with weights are Fredholm if, the
weight taken off, their terms tend to invertible ones at all ends.

## Main results

* `ScaledHalfPlane.exists_weightEquiv`: the weight goes off.
* `ScaledHalfPlane.isFredholm_operator`: operators with invertible ends are Fredholm.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)
open FloerAnalysis

noncomputable section

namespace ScaledHalfPlane

variable {d : ℕ} {X : Finset ℂ} {C C' : ℝ} {v v' w q : ℂ → ℝ}
  {B : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- The derivative of the multiplication by a weight. -/
theorem IsWeight.fderivWithin_scalarField (hq : IsWeight X C q) {z : ℂ} (hz : z ∈ upperHalf \ X) :
    fderivWithin ℝ (scalarField q : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) upperHalf z =
      (fderivWithin ℝ q upperHalf z).smulRight (ContinuousLinearMap.id ℝ (Fin d → ℂ)) :=
  ((hq.hasFDerivWithinAt hz).smul_const (ContinuousLinearMap.id ℝ (Fin d → ℂ))).fderivWithin
    (uniqueDiffOn_upperHalf z hz.1)

/-- A quotient of weights multiplies sections. -/
theorem IsWeight.isMultiplier (hX : IsMarking X) (hq : IsWeight X C q)
    (hv : ∀ z ∈ upperHalf \ X, 0 < v' z) (h : ∀ z ∈ upperHalf \ X, v' z * q z = v z)
    (F : ℝ → Submodule ℝ (Fin d → ℂ)) :
    IsMultiplier X v F X v' F (1 + |C|) (scalarField q) := by
  have h1 := abs_nonneg C
  have h0 {z : ℂ} (hz : z ∈ upperHalf \ X) : 0 < v z := h z hz ▸ mul_pos (hv z hz) (hq.pos z hz)
  refine ⟨by linarith, hq.contDiffOn.smul contDiffOn_const, fun s _ x hx => (F s).smul_mem _ hx,
    fun z hz => ?_, fun z hz => ?_, fun z hz => .inr ?_⟩ <;> rw [Finset.union_self] at hz
  · have h2 := mul_le_mul_of_nonneg_left (norm_scalarField_le (d := d) q z) (hv z hz).le
    rw [abs_of_pos (hq.pos z hz), h z hz] at h2
    nlinarith [h0 hz]
  · rw [hq.fderivWithin_scalarField hz, ContinuousLinearMap.norm_smulRight_apply, ← mul_assoc]
    have h2 := mul_le_of_le_one_right (mul_nonneg (scale_pos hX.1 hz.2).le
      (norm_nonneg (fderivWithin ℝ q upperHalf z)))
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Fin d → ℂ))
    have h3 := mul_le_mul_of_nonneg_left (h2.trans ((hq.slope z hz).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (hq.pos z hz).le))) (hv z hz).le
    rw [mul_left_comm _ |C|, h z hz] at h3
    linarith [h0 hz]
  · have := scale_pos hX.1 hz.2
    constructor <;> nlinarith

/-- The composite of the multiplications by a weight and by its inverse. -/
theorem productRule_inverse (hX : IsMarking X) (hv : IsWeight X C v) (hq : IsWeight X C' q)
    (h : ∀ z ∈ upperHalf \ X, q z * v z = 1) {z : ℂ} (hz : z ∈ upperHalf \ X)
    (j : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) :
    productRule X X (scalarField q) z (productRule X X (scalarField v) z j) = j := by
  have hd {C : ℝ} {u : ℂ → ℝ} (hu : IsWeight X C u) : DifferentiableWithinAt ℝ
      (scalarField u : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) upperHalf z :=
    ((hu.hasFDerivWithinAt hz).smul_const
      (ContinuousLinearMap.id ℝ (Fin d → ℂ))).differentiableWithinAt
  rw [productRule_productRule hX.1 hz (hd hv) (hd hq)]
  have h1 : (fun y => (scalarField q y).comp (scalarField v y)) =ᶠ[𝓝[upperHalf] z]
      (scalarField (fun _ => 1) : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) := by
    filter_upwards [nhdsWithin_sdiff hz.2 ▸ self_mem_nhdsWithin] with y hy
    ext x : 1
    rw [ContinuousLinearMap.comp_apply, scalarField_apply, scalarField_apply, smul_smul, h y hy,
      scalarField_apply]
  have h2 : productRule X X (fun y => (scalarField q y).comp (scalarField v y)) z =
      productRule X X (scalarField fun _ => 1 : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) z := by
    have h3 : (scalarField q z).comp (scalarField v z) =
        (scalarField (fun _ => 1) z : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) := h1.self_of_nhdsWithin hz.1
    rw [productRule, productRule, h1.fderivWithin_eq h3, h3]
  rw [h2, productRule_one hX.1 hz]

theorem continuousOn_weightTerm (hw : IsWeight X C w) :
    ContinuousOn (weightTerm w : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (upperHalf \ X) := by
  have h1 := continuousOn_fderivWithin hw.contDiffOn
  have h2 (u : ℂ) : ContinuousOn (fun z => (fderivWithin ℝ w upperHalf z u : ℂ)) (upperHalf \ X) :=
    Complex.continuous_ofReal.comp_continuousOn (h1.clm_apply continuousOn_const)
  exact (((Complex.continuous_ofReal.comp_continuousOn hw.contDiffOn.continuousOn).inv₀
    fun z hz => Complex.ofReal_ne_zero.2 (hw.pos z hz).ne').mul
      ((h2 1).add (continuousOn_const.mul (h2 Complex.I)))).smul continuousOn_const

/-- The term that a weight takes off is bounded at the scale. -/
theorem isTerm_weightTerm (hw : IsWeight X C w) (hX : IsMarking X) :
    IsTerm X (weightTerm w : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) := by
  refine ⟨aestronglyMeasurable_of_continuousOn (continuousOn_weightTerm hw), 2 * C, fun z hz => ?_⟩
  · have h0 := hw.pos z hz
    have h1 := (scale_pos hX.1 hz.2).le
    have h2 (u : ℂ) (hu : ‖u‖ = 1) : ‖(fderivWithin ℝ w upperHalf z u : ℂ)‖ ≤
        ‖fderivWithin ℝ w upperHalf z‖ := by
      rw [Complex.norm_real]
      simpa [hu] using (fderivWithin ℝ w upperHalf z).le_opNorm u
    have h3 : ‖(fderivWithin ℝ w upperHalf z 1 : ℂ) +
        Complex.I * fderivWithin ℝ w upperHalf z Complex.I‖ ≤
          2 * ‖fderivWithin ℝ w upperHalf z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      linarith [h2 1 norm_one, h2 Complex.I Complex.norm_I]
    have h4 : ‖(weightTerm w z : (Fin d → ℂ) →L[ℝ] Fin d → ℂ)‖ ≤
        (w z)⁻¹ * (2 * ‖fderivWithin ℝ w upperHalf z‖) := by
      rw [weightTerm, norm_smul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h0.le]
      exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans
        (mul_le_mul_of_nonneg_left h3 (by positivity))
    calc scale X z * ‖(weightTerm w z : (Fin d → ℂ) →L[ℝ] Fin d → ℂ)‖
        ≤ scale X z * ((w z)⁻¹ * (2 * ‖fderivWithin ℝ w upperHalf z‖)) :=
          mul_le_mul_of_nonneg_left h4 h1
      _ = 2 * ((w z)⁻¹ * (scale X z * ‖fderivWithin ℝ w upperHalf z‖)) := by ring
      _ ≤ 2 * ((w z)⁻¹ * (C * w z)) := by
          have := hw.slope z hz
          gcongr
      _ = 2 * C := by field_simp

theorem IsTerm.sub {B' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hB : IsTerm X B) (hB' : IsTerm X B') :
    IsTerm X fun z => B z - B' z := by
  obtain ⟨M, hM⟩ := hB.exists_bound
  obtain ⟨M', hM'⟩ := hB'.exists_bound
  refine ⟨hB.aestronglyMeasurable.sub hB'.aestronglyMeasurable, M + M', fun z hz => ?_⟩
  have := mul_le_mul_of_nonneg_left (norm_sub_le (B z) (B' z)) (scale_nonneg X z)
  linarith [hM z hz, hM' z hz]

/-- **The weight goes off.**  Multiplication by the weight carries sections to those for the weight
`1`, and it adds a term to the operators. -/
theorem exists_weightEquiv (hX : IsMarking X) (hw : IsWeight X C w)
    (F : ℝ → Submodule ℝ (Fin d → ℂ)) :
    ∃ (M : sections X w F ≃L[ℝ] sections X (fun _ => 1) F)
      (N : Lp (Fin d → ℂ) 4 (area X w) ≃L[ℝ] Lp (Fin d → ℂ) 4 (area X fun _ => 1)),
      (∀ ξ, ((M ξ).1 : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z =>
        productRule X X (scalarField w) z (ξ.1 z)) ∧
      (∀ f, (N f : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z => w z • f z) ∧
      ∀ B, IsTerm X B → ∀ ξ, N (operator X w F B ξ) =
        operator X (fun _ => 1) F (fun z => B z - weightTerm w z) (M ξ) := by
  have hq := hw.rpow (-1)
  have hqw : ∀ z ∈ upperHalf \ X, w z ^ (-1 : ℝ) * w z = 1 := fun z hz => by
    rw [Real.rpow_neg_one, inv_mul_cancel₀ (hw.pos z hz).ne']
  have hwq : ∀ z ∈ upperHalf \ X, w z * w z ^ (-1 : ℝ) = 1 := fun z hz =>
    (mul_comm _ _).trans (hqw z hz)
  obtain ⟨M, -, hM⟩ := (hw.isMultiplier (v' := fun _ => 1) (v := w) hX (fun _ _ => one_pos)
    (fun z _ => one_mul _) F).exists_map hX hX hw isWeight_one
  obtain ⟨M', -, hM'⟩ := (hq.isMultiplier (v := fun _ => 1) (v' := w) hX hw.pos hwq F).exists_map
    hX hX isWeight_one hw
  have hN {C C' : ℝ} {v v' q : ℂ → ℝ} (hv : IsWeight X C v) (hv' : IsWeight X C' v')
      (hq : ContDiffOn ℝ ∞ q (upperHalf \ X)) (hq0 : ∀ z ∈ upperHalf \ X, 0 < q z)
      (h : ∀ z ∈ upperHalf \ X, v' z * q z = v z) :
      ∃ N : Lp (Fin d → ℂ) 4 (area X v) →L[ℝ] Lp (Fin d → ℂ) 4 (area X v'),
        ∀ f, (N f : ℂ → _) =ᵐ[volume.restrict upperHalf] fun z => q z • f z := by
    have hm : ContDiffOn ℝ ∞ (scalarField q : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (upperHalf \ X) :=
      hq.smul contDiffOn_const
    obtain ⟨N, -, hN⟩ := exists_targetMap hX hX hv hv' le_rfl
      (aestronglyMeasurable_of_continuousOn hm.continuousOn) (by
        filter_upwards [ae_restrict_mem isClosed_upperHalf.measurableSet, ae_notMem X] with z hz hzX
        refine .inr ⟨?_, (one_mul _).ge⟩
        have h1 := mul_le_mul_of_nonneg_left (norm_scalarField_le (d := d) q z)
          (hv'.pos z ⟨hz, hzX⟩).le
        rwa [abs_of_pos (hq0 z ⟨hz, hzX⟩), h z ⟨hz, hzX⟩, ← one_mul (v z)] at h1)
    exact ⟨N, hN⟩
  obtain ⟨N, hN₁⟩ := hN hw isWeight_one hw.contDiffOn hw.pos fun z _ => one_mul _
  obtain ⟨N', hN₂⟩ := hN isWeight_one hw hq.contDiffOn hq.pos hwq
  have e₁ : ∀ ξ, M' (M ξ) = ξ := fun ξ => by
    refine Subtype.ext (Lp.ext ((ae_area_iff hX hw).2 ?_))
    filter_upwards [hM' (M ξ), hM ξ, ae_restrict_mem isClosed_upperHalf.measurableSet,
      ae_notMem X] with z h1 h2 h3 h4
    rw [h1, h2, productRule_inverse hX hw hq hqw ⟨h3, h4⟩]
  have e₂ : ∀ ξ, M (M' ξ) = ξ := fun ξ => by
    refine Subtype.ext (Lp.ext ((ae_area_iff hX isWeight_one).2 ?_))
    filter_upwards [hM (M' ξ), hM' ξ, ae_restrict_mem isClosed_upperHalf.measurableSet,
      ae_notMem X] with z h1 h2 h3 h4
    rw [h1, h2, productRule_inverse hX hq hw hwq ⟨h3, h4⟩]
  have f₁ : ∀ f, N' (N f) = f := fun f => by
    refine Lp.ext ((ae_area_iff hX hw).2 ?_)
    filter_upwards [hN₂ (N f), hN₁ f, ae_restrict_mem isClosed_upperHalf.measurableSet,
      ae_notMem X] with z h1 h2 h3 h4
    rw [h1, h2, smul_smul, hqw z ⟨h3, h4⟩, one_smul]
  have f₂ : ∀ f, N (N' f) = f := fun f => by
    refine Lp.ext ((ae_area_iff hX isWeight_one).2 ?_)
    filter_upwards [hN₁ (N' f), hN₂ f, ae_restrict_mem isClosed_upperHalf.measurableSet,
      ae_notMem X] with z h1 h2 h3 h4
    rw [h1, h2, smul_smul, hwq z ⟨h3, h4⟩, one_smul]
  refine ⟨.equivOfInverse M M' e₁ e₂, .equivOfInverse N N' f₁ f₂, hM, hN₁, fun B hB ξ =>
    Lp.ext ((ae_area_iff hX isWeight_one).2 ?_)⟩
  have hB' := hB.sub (isTerm_weightTerm hw hX)
  filter_upwards [hN₁ (operator X w F B ξ), hB.operator_ae_eq hX hw ξ,
    hB'.operator_ae_eq hX isWeight_one (M ξ), hM ξ,
    ae_restrict_mem isClosed_upperHalf.measurableSet, ae_notMem X] with z h1 h2 h3 h4 h5 h6
  refine h1.trans (Eq.trans ?_ h3.symm)
  rw [h2, h4, symbol_productRule (fun v => smul_comm (w z) Complex.I v) h6 hX.1 B,
    hw.fderivWithin_scalarField ⟨h5, h6⟩, div_self (scale_pos hX.1 h6).ne', one_smul]
  refine (add_eq_left.2 ?_).symm
  refine smul_eq_zero_of_right _ ?_
  have h7 : (w z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hw.pos z ⟨h5, h6⟩).ne'
  change fderivWithin ℝ w upperHalf z 1 • (ξ.1 z).1 +
    Complex.I • fderivWithin ℝ w upperHalf z Complex.I • (ξ.1 z).1 +
      (B z (w z • (ξ.1 z).1) - ((w z : ℂ)⁻¹ * (fderivWithin ℝ w upperHalf z 1 +
        Complex.I * fderivWithin ℝ w upperHalf z Complex.I)) • w z • (ξ.1 z).1) -
          w z • B z (ξ.1 z).1 = 0
  rw [map_smul]
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
    Pi.zero_apply]
  field_simp
  ring

/-- An operator is Fredholm if it is so with the weight taken off, and has the same index. -/
theorem isFredholm_index_of_weight (hX : IsMarking X) (hw : IsWeight X C w)
    {F : ℝ → Submodule ℝ (Fin d → ℂ)} (hB : IsTerm X B)
    (h : (operator X (fun _ => 1) F fun z => B z - weightTerm w z).IsFredholm) :
    (operator X w F B).IsFredholm ∧ (operator X w F B).toLinearMap.index =
      (operator X (fun _ => 1) F fun z => B z - weightTerm w z).toLinearMap.index := by
  obtain ⟨M, N, -, -, hMN⟩ := exists_weightEquiv hX hw F
  have h1 : operator X w F B = (N.symm : _ →L[ℝ] _) ∘L
      (operator X (fun _ => 1) F fun z => B z - weightTerm w z) ∘L (M : _ →L[ℝ] _) := by
    ext1 ξ
    exact (N.symm_apply_eq.2 (hMN B hB ξ).symm).symm
  rw [h1]
  exact isFredholm_equiv_comp h M N.symm

/-- **Fredholm operators.**  If, the weight taken off, the term of order zero tends to invertible
ones at the real marked points and at infinity, the operator is Fredholm. -/
theorem isFredholm_operator (hX : IsMarking X) (hw : IsWeight X C w)
    (hB : ContinuousOn B (upperHalf \ X))
    (hend : ∀ a ∈ X, a.im = 0 → ∃ T, IsInvertibleEnd T ∧ HasEnd (fun z => B z - weightTerm w z) a T)
    (htop : ∃ T, IsInvertibleEnd T ∧ HasTop (fun z => B z - weightTerm w z) T) :
    (operator X w (realBoundary d) B).IsFredholm := by
  choose! T hT hBT using hend
  obtain ⟨T', hT', hBT'⟩ := htop
  have h : HasLimits X (fun z => B z - weightTerm w z) T T' :=
    ⟨hB.sub (continuousOn_weightTerm hw), fun a ha ha' => ⟨(hT a ha ha').1, hBT a ha ha'⟩,
      hT'.1, hBT'⟩
  have h1 : IsTerm X B := by
    obtain ⟨M, hM⟩ := (h.isTerm hX).exists_bound
    obtain ⟨M', hM'⟩ := (isTerm_weightTerm (d := d) hw hX).exists_bound
    refine ⟨aestronglyMeasurable_of_continuousOn hB, M + M', fun z hz => ?_⟩
    have := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (B z) (weightTerm w z))
      (scale_nonneg X z)
    linarith [hM z hz, hM' z hz]
  exact (isFredholm_index_of_weight hX hw h1 (isFredholm_index hX h hT hT').1).1

end ScaledHalfPlane

end
