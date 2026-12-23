/-
The bound of the adjoint system from the density of the images.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Perturbation

/-!
# The bound of the adjoint system from the density of the images

If only zero is orthogonal to the weighted images of the test fields, the pairing of a weighted
test field with them determines its norm, and integration by parts bounds the pairing.

## Main results

* `KapustinWitten.KnotEstimate.System.HasBound.adjoint_of_dense`: the bound.
-/

open Set MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- Opposite weights cancel. -/
theorem axisWeight_mul_axisWeight {α β α' β' : ℝ} (hα : α + α' = 0) (hβ : β + β' = 0) {z : Coord}
    (hz : 0 < z 3) : axisWeight α β z * axisWeight α' β' z = 1 := by
  rw [axisWeight, axisWeight, mul_mul_mul_comm, ← Real.rpow_add (axisDist_pos hz).1,
    ← Real.rpow_add hz, hα, hβ, Real.rpow_zero, Real.rpow_zero, mul_one]

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : System F}

/-- A continuous field on the half space that vanishes off the support of a test field is square
integrable. -/
theorem memLp_of_isTestFour {u f : Coord → F} (hu : IsTestFour u) (hf : ContinuousOn f upperFour)
    (h0 : ∀ z ∉ tsupport u, f z = 0) : MemLp f 2 (volume.restrict upperFour) := by
  obtain ⟨h1, h2⟩ := continuous_of_zero_off hu.2.1 hu.2.2 hf h0
  exact (h1.memLp_of_hasCompactSupport h2).restrict _

variable (S) in
/-- The weighted images of the test fields. -/
def weightedImages (α β : ℝ) : Submodule ℝ (Lp F 2 (volume.restrict upperFour)) where
  carrier := {w | ∃ u : Coord → F, IsTestFour u ∧
    w =ᵐ[volume.restrict upperFour] fun z => axisWeight α β z • S.op u z}
  add_mem' := by
    rintro w w' ⟨u, hu, hw⟩ ⟨u', hu', hw'⟩
    refine ⟨u + u', ⟨hu.1.add hu'.1, hu.2.1.add hu'.2.1,
      (tsupport_add u u').trans (union_subset hu.2.2 hu'.2.2)⟩, ?_⟩
    filter_upwards [Lp.coeFn_add w w', hw, hw'] with z hz hz1 hz2
    simp only [hz, Pi.add_apply, hz1, hz2, op, fderiv_add (hu.1.differentiable (by simp) z)
      (hu'.1.differentiable (by simp) z), add_apply, map_add, Finset.sum_add_distrib, smul_add]
    abel
  zero_mem' := ⟨0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, by
    filter_upwards [Lp.coeFn_zero F 2 (volume.restrict upperFour)] with z hz
    simpa [op] using hz⟩
  smul_mem' := by
    rintro c w ⟨u, hu, hw⟩
    refine ⟨c • u, ⟨hu.1.const_smul c, hu.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ => c) u).trans hu.2.2⟩, ?_⟩
    filter_upwards [Lp.coeFn_smul c w, hw] with z hz hz1
    simp only [hz, Pi.smul_apply, hz1, op, fderiv_const_smul (hu.1.differentiable (by simp) z),
      smul_apply, map_smul, smul_add, Finset.smul_sum, smul_comm c (axisWeight α β z)]

/-- **The bound of the adjoint system from the density of the images.** -/
theorem HasBound.adjoint_of_dense [FiniteDimensional ℝ F] {μ ν : ℝ} (h : S.HasBound μ ν)
    (hd : ∀ k : Lp F 2 (volume.restrict upperFour),
      (∀ u : Coord → F, IsTestFour u →
        ∫ z in upperFour, ⟪axisWeight (ν - μ) (1 - ν) z • S.op u z, k z⟫ = 0) → k = 0) :
    S.adjointSystem.HasBound (1 - μ) (1 - ν) := by
  obtain ⟨C, hC⟩ := h
  set M := S.weightedImages (ν - μ) (1 - ν)
  have hM : M.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    refine fun k hk => hd k fun u hu => ?_
    have hm := memLp_of_isTestFour hu (f := fun z => axisWeight (ν - μ) (1 - ν) z • S.op u z)
      ((contDiffOn_axisWeight _ _).continuousOn.smul (S.continuousOn_op hu.1.contDiffOn))
      fun z hz => by simp [S.op_eq_zero hz]
    rw [← Submodule.inner_right_of_mem_orthogonal (K := M) (u := hm.toLp _)
      ⟨u, hu, hm.coeFn_toLp⟩ hk, L2.inner_def]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun z hz => by simp only [hz])
  refine ⟨C + 1, fun v hv => ?_⟩
  have hoff : ∀ {u : Coord → F}, ∀ z ∉ tsupport u, u z = 0 :=
    fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hint : ∀ {u : Coord → F} {f : Coord → ℝ}, IsTestFour u → ContinuousOn f upperFour →
      (∀ z ∉ tsupport u, f z = 0) → Integrable f := fun hu hf h0 => by
    obtain ⟨h1, h2⟩ := continuous_of_zero_off hu.2.1 hu.2.2 hf h0
    exact h1.integrable_of_hasCompactSupport h2
  have hA := S.adjointSystem.continuousOn_op hv.1.contDiffOn
  have hA0 : ∀ z ∉ tsupport v, S.adjointSystem.op v z = 0 := fun z hz =>
    S.adjointSystem.op_eq_zero hz
  rw [weightMass_eq_ofReal _ _ hv.2.1 hv.2.2 hv.1.continuous.continuousOn hoff,
    weightMass_eq_ofReal _ _ hv.2.1 hv.2.2 hA hA0, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  set C₁ : ℝ := ((C + 1 : ℝ≥0) : ℝ)
  have hC₁ : 0 < C₁ := by positivity
  set b := axisWeight (1 - ν - 1 - (1 - μ - 1)) (-(1 - ν - 1))
  set G := ∫ z, (b z * ‖S.adjointSystem.op v z‖) ^ 2
  set w := axisWeight (1 - ν - (1 - μ)) (-(1 - ν))
  have hwc : ContinuousOn w upperFour := (contDiffOn_axisWeight _ _).continuousOn
  have hk := memLp_of_isTestFour hv (f := fun z => w z • v z)
    (hwc.smul hv.1.continuous.continuousOn) fun z hz => by simp [hoff z hz]
  set k := hk.toLp _ with hkdef
  have hI : ‖k‖ ^ 2 = ∫ z, (w z * ‖v z‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def,
      ← setIntegral_upperFour (f := fun z => (w z * ‖v z‖) ^ 2)
        fun z hz => by simp [hoff z fun h => hz (hv.2.2 h)]]
    refine integral_congr_ae (((ae_restrict_mem isOpen_upperFour.measurableSet).and
      hk.coeFn_toLp).mono fun z ⟨hz, hz1⟩ => ?_)
    beta_reduce
    rw [hkdef, hz1, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (axisWeight_pos _ _ hz).le]
  have hle : ∀ x ∈ M, ⟪k, x⟫ ≤ ‖x‖ ^ 2 / 2 + C₁ * G / 2 := by
    rintro x ⟨u, hu, hx⟩
    set a := axisWeight (ν - μ) (-ν)
    have hkx : ⟪k, x⟫ = ∫ z, ⟪u z, S.opAdj v z⟫ := by
      rw [← S.integral_inner_op hu.1 hu.2.1 hu.2.2 hv.1, L2.inner_def,
        ← setIntegral_upperFour (f := fun z => ⟪S.op u z, v z⟫)
          fun z hz => by simp [hoff z fun h => hz (hv.2.2 h)]]
      refine integral_congr_ae (((ae_restrict_mem isOpen_upperFour.measurableSet).and
        (hk.coeFn_toLp.and hx)).mono fun z ⟨hz, hz1, hz2⟩ => ?_)
      beta_reduce
      rw [hkdef, hz1, hz2, real_inner_smul_left, real_inner_smul_right, real_inner_comm,
        ← mul_assoc, axisWeight_mul_axisWeight (by ring) (by ring) hz, one_mul]
    have hx2 : ‖x‖ ^ 2 = ∫ z, (axisWeight (ν - 1 - (μ - 1)) (-(ν - 1)) z * ‖S.op u z‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← setIntegral_upperFour
          (f := fun z => (axisWeight (ν - 1 - (μ - 1)) (-(ν - 1)) z * ‖S.op u z‖) ^ 2)
          fun z hz => by simp [S.op_eq_zero fun h => hz (hu.2.2 h)]]
      refine integral_congr_ae (((ae_restrict_mem isOpen_upperFour.measurableSet).and
        hx).mono fun z ⟨hz, hz1⟩ => ?_)
      beta_reduce
      rw [hz1, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (axisWeight_pos _ _ hz).le, sub_sub_sub_cancel_right, neg_sub]
    have hF : ∫ z, (a z * ‖u z‖) ^ 2 ≤ C₁ * ‖x‖ ^ 2 := by
      have h1 := hC u hu
      rw [weightMass_eq_ofReal _ _ hu.2.1 hu.2.2 hu.1.continuous.continuousOn hoff,
        weightMass_eq_ofReal _ _ hu.2.1 hu.2.2 (S.continuousOn_op hu.1.contDiffOn)
          fun z hz => S.op_eq_zero hz, ← hx2, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff
          (mul_nonneg C.coe_nonneg (sq_nonneg _))] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      simp [C₁]
    have i1 : Integrable fun z => (a z * ‖u z‖) ^ 2 :=
      hint hu (((contDiffOn_axisWeight _ _).continuousOn.mul
        hu.1.continuous.norm.continuousOn).pow 2) fun z hz => by simp [hoff z hz]
    have i2 : Integrable fun z => (b z * ‖S.adjointSystem.op v z‖) ^ 2 :=
      hint hv (((contDiffOn_axisWeight _ _).continuousOn.mul hA.norm).pow 2)
        fun z hz => by simp [hA0 z hz]
    calc ⟪k, x⟫ = ∫ z, ⟪u z, S.opAdj v z⟫ := hkx
      _ ≤ ∫ z, ((2 * C₁)⁻¹ * (a z * ‖u z‖) ^ 2 +
            C₁ / 2 * (b z * ‖S.adjointSystem.op v z‖) ^ 2) := by
          refine integral_mono (hint hu (hu.1.continuous.continuousOn.inner (hA.neg.congr
            fun z _ => S.opAdj_eq_neg v z)) fun z hz => by simp [hoff z hz])
            ((i1.const_mul _).add (i2.const_mul _)) fun z => ?_
          dsimp only
          by_cases hz : z ∈ upperFour
          · have hab : a z * b z = 1 := axisWeight_mul_axisWeight (by ring) (by ring) hz
            have hm : ‖u z‖ * ‖S.adjointSystem.op v z‖ =
                a z * ‖u z‖ * (b z * ‖S.adjointSystem.op v z‖) := by
              linear_combination (-(‖u z‖ * ‖S.adjointSystem.op v z‖)) * hab
            rw [S.opAdj_eq_neg]
            refine (real_inner_le_norm _ _).trans ?_
            rw [norm_neg, hm]
            field_simp
            nlinarith [sq_nonneg (a z * ‖u z‖ - C₁ * (b z * ‖S.adjointSystem.op v z‖))]
          · rw [hoff z fun h => hz (hu.2.2 h), inner_zero_left]
            positivity
      _ = (2 * C₁)⁻¹ * (∫ z, (a z * ‖u z‖) ^ 2) + C₁ / 2 * G := by
          rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ (2 * C₁)⁻¹ * (C₁ * ‖x‖ ^ 2) + C₁ / 2 * G := by gcongr
      _ = _ := by field_simp
  have hkM : k ∈ closure (M : Set (Lp F 2 (volume.restrict upperFour))) := by
    rw [← M.topologicalClosure_coe, hM]
    trivial
  have hkk := closure_minimal (t := {x | ⟪k, x⟫ ≤ ‖x‖ ^ 2 / 2 + C₁ * G / 2}) hle
    (isClosed_le (by fun_prop) (by fun_prop)) hkM
  simp only [mem_ofPred_eq, real_inner_self_eq_norm_sq] at hkk
  rw [← hI]
  linarith

end KapustinWitten.KnotEstimate.System

end
