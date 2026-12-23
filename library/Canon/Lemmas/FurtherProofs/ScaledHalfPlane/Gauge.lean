/-
Fields of linear maps that carry one operator on a part of the half plane nearly to another one.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Bordered
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Scale

/-!
# Gauges

Two operators that are near each other on a part of the half plane are compared by a field of linear
maps near the identity, a gauge.

## Main definitions

* `ScaledHalfPlane.smulField β m`: the product of a function and a field.
* `ScaledHalfPlane.BorderedOperator.IsComparable`, `ScaledHalfPlane.BorderedOperator.IsGauge`: the
  two parts of `ScaledHalfPlane.BorderedOperator.IsNear`.

## Main results

* `ScaledHalfPlane.BorderedOperator.IsGauge.inverse`: the inverse of a gauge is one.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

section Field

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {O T : Set ℂ} {β : ℂ → ℝ} {m : ℂ → V}
  {z : ℂ}

/-- The product of a function and a field. -/
def smulField (β : ℂ → ℝ) (m : ℂ → V) (z : ℂ) : V :=
  β z • m z

theorem smulField_eventuallyEq_zero (hβO : tsupport β ⊆ O) (hz : z ∉ O) :
    smulField β m =ᶠ[𝓝 z] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hβO h)] with y hy
  simp [smulField, hy]

theorem smulField_eq_zero (hβO : tsupport β ⊆ O) (hz : z ∉ O) : smulField β m z = 0 :=
  (smulField_eventuallyEq_zero hβO hz).self_of_nhds

theorem norm_fderivWithin_smulField_eq_zero (hβO : tsupport β ⊆ O) (hz : z ∉ O) :
    ‖fderivWithin ℝ (smulField β m) upperHalf z‖ = 0 := by
  rw [((smulField_eventuallyEq_zero hβO hz).filter_mono nhdsWithin_le_nhds).fderivWithin_eq
    (smulField_eq_zero hβO hz), norm_eq_zero]
  exact fderivWithin_const_apply _

theorem smulField_smulField_eq_zero (α : ℂ → ℝ) (hβO : tsupport β ⊆ O) (hz : z ∉ O) :
    smulField α (smulField β m) z = 0 := by
  rw [smulField, smulField_eq_zero hβO hz, smul_zero]

theorem norm_smulField (β : ℂ → ℝ) (m : ℂ → V) (z : ℂ) : ‖smulField β m z‖ = |β z| * ‖m z‖ := by
  rw [smulField, norm_smul, Real.norm_eq_abs]

theorem norm_smulField_le (hβ : β z ∈ Icc (0 : ℝ) 1) : ‖smulField β m z‖ ≤ ‖m z‖ := by
  rw [norm_smulField, abs_of_nonneg hβ.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hβ.2

theorem continuousOn_smulField (hβ : ContinuousOn β T) (hm : ContinuousOn m T) :
    ContinuousOn (smulField β m) T :=
  hβ.smul hm

theorem contDiffOn_smulField (hβ : ContDiff ℝ ∞ β) (hβO : tsupport β ⊆ O) (hT : T ⊆ upperHalf)
    (hm : ∀ z ∈ O ∩ T, ContDiffWithinAt ℝ ∞ m upperHalf z) : ContDiffOn ℝ ∞ (smulField β m) T :=
  fun z hz => by
    by_cases hzO : z ∈ O
    · exact hβ.contDiffAt.contDiffWithinAt.smul ((hm z ⟨hzO, hz⟩).mono hT)
    · exact (contDiffWithinAt_const (c := 0)).congr_of_eventuallyEq
        ((smulField_eventuallyEq_zero hβO hzO).filter_mono nhdsWithin_le_nhds)
        (smulField_eq_zero hβO hzO)

theorem norm_fderivWithin_smulField_le (hz : z ∈ upperHalf) (hβ : DifferentiableAt ℝ β z)
    (hm : DifferentiableWithinAt ℝ m upperHalf z) :
    ‖fderivWithin ℝ (smulField β m) upperHalf z‖ ≤
      |β z| * ‖fderivWithin ℝ m upperHalf z‖ + ‖fderiv ℝ β z‖ * ‖m z‖ := by
  have hu := uniqueDiffOn_upperHalf z hz
  change ‖fderivWithin ℝ (fun z => β z • m z) upperHalf z‖ ≤ _
  rw [fderivWithin_fun_smul hu hβ.differentiableWithinAt hm, hβ.fderivWithin hu]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]

end Field

namespace BorderedOperator

variable {d : ℕ} {U Q U' Q' : Type*} {P : BorderedOperator d U Q} {R : BorderedOperator d U' Q'}
  {O : Set ℂ} {κ η : ℝ} {G : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}

/-- The scales and weights of the two operators are comparable on `O`. -/
def IsComparable (P : BorderedOperator d U Q) (R : BorderedOperator d U' Q') (O : Set ℂ)
    (κ : ℝ) : Prop :=
  ∀ z ∈ (O ∩ upperHalf) \ (P.marks ∪ R.marks : Finset ℂ), scale P.marks z ≤ κ * scale R.marks z ∧
    scale R.marks z ≤ κ * scale P.marks z ∧ R.weight z ≤ κ * P.weight z ∧
    P.weight z ≤ κ * R.weight z

/-- The field `G` of linear maps near the identity carries the boundary condition of `P` on `O` to
that of `R`, and the terms of order zero are near each other. -/
structure IsGauge (P : BorderedOperator d U Q) (R : BorderedOperator d U' Q') (O : Set ℂ) (η : ℝ)
    (G : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G ((O ∩ upperHalf) \ P.marks)
  boundary : ∀ s : ℝ, (s : ℂ) ∈ O \ P.marks →
    (P.boundary s).map (G s).toLinearMap = R.boundary s
  norm_sub_le : ∀ z ∈ (O ∩ upperHalf) \ P.marks, ‖G z - .id ℝ _‖ ≤ η
  norm_fderiv_le : ∀ z ∈ (O ∩ upperHalf) \ P.marks,
    scale P.marks z * ‖fderivWithin ℝ G upperHalf z‖ ≤ η
  norm_term_le : ∀ z ∈ (O ∩ upperHalf) \ P.marks, scale P.marks z * ‖R.term z - P.term z‖ ≤ η

theorem isNear_iff : P.IsNear R O κ η ↔ P.IsComparable R O κ ∧ ∃ G, P.IsGauge R O η G :=
  and_congr .rfl (exists_congr fun _ =>
    ⟨fun h => ⟨h.1, h.2.1, fun z hz => (h.2.2 z hz).1, fun z hz => (h.2.2 z hz).2.1,
      fun z hz => (h.2.2 z hz).2.2⟩,
    fun h => ⟨h.1, h.2, fun z hz => ⟨h.3 z hz, h.4 z hz, h.5 z hz⟩⟩⟩)

theorem IsComparable.symm (h : P.IsComparable R O κ) : R.IsComparable P O κ := fun z hz =>
  let ⟨h₁, h₂, h₃, h₄⟩ := h z (by rwa [Finset.union_comm])
  ⟨h₂, h₁, h₄, h₃⟩

theorem IsComparable.mono {N : ℕ} {C κ' : ℝ} (h : P.IsComparable R O κ) (hP : P.IsAdmissible N C)
    (hR : R.IsAdmissible N C) (hκ : κ ≤ κ') : P.IsComparable R O κ' := fun z hz => by
  obtain ⟨hzP, hzR⟩ : z ∉ P.marks ∧ z ∉ R.marks := by simpa [not_or] using hz.2
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h z hz
  have h₅ := scale_pos hP.isMarking.1 hzP
  have h₆ := scale_pos hR.isMarking.1 hzR
  have h₇ := hP.isWeight.pos z ⟨hz.1.2, hzP⟩
  have h₈ := hR.isWeight.pos z ⟨hz.1.2, hzR⟩
  exact ⟨h₁.trans (by gcongr), h₂.trans (by gcongr), h₃.trans (by gcongr), h₄.trans (by gcongr)⟩

/-- The marked points on an open set are the same. -/
theorem IsComparable.mem_marks (h : P.IsComparable R O κ) (hR : IsMarking R.marks) (hO : IsOpen O)
    {a : ℂ} (ha : a ∈ O ∩ upperHalf) (haP : a ∈ P.marks) : a ∈ R.marks := by
  by_contra haR
  have hne : (𝓝[upperHalf \ {a}] a).NeBot :=
    accPt_principal_iff_nhdsWithin.1 (uniqueDiffOn_upperHalf a ha.2).accPt
  have h₁ : Tendsto (scale R.marks) (𝓝[upperHalf \ {a}] a) (𝓝 (scale R.marks a)) :=
    (contDiffAt_scale hR.1 haR).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun z => |κ| * ‖z - a‖) (𝓝[upperHalf \ {a}] a) (𝓝 0) := by
    have h : ContinuousAt (fun z => |κ| * ‖z - a‖) a := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  refine (scale_pos hR.1 haR).not_ge (le_of_tendsto_of_tendsto h₁ h₂ ?_)
  filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds ha.1),
    nhdsWithin_le_nhds (((P.marks ∪ R.marks).erase a).finite_toSet.isClosed.isOpen_compl.mem_nhds
      (by simp)), self_mem_nhdsWithin] with z hzO hz hza
  have hz' : z ∉ P.marks ∪ R.marks := fun h => hz (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hza.2, h⟩))
  refine (h z ⟨⟨hzO, hza.1⟩, hz'⟩).2.1.trans ?_
  have h₃ := scale_le haP (z := z) hza.2
  have h₄ := scale_pos ⟨a, haP⟩ fun h => hz' (Finset.mem_union_left _ h)
  exact (mul_le_mul_of_nonneg_right (le_abs_self κ) h₄.le).trans
    (mul_le_mul_of_nonneg_left h₃ (abs_nonneg κ))

/-- A map near the identity is invertible. -/
private theorem exists_unit {T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ} (hη : η ≤ 1 / 2)
    (h : ‖T - .id ℝ _‖ ≤ η) : ∃ u : ((Fin d → ℂ) →L[ℝ] Fin d → ℂ)ˣ, (u : _ →L[ℝ] _) = T ∧
      ‖(↑u⁻¹ : (Fin d → ℂ) →L[ℝ] Fin d → ℂ)‖ ≤ 2 ∧
      ‖(↑u⁻¹ : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) - .id ℝ _‖ ≤ 2 * η := by
  have h₁ : ‖1 - T‖ < 1 := by
    rw [norm_sub_rev]
    exact h.trans_lt (hη.trans_lt (by norm_num))
  obtain ⟨u, hu⟩ : IsUnit T := by simpa using isUnit_one_sub_of_norm_lt_one h₁
  have h₂ : (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) - 1 = -((T - 1) * ↑u⁻¹) := by
    rw [← hu, sub_mul, Units.mul_inv, one_mul, neg_sub]
  have h₃ : ‖(↑u⁻¹ : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) - 1‖ ≤
      η * ‖(↑u⁻¹ : (Fin d → ℂ) →L[ℝ] Fin d → ℂ)‖ := by
    rw [h₂, norm_neg]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h₄ : ‖(1 : (Fin d → ℂ) →L[ℝ] Fin d → ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h₅ := norm_le_norm_add_norm_sub' (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) 1
  have h₆ : ‖(↑u⁻¹ : (Fin d → ℂ) →L[ℝ] Fin d → ℂ)‖ ≤ 2 := by
    nlinarith [norm_nonneg (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] Fin d → ℂ)]
  refine ⟨u, hu, h₆, h₃.trans ?_⟩
  nlinarith [(norm_nonneg _).trans h]

theorem IsGauge.contDiffWithinAt (hG : P.IsGauge R O η G) (hO : IsOpen O) {z : ℂ}
    (hz : z ∈ (O ∩ upperHalf) \ P.marks) : ContDiffWithinAt ℝ ∞ G upperHalf z :=
  (hG.contDiffOn z hz).mono_of_mem_nhdsWithin (by
    filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hz.1.1), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (P.marks.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2)] with y h₁ h₂ h₃
    exact ⟨⟨h₁, h₂⟩, h₃⟩)

theorem IsGauge.comp_inverse (hG : P.IsGauge R O η G) (hη : η ≤ 1 / 2) {z : ℂ}
    (hz : z ∈ (O ∩ upperHalf) \ P.marks) : (G z).comp (Ring.inverse (G z)) = .id ℝ _ := by
  obtain ⟨u, hu, -⟩ := exists_unit hη (hG.norm_sub_le z hz)
  rw [← hu, Ring.inverse_unit]
  exact u.mul_inv

/-- **The inverse of a gauge** is a gauge in the other direction. -/
theorem IsGauge.inverse (hG : P.IsGauge R O η G) (h : P.IsComparable R O κ) (hκ : 1 ≤ κ)
    (hη : η ≤ 1 / 2) (hP : IsMarking P.marks) (hR : IsMarking R.marks) (hO : IsOpen O) :
    R.IsGauge P O (4 * κ * η) fun z => Ring.inverse (G z) := by
  have hset : (O ∩ upperHalf) \ R.marks = (O ∩ upperHalf) \ P.marks :=
    ext fun z => and_congr_right fun hz =>
      not_congr ⟨h.symm.mem_marks hP hO hz, h.mem_marks hR hO hz⟩
  have hz₀ : ∀ z ∈ (O ∩ upperHalf) \ P.marks, 0 ≤ η := fun z hz =>
    (norm_nonneg _).trans (hG.norm_sub_le z hz)
  have hs : ∀ z ∈ (O ∩ upperHalf) \ P.marks, scale R.marks z ≤ κ * scale P.marks z := fun z hz =>
    (h z ⟨hz.1, by simpa using ⟨hz.2, (hset ▸ hz).2⟩⟩).2.1
  refine ⟨fun z hz => ?_, fun s hs => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hset] at hz ⊢
    obtain ⟨u, hu, -⟩ := exists_unit hη (hG.norm_sub_le z hz)
    exact ContDiffAt.comp_contDiffWithinAt z (hu ▸ contDiffAt_ringInverse ℝ u) (hG.contDiffOn z hz)
  · have hsz : (s : ℂ) ∈ (O ∩ upperHalf) \ R.marks := ⟨⟨hs.1, by simp [upperHalf]⟩, hs.2⟩
    rw [hset] at hsz
    obtain ⟨u, hu, -⟩ := exists_unit hη (hG.norm_sub_le s hsz)
    rw [← hG.boundary s ⟨hs.1, hsz.2⟩, ← Submodule.map_comp, ← hu, Ring.inverse_unit]
    convert Submodule.map_id _
    exact LinearMap.ext fun x => congrArg (fun T : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => T x) u.inv_mul
  · rw [hset] at hz
    obtain ⟨u, hu, -, h'⟩ := exists_unit hη (hG.norm_sub_le z hz)
    rw [← hu, Ring.inverse_unit]
    exact h'.trans (by nlinarith [hz₀ z hz])
  · rw [hset] at hz
    obtain ⟨u, hu, h', -⟩ := exists_unit hη (hG.norm_sub_le z hz)
    have h₁ := ((hG.contDiffWithinAt hO hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h₂ := HasFDerivAt.comp_hasFDerivWithinAt z (hu ▸ hasFDerivAt_ringInverse (𝕜 := ℝ) u) h₁
    have h₃ : ‖fderivWithin ℝ (fun z => Ring.inverse (G z)) upperHalf z‖ ≤
        4 * ‖fderivWithin ℝ G upperHalf z‖ := by
      change ‖fderivWithin ℝ (Ring.inverse ∘ G) upperHalf z‖ ≤ _
      rw [h₂.fderivWithin (uniqueDiffOn_upperHalf z hz.1.2)]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [norm_neg]
      refine (ContinuousLinearMap.opNorm_mulLeftRight_apply_apply_le ℝ _ _ _).trans ?_
      nlinarith [norm_nonneg (↑u⁻¹ : (Fin d → ℂ) →L[ℝ] Fin d → ℂ)]
    have h₄ := hG.norm_fderiv_le z hz
    have h₅ := scale_pos hP.1 (z := z) hz.2
    calc scale R.marks z * ‖fderivWithin ℝ (fun z => Ring.inverse (G z)) upperHalf z‖
        ≤ κ * scale P.marks z * (4 * ‖fderivWithin ℝ G upperHalf z‖) :=
          mul_le_mul (hs z hz) h₃ (by positivity) (by positivity)
      _ = 4 * κ * (scale P.marks z * ‖fderivWithin ℝ G upperHalf z‖) := by ring
      _ ≤ 4 * κ * η := by gcongr
  · rw [hset] at hz
    rw [norm_sub_rev]
    calc scale R.marks z * ‖R.term z - P.term z‖
        ≤ κ * (scale P.marks z * ‖R.term z - P.term z‖) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hs z hz) (norm_nonneg _)
      _ ≤ κ * η := by gcongr; exact hG.norm_term_le z hz
      _ ≤ 4 * κ * η := by nlinarith [hz₀ z hz]

end BorderedOperator

end ScaledHalfPlane

end
