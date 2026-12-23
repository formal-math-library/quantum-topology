/-
Solutions of an operator with one end on a large part of the half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionFamilies.EndField
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedSections
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledFramed
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PieceValues
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Pieces

/-!
# Solutions on a part of the half plane

An operator with one end is framed by its equations.  A section that solves its equation up to the
distance `2 L` from the origin, and on which the equations vanish, is small near the origin if it is
bounded at the distances between `L` and `2 L`: it is so up to a positive power of `‖z‖ / L`.

## Main result

* `KnotContact.EndOperator.IsCap.exists_norm_le_part`
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact

open Gluing (endWeight bump)
open ScaledHalfPlane (area scale jet IsMarking)

/-- **Values of solutions** of an invertible problem, with the dependence on the radius up to which
their right-hand sides are not zero. -/
theorem EndProblem.IsPiece.exists_norm_le_rpow {Z : EndProblem} {N : ℕ} {A M δ : ℝ}
    (hZ : Z.IsPiece N A M δ) (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (r : Vec) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {v : ℂ → Vec} {p : Fin Z.unknowns → ℝ} {R η : ℝ}, 1 ≤ R → 0 ≤ η →
      v ∈ (Z.problem r).sections →
      (∀ z ∈ upperHalf, ‖((Z.problem r).operator v + ∑ j, p j • Z.image j) z‖ ≤ η) →
      (∀ z ∈ upperHalf, R < ‖z‖ → ((Z.problem r).operator v + ∑ j, p j • Z.image j) z = 0) →
      (∀ i, Z.form i v = 0) →
        ∀ z ∈ upperHalf, ‖v z‖ ≤ c * (1 + ‖z‖) ^ δ * (R ^ (1 - δ) * η) := by
  obtain ⟨c, hc, h⟩ := ScaledHalfPlane.exists_norm_value_sub_le 3 N A
  obtain ⟨-, -, X, f, a, b, hX', hF, ha, hb, -, hf, hfZ, hadm, hinv⟩ := hZ
  have hX : IsMarking X := hadm.isMarking
  obtain ⟨a₀, ha₀⟩ := hX.1
  have hA : 0 ≤ A := (norm_nonneg a₀).trans (hX' a₀ ha₀).2
  have hM : 0 ≤ M := by
    obtain ⟨e, hM, -⟩ := hinv
    exact (ContinuousLinearMap.opNorm_nonneg _).trans hM
  have hzX : ∀ z ∈ upperHalf, z ∈ upperHalf \ (X : Set ℂ) := fun z hz =>
    ⟨hz, fun h => (hX' z h).1.not_ge hz⟩
  refine ⟨c * (M * (Real.pi ^ (1 / 4 : ℝ) * (1 + A) ^ (1 / 2 - δ))) * (1 + A) ^ δ, by positivity,
    fun {v p R η} hR hη hv hle h0 hform z hz => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨ξ, hξ⟩ := exists_section hX (fun a ha => (hX' a ha).1) hδ.1 hv
  have hvc : ContinuousOn v (upperHalf \ X) :=
    hv.2.1.continuousOn.mono fun z hz => ⟨hz.1, fun i => i.elim0⟩
  have hξ' : (fun z => (ξ.1 z).1) =ᵐ[area X (endWeight X δ 0)] v :=
    hξ.mono fun z hz => congrArg Prod.fst hz
  have hvol : volume.real (Metric.closedBall (0 : ℂ) R) ^ (1 / 4 : ℝ) * (R + A) ^ (1 / 2 - δ) * η ≤
      Real.pi ^ (1 / 4 : ℝ) * (1 + A) ^ (1 / 2 - δ) * (R ^ (1 - δ) * η) := by
    have h1 : volume.real (Metric.closedBall (0 : ℂ) R) = R ^ (2 : ℝ) * Real.pi := by
      simp [measureReal_def, Complex.volume_closedBall, hR0.le]
    have h2 : (R + A) ^ (1 / 2 - δ) ≤ (1 + A) ^ (1 / 2 - δ) * R ^ (1 / 2 - δ) := by
      rw [← Real.mul_rpow (by positivity) hR0.le]
      exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by linarith [hδ.2])
    have h3 : R ^ (1 - δ) = R ^ (1 / 2 : ℝ) * R ^ (1 / 2 - δ) := by
      rw [← Real.rpow_add hR0]
      ring_nf
    rw [h1, Real.mul_rpow (by positivity) Real.pi_pos.le, ← Real.rpow_mul hR0.le, h3]
    norm_num
    calc R ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 4 : ℝ) * (R + A) ^ (1 / 2 - δ) * η
        ≤ R ^ (1 / 2 : ℝ) * Real.pi ^ (1 / 4 : ℝ) * ((1 + A) ^ (1 / 2 - δ) * R ^ (1 / 2 - δ)) * η :=
          by gcongr
      _ = _ := by ring
  have h1 := hinv.norm_le hadm (y := fun j => (a j)⁻¹ * p j) hvc hξ' (fun i => ?_)
    (c := volume.real (Metric.closedBall (0 : ℂ) R) ^ (1 / 4 : ℝ) * (R + A) ^ (1 / 2 - δ) * η) ?_
    (le_of_eq_of_le (eLpNorm_congr_ae ?_)
      (eLpNorm_scale_smul_le hX hδ.2 (fun a ha => (hX' a ha).2) hR0.le hη hle h0))
  · have hs := ScaledHalfPlane.scale_pos hX.1 (z := z) (hzX z hz).2
    have h2 : scale X z ≤ (1 + A) * (1 + ‖z‖) := (ScaledHalfPlane.scale_le ha₀
      (by rintro rfl; exact (hzX _ hz).2 ha₀)).trans ((norm_sub_le _ _).trans (by
        nlinarith [(hX' a₀ ha₀).2, norm_nonneg z]))
    have h3 := (h X _ hX hadm.card_le hadm.isWeight _ ξ v hvc hξ' z (hzX z hz)).1
    have h4 : 1 ≤ ((1 + A) * (1 + ‖z‖)) ^ δ * endWeight X δ 0 z := by
      rw [endWeight, Real.rpow_zero, mul_one, Real.rpow_neg hs.le, ← div_eq_mul_inv,
        one_le_div (by positivity)]
      exact Real.rpow_le_rpow hs.le h2 hδ.1.le
    calc ‖v z‖ ≤ ((1 + A) * (1 + ‖z‖)) ^ δ * (endWeight X δ 0 z * ‖v z‖) := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (norm_nonneg _) h4
      _ ≤ ((1 + A) * (1 + ‖z‖)) ^ δ * (c * (M * (Real.pi ^ (1 / 4 : ℝ) * (1 + A) ^ (1 / 2 - δ) *
          (R ^ (1 - δ) * η)))) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left hvol hM)) hc)) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
        ring
  · change ((b i • f i).sum fun z ℓ => ℓ (v z)) = 0
    rw [Finsupp.sum_smul_index' fun _ => rfl]
    have h2 := (hfZ i v).symm.trans (hform i)
    simp only [smul_apply, ← Finsupp.smul_sum, h2, smul_zero]
  · positivity
  · have hB := ScaledHalfPlane.isBoundedField_symbol (w := endWeight X δ 0) hX
      hadm.continuousOn_term hadm.norm_term_le
    filter_upwards [ScaledHalfPlane.coeFn_operator hB ξ, hξ,
      ScaledHalfPlane.ae_mem_area X (endWeight X δ 0)] with z h₁ h₂ hz
    have h3 : ∀ j, ((a j)⁻¹ * p j) • (a j • Z.image j) z = (p j • Z.image j) z := fun j => by
      rw [Pi.smul_apply, smul_smul, mul_right_comm, inv_mul_cancel₀ (ha j).ne', one_mul,
        Pi.smul_apply]
    have h4 : (Z.problem r).operator v z = fderivWithin ℝ v upperHalf z 1 +
        Complex.I • fderivWithin ℝ v upperHalf z Complex.I + Z.potential z (v z) :=
      if_pos ⟨hz.1, fun i => i.elim0⟩
    rw [h₁, h₂, ScaledHalfPlane.symbol_apply, Pi.add_apply, h4, Finset.sum_apply]
    simp only [jet, smul_add, smul_comm Complex.I, h3]
    abel

/-- The derivative of a cut-off at the radius `L`. -/
theorem exists_norm_fderiv_bump_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {L : ℝ}, 0 < L → ∀ z, ‖fderiv ℝ (bump 0 L) z‖ ≤ K / L := by
  have hc : Continuous (fderiv ℝ (bump 0 1)) :=
    (Gluing.contDiff_bump one_pos).continuous_fderiv (by simp)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 3).exists_bound_of_continuousOn hc.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  refine ⟨K, hK0, fun {L} hL z => ?_⟩
  have h1 : bump 0 L = fun z => bump 0 1 (L⁻¹ • z) := funext fun z => by
    simp [bump, abs_of_pos hL, div_eq_inv_mul]
  rw [h1, fderiv_comp_smul, norm_smul, norm_inv, Real.norm_of_nonneg hL.le, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hL.le
  by_cases h2 : ‖L⁻¹ • z‖ ≤ 3
  · exact hK _ (mem_closedBall_zero_iff.2 h2)
  · have h3 : bump 0 1 =ᶠ[𝓝 (L⁻¹ • z)] fun _ => 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt (not_le.1 h2)] with w hw
      exact Gluing.bump_eq_zero one_pos (by simpa using (by linarith : (2 : ℝ) ≤ ‖w‖))
    rw [h3.fderiv_eq]
    simpa using hK0

/-- The operator on a section that is cut off. -/
theorem dbarOperator_indicator_smul {B : ℂ → Vec →L[ℝ] Vec} {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {u : ℂ → Vec} (hu : ContDiffOn ℝ ∞ u upperHalf) {z : ℂ} (hz : z ∈ upperHalf) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (upperHalf.indicator fun z => χ z • u z) z =
      χ z • dbarOperator (Fin.elim0 : Fin 0 → ℝ) B u z +
        (fderiv ℝ χ z 1 + Complex.I * fderiv ℝ χ z Complex.I) • u z := by
  have h1 : fderivWithin ℝ (upperHalf.indicator fun z => χ z • u z) upperHalf z =
      χ z • fderivWithin ℝ u upperHalf z + (fderiv ℝ χ z).smulRight (u z) := by
    rw [fderivWithin_congr (f := fun z => χ z • u z) (fun w hw => indicator_of_mem hw _)
      (indicator_of_mem hz _)]
    exact (((hχ.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt).smul
      ((hu z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt).fderivWithin
        (ScaledHalfPlane.uniqueDiffOn_upperHalf z hz)
  rw [dbarOperator_apply _ _ hz, dbarOperator_apply _ _ hz, h1, indicator_of_mem hz, map_smul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_add, add_smul,
    mul_smul, Complex.coe_smul, smul_comm Complex.I]
  abel

/-- **Solutions on a part of the half plane** on which the equations vanish are small near the
origin. -/
theorem EndOperator.IsCap.exists_norm_le_part {C : EndOperator} {r : Vec} (h : C.IsCap r) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ c L₀ : ℝ, 0 ≤ c ∧ 1 ≤ L₀ ∧ ∀ {L S : ℝ} {u : ℂ → Vec}, L₀ ≤ L →
      ContDiffOn ℝ ∞ u upperHalf → (∀ s : ℝ, |s| ≤ 2 * L → u s ∈ (C.frame s).range) →
      (∀ z ∈ upperHalf, ‖z‖ ≤ 2 * L → C.operator u z = 0) → (∀ i, C.forms i u = 0) →
      (∀ z ∈ upperHalf, L ≤ ‖z‖ → ‖z‖ ≤ 2 * L → ‖u z‖ ≤ S) →
        ∀ z ∈ upperHalf, ‖z‖ ≤ L → ‖u z‖ ≤ c * ((1 + ‖z‖) / L) ^ δ * S := by
  obtain ⟨δ₀, hδ₀, hp⟩ := h.exists_isFramed_iff
  obtain ⟨δ, hδ⟩ := nonempty_Ioo.2 (lt_min hδ₀ (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨hδ1, hδ2⟩ := lt_min_iff.1 hδ.2
  have hC := h.isFramed.isComparable
  obtain ⟨N, A, M, hZ⟩ := (hp δ ⟨hδ.1, hδ1⟩ C.toProblem hC.isOver (fun j => j.elim0)
    ⟨0, fun j => j.elim0⟩ h.isFramed.2.2.2.2.1).1 hC.isFramed
  obtain ⟨c, hc0, hc⟩ := hZ.exists_norm_le_rpow ⟨hδ.1, hδ2⟩ r
  obtain ⟨K, hK0, hK⟩ := exists_norm_fderiv_bump_le
  have hf (i : Fin C.index) : C.forms i ∈ discForms (Fin.elim0 : Fin 0 → ℝ) :=
    h.isFramed.2.2.2.2.1 i
  choose g hg hgC using fun i => exists_finsupp_eq (hf i)
  obtain ⟨L₀, hL₀⟩ : BddAbove (norm '' ⋃ i, ((g i).support : Set ℂ)) :=
    ((finite_iUnion fun i => (g i).support.finite_toSet).image _).bddAbove
  refine ⟨δ, ⟨hδ.1, by linarith⟩, c * (2 ^ (1 - δ) * (2 * K)), max L₀ 1, by positivity,
    le_max_right _ _, fun {L S u} hL hu hF hD hq hS z hz hzL => ?_⟩
  obtain ⟨hL₀', hL1⟩ := max_le_iff.1 hL
  have hL0 : 0 < L := by linarith
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS L (by simp [upperHalf]) (by simp [abs_of_pos hL0])
    (by simp [abs_of_pos hL0]; linarith))
  have hχ := Gluing.contDiff_bump (a := 0) hL0
  have hχ1 {z : ℂ} (hz : ‖z‖ ≤ L) : bump 0 L z = 1 := Gluing.bump_eq_one hL0 (by simpa)
  have hχ0 {z : ℂ} (hz : 2 * L ≤ ‖z‖) : bump 0 L z = 0 := Gluing.bump_eq_zero hL0 (by simpa)
  set v := upperHalf.indicator fun z => bump 0 L z • u z with hvdef
  have hv {z : ℂ} (hz : z ∈ upperHalf) (hzL : ‖z‖ ≤ L) : v z = u z :=
    (indicator_of_mem hz _).trans (by rw [hχ1 hzL, one_smul])
  have hDv {z : ℂ} (hz : z ∈ upperHalf) : C.operator v z = bump 0 L z • C.operator u z +
      (fderiv ℝ (bump 0 L) z 1 + Complex.I * fderiv ℝ (bump 0 L) z Complex.I) • u z :=
    dbarOperator_indicator_smul hχ hu hz
  have hmem : v ∈ (C.toProblem.problem r).sections := by
    refine ⟨fun z hz => indicator_of_notMem (by rwa [← puncturedHalf_elim0]) _, ?_, fun s _ => ?_,
      fun i => i.elim0, 0, ?_⟩
    · change ContDiffOn ℝ ∞ v (puncturedHalf Fin.elim0)
      rw [puncturedHalf_elim0]
      exact (hχ.contDiffOn.smul hu).congr fun z hz => indicator_of_mem hz _
    · have hs : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
      have h1 : v s = bump 0 L s • u s := indicator_of_mem hs _
      rw [h1]
      rcases le_total |s| (2 * L) with h2 | h2
      · exact (C.frame s).range.smul_mem _ (hF s h2)
      · rw [hχ0 (by simpa using h2), zero_smul]
        exact (C.frame s).range.zero_mem
    · refine (isExpDecaying_zero _).congr (R := Real.log (2 * L)) fun w hw h1 => ?_
      have h2 : 2 * L ≤ ‖Complex.exp w‖ := by
        rw [Complex.norm_exp]
        exact ((Real.log_lt_iff_lt_exp (by positivity)).1 (by linarith)).le
      have h3 : v (Complex.exp w) = 0 :=
        indicator_apply_eq_zero.2 fun _ => by rw [hχ0 h2, zero_smul]
      rw [h3, zero_smul, sub_zero]
  have hsum (v : ℂ → Vec) (p : Fin C.toProblem.unknowns → ℝ) :
      (C.toProblem.problem r).operator v + ∑ j, p j • C.toProblem.image j = C.operator v :=
    add_zero _
  have hflat {z : ℂ} (hz : ‖z‖ < L ∨ 2 * L < ‖z‖) : fderiv ℝ (bump 0 L) z = 0 := by
    rcases hz with hz | hz
    · have h1 : bump 0 L =ᶠ[𝓝 z] fun _ => 1 := by
        filter_upwards [continuous_norm.continuousAt.eventually_lt_const hz] with w hw
        exact hχ1 hw.le
      rw [h1.fderiv_eq, fderiv_const_apply]
    · have h1 : bump 0 L =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [continuous_norm.continuousAt.eventually_const_lt hz] with w hw
        exact hχ0 hw.le
      rw [h1.fderiv_eq, fderiv_const_apply]
  have hqv (i : Fin C.index) : C.forms i v = 0 := by
    rw [← hq i, hgC]
    refine Finsupp.sum_congr fun z hz => congrArg _ (hv ?_ ?_)
    · exact puncturedHalf_elim0 ▸ hg i z hz
    · exact (hL₀ (mem_image_of_mem _ (mem_iUnion.2 ⟨i, hz⟩))).trans hL₀'
  have key := hc (p := 0) (R := 2 * L) (η := 2 * (K / L) * S) (by linarith) (by positivity) hmem
    (fun z hz => ?_) (fun z hz hzL => ?_) (fun i => ?_) z hz
  · rw [hv hz hzL] at key
    refine key.trans_eq ?_
    rw [Real.div_rpow (by positivity) hL0.le, Real.mul_rpow (by norm_num) hL0.le,
      Real.rpow_sub hL0, Real.rpow_one]
    field_simp
  · rw [hsum, hDv hz]
    by_cases h1 : ‖z‖ < L ∨ 2 * L < ‖z‖
    · rw [hflat h1]
      rcases h1 with h1 | h1
      · simp only [hD z hz (by linarith), smul_zero]
        simpa using (by positivity : 0 ≤ 2 * (K / L) * S)
      · simpa [hχ0 h1.le] using (by positivity : 0 ≤ 2 * (K / L) * S)
    · simp only [not_or, not_lt] at h1
      rw [hD z hz h1.2, smul_zero, zero_add, norm_smul]
      refine mul_le_mul ((norm_add_le _ _).trans ?_) (hS z hz h1.1 h1.2) (norm_nonneg _)
        (by positivity)
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, two_mul]
      exact add_le_add
        (((fderiv ℝ (bump 0 L) z).le_of_opNorm_le (hK hL0 z) 1).trans_eq (by simp))
        (((fderiv ℝ (bump 0 L) z).le_of_opNorm_le (hK hL0 z) Complex.I).trans_eq (by simp))
  · rw [hsum, hDv hz, hχ0 hzL.le, hflat (.inr hzL)]
    simp
  · exact hqv i

end KnotContact

end
