/-
The constants of the estimates for two frames which are close.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Operator

/-!
# Constants for two frames

The constants of the estimates at a connection are uniform for all frames which are close to a
frame, and a solution for the frame solves the equation for these frames up to a small error.

## Main results

* `FurtherProofs.PropertyP.IsFrameNear.hasGap`: the gap of the covariant derivative.
* `FurtherProofs.PropertyP.IsFrameNear.isSliceBound`: the constants.
* `FurtherProofs.PropertyP.IsFrameNear.eLpNorm_error_le`: the error.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e f : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ}
  {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q} {A : Fin 4 → M → ℍ[ℝ]}
  [BoundarylessManifold I M] [SigmaCompactSpace M] {K : Set M} {δ : ℝ} (h : IsFrameNear he f K δ)

include h

/-- **The gap of the covariant derivative** for a frame close to `e`. -/
theorem IsFrameNear.hasGap (hf : IsLocalFrameOn I E ∞ f univ) (hδ : δ ≤ 1 / 8) {C : ℝ≥0}
    (hC : HasGap (I := I) e q A C) : HasGap (I := I) f q (formIn he f A) (2 ^ 15 * C) :=
  fun φ hφ => by
    have h1 : eLpNorm (covForm e A φ) 2 (frameVolume e) ≤
        (5 : ℝ≥0) * eLpNorm (covForm f (formIn he f A) φ) 2 (frameVolume e) := by
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := covForm f (formIn he f A) φ)
        (c := 5) (ae_of_all _ fun x => NNReal.coe_le_coe.1 ?_) 2).trans_eq (ENNReal.smul_def _ _)
      set a := covForm f (formIn he f A) φ x
      have h2 : covForm e A φ x = formTurn (frameMatrix hf e x) a := by
        rw [← covForm_formIn, formIn_formIn hf he]
      have h3 := (h.isNearOne_symm hf hδ x).norm_formTurn_sub_le a
      have h4 := norm_le_norm_add_norm_sub a (formTurn (frameMatrix hf e x) a)
      have h5 : δ * ‖a‖ ≤ 1 / 8 * ‖a‖ := mul_le_mul_of_nonneg_right hδ (norm_nonneg a)
      rw [norm_sub_rev] at h3
      rw [NNReal.coe_mul, coe_nnnorm, coe_nnnorm, h2, NNReal.coe_ofNat]
      linarith
    have h2 := eLpNorm_le_mul_of_le_smul (h.frameVolume_le hf hδ) (by norm_num) one_le_two φ
    have h3 := eLpNorm_le_mul_of_le_smul (h.frameVolume_ge hf hδ) (by norm_num) one_le_two
      (covForm f (formIn he f A) φ)
    refine (h2.trans (mul_le_mul_right ((hC φ hφ).trans (mul_le_mul_right
      (h1.trans (mul_le_mul_right h3 _)) _)) _)).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
      ← ENNReal.coe_mul]
    refine mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _
    rw [show 64 * C * 5 * 64 = 20480 * C by ring]
    exact mul_le_mul_left (by norm_num) _

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The self-dual part of the curvature for a frame close to `e`. -/
theorem IsFrameNear.norm_selfDualCurvature_sub_le (hf : IsLocalFrameOn I E ∞ f univ)
    (hδ : δ ≤ 1 / 8) (hA : IsConnection I q A) (i : Fin 3) (x : M) :
    ‖selfDualCurvature hf (formIn he f A) i x - selfDualCurvature he A i x‖ ≤
      6 * δ * ∑ k, ∑ l, ‖curvature he A k l x‖ := by
  have h1 := fun i j => (h.isNearOne x).norm_rotated_sub_le (by linarith)
    (fun k l => curvature he A k l x) i j
  simp only [selfDualCurvature, selfDual, curvature_formIn (he := he) (hf := hf)
    fun i => (hA i).1.mdifferentiableAt (by simp)]
  rw [add_sub_add_comm]
  refine (norm_add_le_of_le (h1 _ _) (h1 _ _)).trans_eq ?_
  ring

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Outside `K` the curvature is the same. -/
theorem IsFrameNear.selfDualCurvature_eq (hf : IsLocalFrameOn I E ∞ f univ)
    (hA : IsConnection I q A) (i : Fin 3) {x : M} (hx : x ∉ K) :
    selfDualCurvature hf (formIn he f A) i x = selfDualCurvature he A i x := by
  simp [selfDualCurvature, selfDual, curvature_formIn (he := he) (hf := hf)
    fun i => (hA i).1.mdifferentiableAt (by simp), h.frameMatrix_of_notMem hx, rotated,
    Matrix.one_apply]

/-- **The constants of the estimates** for a frame close to `e`. -/
theorem IsFrameNear.isSliceBound (hf : IsLocalFrameOn I E ∞ f univ) (hδ : δ ≤ 1 / 8)
    (hA : IsConnection I q A) {T B L b : ℝ≥0} (hT : IsSliceBound he P A T)
    (hB : ∀ x ∈ K, ∀ i j, ‖curvature he A i j x‖ ≤ B) (hL : ∀ i x, ‖A i x‖ ≤ L)
    (hb : P'.majorant.bound ≤ b) :
    IsSliceBound hf P' (formIn he f A) (2 ^ 15 * (T + B + L + 1) + b) := by
  have hT0 := T.coe_nonneg
  have hB0 := B.coe_nonneg
  have hL0 := L.coe_nonneg
  have hb0 := b.coe_nonneg
  have hc : ∀ x i j k, |structureFunction hf i j k x - structureFunction he i j k x| ≤
      50 * (T + 1) := fun x i j k =>
    (h.abs_structureFunction_sub_le hf hδ (hT.structureFunction_le x) i j k).trans (by
      nlinarith [mul_le_mul_of_nonneg_left hδ (show (0 : ℝ) ≤ T + 1 by positivity)])
  have hT' : ((2 ^ 15 * (T + B + L + 1) + b : ℝ≥0) : ℝ) = 2 ^ 15 * (T + B + L + 1) + b := by
    push_cast
    ring
  refine ⟨fun x i j k => ?_, fun x => ?_, fun i x => ?_, fun φ hφ => ?_, hb.trans le_add_self⟩
  · have h2 := abs_add_le (structureFunction he i j k x)
      (structureFunction hf i j k x - structureFunction he i j k x)
    rw [add_sub_cancel] at h2
    rw [hT']
    linarith [hT.structureFunction_le x i j k, hc x i j k]
  · have h1 : ∀ i, ‖formIn he f A i x - A i x‖ ≤ L := fun i =>
      ((h.isNearOne x).norm_sum_smul_sub_le (fun j => hL j x) i).trans (by
        nlinarith [mul_le_mul_of_nonneg_right hδ hL0])
    have h2 := norm_deformationPotential_sub_le (hf := hf) (hc x) h1
    have h3 := norm_le_norm_add_norm_sub (deformationPotential he A x)
      (deformationPotential hf (formIn he f A) x)
    rw [norm_sub_rev] at h3
    rw [hT']
    linarith [hT.potential_le x]
  · rw [hT']
    by_cases hx : x ∈ K
    · have h1 := h.norm_selfDualCurvature_sub_le hf hδ hA i x
      have h2 : ∑ k, ∑ l, ‖curvature he A k l x‖ ≤ 16 * B := by
        refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hB x hx k l).trans_eq ?_
        simp
        ring
      have h3 : 0 ≤ ∑ k, ∑ l, ‖curvature he A k l x‖ :=
        Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _
      have h4 := norm_le_norm_add_norm_sub (selfDualCurvature he A i x)
        (selfDualCurvature hf (formIn he f A) i x)
      rw [norm_sub_rev] at h4
      have h5 := mul_le_mul_of_nonneg_right hδ h3
      linarith [hT.curvature_le i x]
    · rw [h.selfDualCurvature_eq hf hA i hx]
      linarith [hT.curvature_le i x]
  · refine (h.hasGap hf hδ hT.hasGap φ hφ).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _)
    rw [← NNReal.coe_le_coe, hT']
    push_cast
    linarith

/-- **The error of the equation** for a frame close to `e`. -/
theorem IsFrameNear.eLpNorm_error_le (hf : IsLocalFrameOn I E ∞ f univ) (hδ : δ ≤ 1 / 8)
    (hA : IsConnection I q A) (hPP' : IsSameTerm he P P') {κ F : ℝ≥0}
    (hκ : eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) 2 (frameVolume e) ≤ κ)
    (hF : ∀ i j, eLpNorm (curvature he A i j) 2 (frameVolume e) ≤ F) :
    eLpNorm (selfDualForm (selfDualCurvature hf (formIn he f A) + P'.toFun (formIn he f A))) 2
      (frameVolume f) ≤ (64 : ℝ≥0) * (κ + ENNReal.ofReal (18 * δ) * (16 * F)) := by
  set d := selfDualForm (selfDualCurvature hf (formIn he f A) - selfDualCurvature he A) with hd
  have hc := fun i j => (contMDiff_curvature he (fun i => (hA i).1) i j).continuous
  have hP := fun i => (P.contMDiff i hA).continuous
  have h1 : selfDualForm (selfDualCurvature hf (formIn he f A) + P'.toFun (formIn he f A)) =
      selfDualForm (selfDualCurvature he A + P.toFun A) + d := by
    rw [hPP'.toFun_eq hA]
    funext x
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [selfDualForm, hd]
    · simp only [selfDualForm, hd, Pi.add_apply, Pi.sub_apply, PiLp.add_apply, Fin.cons_succ]
      abel
  have h2 : eLpNorm d 2 (frameVolume e) ≤ ENNReal.ofReal (18 * δ) * (16 * F) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (g := fun x => ∑ k, ∑ l, ‖curvature he A k l x‖) (c := 18 * δ)
      (ae_of_all _ fun x => ?_) 2).trans (mul_le_mul_right ?_ _)
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
        norm_nonneg _)]
      refine (norm_le_sum_norm _).trans ?_
      rw [Fin.sum_univ_succ]
      refine (add_le_add norm_zero.le (Finset.sum_le_sum fun i _ =>
        h.norm_selfDualCurvature_sub_le hf hδ hA i x)).trans_eq ?_
      simp
      ring
    · have h3 : (fun x => ∑ k, ∑ l, ‖curvature he A k l x‖) =
          ∑ p : Fin 4 × Fin 4, fun x => ‖curvature he A p.1 p.2 x‖ := by
        funext x
        rw [Finset.sum_apply, Fintype.sum_prod_type]
      have h4 : ∀ p : Fin 4 × Fin 4, eLpNorm (fun x => ‖curvature he A p.1 p.2 x‖) 2
          (frameVolume e) ≤ F := fun p => by
        rw [eLpNorm_norm]
        exact hF p.1 p.2
      rw [h3]
      refine (eLpNorm_sum_le (fun p _ => (hc p.1 p.2).norm.aestronglyMeasurable) one_le_two).trans
        ((Finset.sum_le_sum fun p _ => h4 p).trans_eq ?_)
      simp
  have hc₁ : ∀ i, Continuous (selfDualCurvature he A i) := fun i =>
    (hc 0 i.succ).add (hc (i + 1).succ (i + 2).succ)
  have hA' : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (formIn he f A i) := fun i =>
    contMDiff_finsetSum fun j _ => (contMDiff_frameMatrix he hf i j).smul (hA j).1
  have hc₂ : ∀ i, Continuous (selfDualCurvature hf (formIn he f A) i) := fun i =>
    (contMDiff_curvature hf hA' 0 i.succ).continuous.add
      (contMDiff_curvature hf hA' (i + 1).succ (i + 2).succ).continuous
  have h3 : Continuous (selfDualForm (selfDualCurvature he A + P.toFun A)) :=
    continuous_selfDualForm fun i => (hc₁ i).add (hP i)
  have h4 : Continuous d := continuous_selfDualForm fun i => (hc₂ i).sub (hc₁ i)
  rw [h1]
  exact (eLpNorm_le_mul_of_le_smul (h.frameVolume_le hf hδ) (by norm_num) one_le_two _).trans
    (mul_le_mul_right ((eLpNorm_add_le h3.aestronglyMeasurable h4.aestronglyMeasurable
      one_le_two).trans (add_le_add hκ h2)) _)

end FurtherProofs.PropertyP
