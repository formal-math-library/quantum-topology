/-
The classes of connections for frames which are close to a frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Close
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces

/-!
# Classes of connections and frames

The components of a form in a frame close to `e` are as large as those in `e`, up to a factor.  So
the classes of connections are the same.

## Main results

* `FurtherProofs.PropertyP.IsFrameNear.eLpNorm_formIn_le`,
  `FurtherProofs.PropertyP.IsFrameNear.eLpNorm_le_formIn`: the norms.
* `FurtherProofs.PropertyP.IsFrameNear.inClass_formIn_iff`: the classes.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {A B : Fin 4 → M → ℍ[ℝ]} {K : Set M} {δ : ℝ}

/-- The components of a form in its own frame. -/
@[simp]
theorem formIn_self (A : Fin 4 → M → ℍ[ℝ]) : formIn he e A = A := by
  have h1 : ∀ x, frameMatrix he e x = 1 := fun x =>
    frameMatrix_eq he fun i => by simp [Matrix.one_apply]
  funext i x
  simp [formIn, h1, Matrix.one_apply]

namespace IsFrameNear

variable (h : IsFrameNear he f K δ) (hf : IsLocalFrameOn I E ∞ f univ) (hδ : δ ≤ 1 / 8)
include h

theorem mono {δ' : ℝ} (hδ : δ ≤ δ') : IsFrameNear he f K δ' where
  eq_of_notMem := h.eq_of_notMem
  isNearOne x i j := (h.isNearOne x i j).trans hδ
  abs_frameDeriv_le k i j x := (h.abs_frameDeriv_le k i j x).trans hδ

include hδ

theorem norm_formIn_le (a : Fin 4 → M → ℍ[ℝ]) (x : M) :
    ‖toForm (formIn he f a) x‖ ≤ 3 * ‖toForm a x‖ := by
  have h1 := (h.isNearOne x).norm_formTurn_sub_le (toForm a x)
  have h2 := norm_le_norm_add_norm_sub' (formTurn (frameMatrix he f x) (toForm a x)) (toForm a x)
  have h3 : δ * ‖toForm a x‖ ≤ 1 / 8 * ‖toForm a x‖ := by gcongr
  rw [toForm_formIn]
  linarith

/-- The components of a bounded form in a frame close to `e` are bounded. -/
theorem exists_norm_formIn_le (hA : ∃ b, ∀ i x, ‖A i x‖ ≤ b) :
    ∃ b, ∀ i x, ‖formIn he f A i x‖ ≤ b := by
  obtain ⟨b, hb⟩ := hA
  refine ⟨3 * ∑ _i : Fin 4, b, fun i x => (PiLp.norm_apply_le (toForm (formIn he f A) x) i).trans
    ((h.norm_formIn_le hδ A x).trans (mul_le_mul_of_nonneg_left ((norm_le_sum_norm _).trans
      (Finset.sum_le_sum fun i _ => hb i x)) (by norm_num)))⟩

include hf

theorem norm_le_formIn (a : Fin 4 → M → ℍ[ℝ]) (x : M) :
    ‖toForm a x‖ ≤ 5 * ‖toForm (formIn he f a) x‖ := by
  set b := formIn he f a
  have h1 := (h.isNearOne_symm hf hδ x).norm_formTurn_sub_le (toForm b x)
  have h2 := norm_le_norm_add_norm_sub' (formTurn (frameMatrix hf e x) (toForm b x)) (toForm b x)
  have h3 : δ * ‖toForm b x‖ ≤ 1 / 8 * ‖toForm b x‖ := by gcongr
  have h4 : toForm a x = formTurn (frameMatrix hf e x) (toForm b x) := by
    rw [← toForm_formIn, formIn_formIn]
  rw [h4]
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] {p : ℝ≥0∞}

/-- **The norm of the components in a frame close to `e`.** -/
theorem eLpNorm_formIn_le (hp : 1 ≤ p) (a : Fin 4 → M → ℍ[ℝ]) :
    eLpNorm (toForm (formIn he f a)) p (frameVolume f) ≤
      (2 ^ 9 : ℝ≥0) * eLpNorm (toForm a) p (frameVolume e) := by
  refine (eLpNorm_le_mul_of_le_smul (h.frameVolume_le hf hδ) (by norm_num) hp _).trans ?_
  have h1 := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (f := toForm (formIn he f a))
    (g := toForm a) (μ := frameVolume e) (c := 3) (ae_of_all _ fun x => h.norm_formIn_le hδ a x) p
  rw [ENNReal.smul_def, smul_eq_mul] at h1
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← mul_assoc, ← ENNReal.coe_mul]
  exact mul_le_mul_left (ENNReal.coe_le_coe.2 (by norm_num)) _

theorem eLpNorm_le_formIn (hp : 1 ≤ p) (a : Fin 4 → M → ℍ[ℝ]) :
    eLpNorm (toForm a) p (frameVolume e) ≤
      (2 ^ 9 : ℝ≥0) * eLpNorm (toForm (formIn he f a)) p (frameVolume f) := by
  refine (eLpNorm_le_mul_of_le_smul (h.frameVolume_ge hf hδ) (by norm_num) hp _).trans ?_
  have h1 := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (f := toForm a)
    (g := toForm (formIn he f a)) (μ := frameVolume f) (c := 5)
    (ae_of_all _ fun x => h.norm_le_formIn hf hδ a x) p
  rw [ENNReal.smul_def, smul_eq_mul] at h1
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← mul_assoc, ← ENNReal.coe_mul]
  exact mul_le_mul_left (ENNReal.coe_le_coe.2 (by norm_num)) _

variable (ht : IsTwist e q) (ht' : IsTwist f q) (hA : IsConnection I q A) (hB : IsConnection I q B)
include ht ht' hA hB

theorem isNear_formIn_iff : IsNear f (formIn he f A) (formIn he f B) ↔ IsNear e A B := by
  have hA' := hA.formIn ht ht' he hf
  have hB' := hB.formIn ht ht' he hf
  constructor
  · rintro ⟨h1, C, hC⟩
    rw [← formIn_sub] at h1 hC
    exact ⟨⟨(hA.continuous_toForm_sub hB).aestronglyMeasurable,
      (h.eLpNorm_le_formIn hf hδ (by norm_num) _).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top h1.2)⟩, 5 * C, fun x =>
      (h.norm_le_formIn hf hδ _ x).trans (by linarith [hC x])⟩
  · rintro ⟨h1, C, hC⟩
    refine ⟨⟨(hA'.continuous_toForm_sub hB').aestronglyMeasurable, ?_⟩, 3 * C, fun x => ?_⟩
    · rw [← formIn_sub]
      exact (h.eLpNorm_formIn_le hf hδ (by norm_num) _).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top h1.2)
    · rw [← formIn_sub]
      exact (h.norm_formIn_le hδ _ x).trans (by linarith [hC x])

/-- **The classes of connections are the same** for a frame close to `e`. -/
theorem inClass_formIn_iff :
    InClass f q (formIn he f A) (formIn he f B) ↔ InClass e q A B := by
  refine exists_congr fun u => and_congr_right fun hu => ?_
  rw [gaugeTransform_formIn]
  exact h.isNear_formIn_iff hf hδ ht ht' (hB.gaugeTransform ht he hu) hA

end IsFrameNear

end FurtherProofs.PropertyP
