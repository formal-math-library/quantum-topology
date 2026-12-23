/-
Small solutions near the wall are smooth connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Divergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SmallZeros

/-!
# Small solutions near the wall are smooth

The small solutions of class `L²_1` near the reducible connection are the smooth anti-self-dual
connections in the slice through it which are orthogonal to the harmonic forms.

## Main results

* `FurtherProofs.InstantonKnot.IsWallZero.exists_isJet`: solutions of class `L²_1` are smooth.
* `FurtherProofs.InstantonKnot.isWallZero_of_isSolution`: smooth solutions are of this kind.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory Metric
open FurtherProofs.PropertyP (FormSpace selfDualForm formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {r : ℝ} {K : ℝ≥0} {h : IsWallBound r K}
  {J : (wallLine r).toQuaternionBundle.imaginaryForms.jets}
  {w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ImaginaryForm 4}

/-- The equation of anti-self-duality with gauge fixing at a point. -/
private theorem deformation_add_eq_iff
    (hw : (wallLine r).toQuaternionBundle.imaginaryForms.IsSmooth w)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    (wallLine r).toQuaternionBundle.deformation 0 (fun y => toForm (w y)) x +
      (1 / 2 : ℝ) • formBracket (toForm (w x)) (toForm (w x)) =
        -selfDualForm ((wallLine r).toQuaternionBundle.selfDualCurvature 0) x ↔
    (wallLine r).toQuaternionBundle.deformation 0 (fun y => toForm (w y)) x 0 = 0 ∧
      ∀ i, (wallLine r).toQuaternionBundle.selfDualCurvature (fun y => toForm (w y)) i x = 0 := by
  have ha := QuaternionBundle.isConnection_toForm (F := (wallLine r).toQuaternionBundle) hw
  have h1 (i : Fin 3) := (wallLine r).toQuaternionBundle.selfDualCurvature_add
    ((wallLine r).toQuaternionBundle.isConnection_zero.1.isDiffAt x) (ha.1.isDiffAt x) i
  simp only [Pi.zero_apply, zero_add] at h1
  have h0 : formBracket (toForm (w x)) (toForm (w x)) 0 = 0 := by
    simp [PropertyP.formBracket_apply_zero, Ring.lie_def]
  have h2 (p : FormSpace) :
      p = -selfDualForm ((wallLine r).toQuaternionBundle.selfDualCurvature 0) x ↔ p 0 = 0 ∧
        ∀ i : Fin 3, (wallLine r).toQuaternionBundle.selfDualCurvature 0 i x + p i.succ = 0 := by
    refine ⟨fun hp => ?_, fun hp => PiLp.ext fun i => Fin.cases ?_ (fun i => ?_) i⟩
    · rw [hp]
      exact ⟨neg_zero, fun i => add_neg_cancel _⟩
    · exact hp.1.trans neg_zero.symm
    · exact eq_neg_of_add_eq_zero_right (hp.2 i)
  rw [h2]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · rw [PiLp.add_apply, PiLp.smul_apply, h0, smul_zero, add_zero]
  · rw [h1, PiLp.add_apply, PiLp.smul_apply, add_assoc]

/-- **Small solutions of class `L²_1`** are smooth solutions in the slice. -/
theorem IsWallZero.exists_isJet (hJ : IsWallZero h J) :
    ∃ w, (wallLine r).toQuaternionBundle.imaginaryForms.IsJet J.1 w ∧
      (wallLine r).toQuaternionBundle.IsSolution 0 (fun x => toForm (w x)) ∧
      (wallLine r).toQuaternionBundle.IsCoclosed 0 fun x => toForm (w x) := by
  have hF := (wallLine r).toQuaternionBundle.isConnection_zero
  obtain ⟨w, hw, h1⟩ := Perturbation.exists_isJet_of_sliceMap (by simp) hF _ _
    (QuaternionBundle.isSmooth_selfDualCurvature hF.1).neg hJ.toForm_sliceMap
  have h2 (x) := (deformation_add_eq_iff hw.isSmooth x).1 (by
    have h3 := h1 x
    have h4 : (0 : Perturbation (wallLine r).toQuaternionBundle).toFun = fun _ => 0 := rfl
    simp only [h4, Pi.zero_apply, zero_add, add_zero] at h3
    exact h3)
  have hc := QuaternionBundle.isConnection_toForm (F := (wallLine r).toQuaternionBundle) hw.isSmooth
  exact ⟨w, hw, ⟨hc, fun i x => (add_zero _).trans ((h2 x).2 i)⟩,
    (QuaternionBundle.isCoclosed_iff hF hc).2 fun x => (h2 x).1⟩

/-- **Smooth solutions in the slice** which are orthogonal to the harmonic forms are such
solutions. -/
theorem isWallZero_of_isSolution
    (hw : (wallLine r).toQuaternionBundle.imaginaryForms.IsJet J.1 w)
    (hs : (wallLine r).toQuaternionBundle.IsSolution 0 fun x => toForm (w x))
    (hc : (wallLine r).toQuaternionBundle.IsCoclosed 0 fun x => toForm (w x))
    (h0 : ∀ j : Fin 4, 2 ≤ j → ∫ x, (toForm (w x) j).imI ∂(wallMetric r).volume = 0) :
    IsWallZero h J where
  toForm_sliceMap := by
    have hF := (wallLine r).toQuaternionBundle.isConnection_zero
    filter_upwards [Perturbation.toForm_sliceMap (P := 0) hF ⟨0, fun _ => norm_zero.le⟩
      h.isSliceBound.isEmbedded hw] with x hx
    refine (hx.trans (add_eq_left.2 (sub_self _))).trans ((deformation_add_eq_iff hw.isSmooth x).2
      ⟨(QuaternionBundle.isCoclosed_iff hF hs.isConnection).1 hc x, fun i => ?_⟩)
    exact (add_zero _).symm.trans (hs.selfDualCurvature_add i x)
  integral_eq_zero {j} hj := by
    refine (integral_congr_ae ?_).trans (h0 j hj)
    filter_upwards [hw.fst_ae_eq] with x hx
    exact congrArg (fun a => (toForm a j).imI) hx

end FurtherProofs.InstantonKnot
