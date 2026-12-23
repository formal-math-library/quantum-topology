/-
The frame which consists of the opposite fields.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic

/-!
# The opposite frame

The components of a one-form change their signs if all fields of the frame do.  The components of a
two-form and the volume do not change.

## Main results

* `FurtherProofs.PropertyP.isLocalFrameOn_neg_fun`, `FurtherProofs.PropertyP.IsTwist.neg`: the
  opposite frame.
* `FurtherProofs.PropertyP.curvature_neg_frame`: the curvature.
* `FurtherProofs.PropertyP.frameVolume_neg_frame`: the volume.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι : Type*}
  {e : ι → (x : M) → TangentSpace I x}

/-- A twist for the opposite frame. -/
theorem IsTwist.neg {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} (h : IsTwist e q) :
    IsTwist (fun i y => -e i y) q where
  contMDiff_smul := h.contMDiff_smul
  eq_one_of_smul_eq := h.eq_one_of_smul_eq
  mfderiv_smul g i x := (map_neg _ _).trans (congrArg _ (h.mfderiv_smul g i x))
  norm_eq_one := h.norm_eq_one
  mul := h.mul

/-- Derivatives along the opposite frame. -/
theorem frameDeriv_neg_frame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : ι)
    (f : M → V) (x : M) : frameDeriv (fun i y => -e i y) i f x = -frameDeriv e i f x :=
  map_neg _ _

/-- Covariant derivatives along the opposite frame. -/
theorem covDeriv_neg_frame (A : ι → M → ℍ[ℝ]) (f : M → ℍ[ℝ]) (i : ι) (x : M) :
    covDeriv (fun i y => -e i y) (-A) f i x = -covDeriv e A f i x := by
  simp only [covDeriv, frameDeriv_neg_frame, Pi.neg_apply, Ring.lie_def, neg_mul, mul_neg]
  abel

/-- Gauge transforms in the opposite frame. -/
theorem gaugeTransform_neg_frame (u : M → ℍ[ℝ]) (A : ι → M → ℍ[ℝ]) :
    gaugeTransform (fun i y => -e i y) u (-A) = -gaugeTransform e u A := by
  funext i x
  simp only [gaugeTransform, frameDeriv_neg_frame, Pi.neg_apply, mul_neg, neg_mul, neg_add]

variable [Fintype ι]

/-- The opposite frame as a change of the frame by a constant matrix. -/
theorem sum_neg_one_smul [DecidableEq ι] (e : ι → (x : M) → TangentSpace I x) :
    (fun i x => ∑ j, (-1 : Matrix ι ι ℝ) i j • e j x) = fun i x => -e i x := by
  funext i x
  simp [Matrix.one_apply]

variable [IsManifold I ∞ M]

/-- The opposite of a frame is a frame. -/
theorem isLocalFrameOn_neg_fun (he : IsLocalFrameOn I E ∞ e univ) :
    IsLocalFrameOn I E ∞ (fun i y => -e i y) univ := by
  classical
  rw [← sum_neg_one_smul]
  exact isLocalFrameOn_matrix_smul he (by simp [Matrix.det_neg])

variable (he : IsLocalFrameOn I E ∞ e univ)
  (he' : IsLocalFrameOn I E ∞ (fun i y => -e i y) univ) (A a : ι → M → ℍ[ℝ])

/-- The structure functions of the opposite frame. -/
theorem structureFunction_neg_frame [CompleteSpace E] (i j k : ι) (x : M) :
    structureFunction he' i j k x = -structureFunction he i j k x := by
  classical
  have hA : IsUnit (-1 : Matrix ι ι ℝ).det := by simp [Matrix.det_neg]
  have h : ∀ e' (h : (fun i x => ∑ j, (-1 : Matrix ι ι ℝ) i j • e j x) = e')
      (he' : IsLocalFrameOn I E ∞ e' univ), structureFunction he' i j k x =
        structureFunction (isLocalFrameOn_matrix_smul he hA) i j k x := by
    rintro _ rfl _
    rfl
  have h1 : (-1 : Matrix ι ι ℝ)⁻¹ = -1 := Matrix.inv_eq_left_inv (by simp)
  rw [h _ (sum_neg_one_smul e) he', structureFunction_matrix_smul he hA, h1]
  simp [Matrix.one_apply]

/-- **The curvature** in the opposite frame. -/
theorem curvature_neg_frame [CompleteSpace E] (i j : ι) (x : M) :
    curvature he' (-A) i j x = curvature he A i j x := by
  have h : ∀ i j, frameDeriv (fun i y => -e i y) i (-A j) x = frameDeriv e i (A j) x :=
    fun i j => by
      rw [frameDeriv_neg_frame, frameDeriv, mfderiv_neg]
      exact neg_neg _
  simp only [curvature, extDeriv, h, Pi.neg_apply, structureFunction_neg_frame he he',
    neg_smul_neg, Ring.lie_def, neg_mul_neg]

/-- The covariant exterior derivative in the opposite frame. -/
theorem covExtDeriv_neg_frame [CompleteSpace E] (i j : ι) (x : M) :
    covExtDeriv he' (-A) a i j x = -covExtDeriv he A a i j x := by
  simp only [covExtDeriv, extDeriv, frameDeriv_neg_frame, structureFunction_neg_frame he he',
    Pi.neg_apply, Ring.lie_def, neg_mul, mul_neg, neg_smul, Finset.sum_neg_distrib]
  abel

/-- The covariant divergence in the opposite frame. -/
theorem covDivergence_neg_frame [CompleteSpace E] (x : M) :
    covDivergence he' (-A) a x = -covDivergence he A a x := by
  simp only [covDivergence, frameDivergence, frameDeriv_neg_frame, Pi.neg_apply, Ring.lie_def,
    structureFunction_neg_frame he he', neg_mul, mul_neg, Finset.sum_neg_distrib, neg_smul,
    ← neg_add, ← neg_sub']

include he in
/-- **The volume** of the opposite frame. -/
theorem frameVolume_neg_frame [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] : frameVolume (fun i y => -e i y) = frameVolume e := by
  classical
  have hA : |(-1 : Matrix ι ι ℝ).det| = 1 := by simp [Matrix.det_neg]
  rw [← sum_neg_one_smul, frameVolume_matrix_smul he (by simp [Matrix.det_neg]), hA]
  simp

end FurtherProofs.PropertyP
