/-
Extension of a frame near a point to a frame which grows like the distance.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.DegreeIntegral
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.FieldDerivative
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Extension of frames

On a manifold diffeomorphic to the quaternions a positive frame near zero extends to the whole
manifold, and outside of the unit ball the extension is a constant orthonormal frame times the
distance to zero.  At zero the matrix of the frame is a positive definite matrix times a rotation,
and positive definite matrices form a convex set.

## Main results

* `FurtherProofs.PropertyP.exists_posDef_mul_transpose`: the rotation.
* `FurtherProofs.PropertyP.exists_frame_eq`: the extension.
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- **Polar decomposition**: a matrix of positive determinant is a positive definite matrix times a
rotation. -/
theorem exists_posDef_mul_transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : 0 < A.det) :
    ∃ O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, (A * Oᵀ).PosDef := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 hA.ne'.isUnit
  have h1 : (A * Aᵀ).PosDef := by
    simpa using Matrix.PosDef.mul_conjTranspose_self A (Matrix.vecMul_injective_iff_isUnit.2 hu)
  set P := CFC.sqrt (A * Aᵀ) with hP
  have h2 : P.PosDef := Matrix.isStrictlyPositive_iff_posDef.1 h1.isStrictlyPositive.sqrt
  have h3 : P * P = A * Aᵀ := CFC.sqrt_mul_sqrt_self _ h1.posSemidef.nonneg
  have h4 : Pᵀ = P := by simpa using h2.isHermitian.eq
  have h5 : IsUnit P.det := h2.det_pos.ne'.isUnit
  have h6 : A * (P⁻¹ * A)ᵀ = P := by
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, h4, ← Matrix.mul_assoc, ← h3,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h5, Matrix.mul_one]
  have h7 : P⁻¹ * A * (P⁻¹ * A)ᵀ = 1 := by
    rw [Matrix.mul_assoc, h6, Matrix.nonsing_inv_mul _ h5]
  refine ⟨P⁻¹ * A, Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 h7, ?_⟩, h6.symm ▸ h2⟩
  have h8 := congrArg Matrix.det h7
  have h9 : 0 < (P⁻¹ * A).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (inv_pos.2 h2.det_pos) hA
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h8
  nlinarith

/-- A smooth positive function on the quaternions which is one near zero and the norm outside of the
unit ball. -/
private theorem exists_radius : ∃ ρ : ℍ[ℝ] → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ y, 0 < ρ y) ∧
    (∀ y, ‖y‖ ≤ 1 / 2 → ρ y = 1) ∧ ∀ y, 1 ≤ ‖y‖ → ρ y = ‖y‖ := by
  let φ : ContDiffBump (0 : ℍ[ℝ]) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have h1 (y : ℍ[ℝ]) (hy : ‖y‖ ≤ 1 / 2) : φ y = 1 :=
    φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)
  refine ⟨fun y => φ y + (1 - φ y) * ‖y‖, contDiff_iff_contDiffAt.2 fun y => ?_, fun y => ?_,
    fun y hy => by simp only [h1 y hy]; ring, fun y hy => ?_⟩
  · rcases eq_or_ne y 0 with rfl | hy
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℍ[ℝ]) (one_half_pos (α := ℝ))] with z hz
      rw [h1 z (mem_closedBall_zero_iff.1 hz)]
      ring
    · exact φ.contDiff.contDiffAt.add ((contDiffAt_const.sub φ.contDiff.contDiffAt).mul
        (contDiffAt_norm ℝ hy))
  · show 0 < φ y + (1 - φ y) * ‖y‖
    rcases le_or_gt ‖y‖ (1 / 2) with hy | hy
    · rw [h1 y hy]
      norm_num
    · have h2 := φ.nonneg (x := y)
      have h3 := φ.le_one (x := y)
      nlinarith
  · show φ y + (1 - φ y) * ‖y‖ = ‖y‖
    rw [φ.zero_of_le_dist (by simpa using hy)]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X]

/-- **Extension of a frame**: a positive frame near zero agrees, nearer to zero, with a frame on the
whole manifold which is a constant orthonormal frame times the norm outside of the unit ball. -/
theorem exists_frame_eq (Λ : X ≃ₘ^∞⟮I, 𝓘(ℝ, ℍ[ℝ])⟯ ℍ[ℝ]) {r : ℝ} (hr : 0 < r)
    {e₀ : Fin 4 → (x : X) → TangentSpace I x} (he₀ : IsLocalFrameOn I E ∞ e₀ {x | ‖Λ x‖ < r})
    (hdet : 0 < quaternionBasis.det fun i =>
      (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ (Λ.symm 0) (e₀ i (Λ.symm 0)) : ℍ[ℝ])) :
    ∃ (e : Fin 4 → (x : X) → TangentSpace I x) (s : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ),
      IsLocalFrameOn I E ∞ e univ ∧ 0 < s ∧ s < r ∧ (∀ x, ‖Λ x‖ < s → ∀ i, e i x = e₀ i x) ∧
      O ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ ∧ ∀ x, 1 ≤ ‖Λ x‖ → ∀ i,
        (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ x (e i x) : ℍ[ℝ]) = ‖Λ x‖ • ∑ l, O i l • quaternionBasis l := by
  -- the constant frame
  let c : Fin 4 → (y : ℍ[ℝ]) → TangentSpace 𝓘(ℝ, ℍ[ℝ]) y := fun l _ => quaternionBasis l
  have hc : IsLocalFrameOn 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ] ∞ c univ :=
    ⟨fun _ => quaternionBasis.linearIndependent, fun _ => quaternionBasis.span_eq.ge,
      fun l => (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const).contMDiffOn⟩
  have hb := isLocalFrameOn_pushFrame Λ.symm hc
  set b := pushFrame Λ.symm c
  have hΛb (x : X) (l : Fin 4) : (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ x (b l x) : ℍ[ℝ]) = quaternionBasis l := by
    obtain ⟨y, rfl⟩ : ∃ y, Λ.symm y = x := ⟨Λ x, Λ.symm_apply_apply x⟩
    have h1 : mfderiv 𝓘(ℝ, ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) (Λ ∘ Λ.symm) y = _ :=
      mfderiv_comp y (Λ.contMDiff.mdifferentiable (by simp) _)
        (Λ.symm.contMDiff.mdifferentiable (by simp) _)
    refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ (Λ.symm y)) (pushFrame_apply Λ.symm c l y)).trans
      ((congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L (quaternionBasis l)) h1).symm.trans ?_)
    rw [show ⇑Λ ∘ ⇑Λ.symm = id from funext Λ.apply_symm_apply, mfderiv_id]
    rfl
  -- the matrix of the frame
  let W (x : X) : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i l => quaternionBasis.repr (mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ x (e₀ i x)) l
  have hU : IsOpen {x | ‖Λ x‖ < r} := isOpen_lt Λ.continuous.norm continuous_const
  have hW (x : X) (hx : ‖Λ x‖ < r) (i l : Fin 4) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => W x i l) x :=
    (quaternionBasis.coord l).toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      (contMDiffAt_mfderiv_field isOpen_univ (mem_univ x) Λ.contMDiff.contMDiffOn
        (he₀.contMDiffAt hU hx i))
  have hWe (x : X) (i : Fin 4) : ∑ l, W x i l • b l x = e₀ i x := by
    refine (Λ.mfderivToContinuousLinearEquiv (by simp) x).injective ?_
    show mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ x (∑ l, W x i l • b l x) = mfderiv I 𝓘(ℝ, ℍ[ℝ]) Λ x (e₀ i x)
    rw [map_sum]
    refine (Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
      (congrArg (W x i l • ·) (hΛb x l))).trans ?_
    exact quaternionBasis.sum_repr _
  have hW0 : 0 < (W (Λ.symm 0)).det :=
    hdet.trans_eq ((Basis.det_apply _ _).trans (Matrix.det_transpose _).symm)
  obtain ⟨O, hO, hP⟩ := exists_posDef_mul_transpose hW0
  obtain ⟨ρ, hρ, hρ0, hρ1, hρ'⟩ := exists_radius
  obtain ⟨hO1, hO2⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 hO
  rw [Matrix.mem_orthogonalGroup_iff] at hO1
  -- the segment to the rotation near zero
  have h1 : ∀ᶠ x in 𝓝 (Λ.symm 0), ∀ t ∈ Icc (0 : ℝ) 1, 0 < (t • W x + (1 - t) • O).det := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h2 : (t • (W (Λ.symm 0) * Oᵀ) + (1 - t) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosDef := by
      rcases ht.1.eq_or_lt with rfl | h0
      · simpa using Matrix.PosDef.one
      · exact (hP.smul h0).add_posSemidef (Matrix.PosSemidef.one.smul (sub_nonneg.2 ht.2))
    have h3 : 0 < (t • W (Λ.symm 0) + (1 - t) • O).det := by
      have h4 := h2.det_pos
      rwa [← hO1, ← Matrix.smul_mul, ← Matrix.smul_mul, ← Matrix.add_mul, Matrix.det_mul,
        Matrix.det_transpose, hO2, mul_one] at h4
    have h5 : ContinuousAt (fun z : X × ℝ => z.2 • W z.1 + (1 - z.2) • O) (Λ.symm 0, t) := by
      refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun l => ?_
      have h6 : ContinuousAt (fun z : X × ℝ => W z.1 i l) (Λ.symm 0, t) :=
        ContinuousAt.comp (x := (Λ.symm 0, t)) (f := Prod.fst)
          (hW (Λ.symm 0) (by simpa using hr) i l).continuousAt continuousAt_fst
      exact (continuousAt_snd.fun_mul h6).fun_add
        ((continuousAt_const.fun_sub continuousAt_snd).fun_mul continuousAt_const)
    exact ((continuous_id.matrix_det.continuousAt).comp h5).eventually (lt_mem_nhds h3)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 (Λ.symm.continuous.continuousAt.preimage_mem_nhds h1)
  -- the frame
  obtain ⟨t, ht0, htδ, htr, ht1⟩ : ∃ t, 0 < t ∧ t < δ ∧ t < r ∧ t < 1 / 2 := by
    obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hδ (lt_min hr (one_half_pos (α := ℝ))))
    exact ⟨t, ht0, lt_min_iff.1 ht |>.1, (lt_min_iff.1 (lt_min_iff.1 ht).2).1,
      (lt_min_iff.1 (lt_min_iff.1 ht).2).2⟩
  let χ : ContDiffBump (0 : ℍ[ℝ]) := ⟨t / 2, t, by positivity, by linarith⟩
  have hχ0 (y : ℍ[ℝ]) (hy : t ≤ ‖y‖) : χ y = 0 := χ.zero_of_le_dist (by simpa using hy)
  let G (x : X) : Matrix (Fin 4) (Fin 4) ℝ := χ (Λ x) • W x + ((1 - χ (Λ x)) * ρ (Λ x)) • O
  have hG (i l : Fin 4) : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => G x i l := by
    have h3 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => (1 - χ (Λ x)) * ρ (Λ x) * O i l :=
      (((contDiff_const.sub χ.contDiff).mul hρ).mul contDiff_const).comp_contMDiff Λ.contMDiff
    refine ContMDiff.add (f := fun x => χ (Λ x) * W x i l) (fun x => ?_) h3
    rcases lt_or_ge ‖Λ x‖ r with hx | hx
    · exact (χ.contDiff.comp_contMDiff Λ.contMDiff).contMDiffAt.mul (hW x hx i l)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Λ.continuous.norm.continuousAt.eventually (lt_mem_nhds (htr.trans_le hx))]
        with y hy
      rw [hχ0 _ hy.le, zero_mul]
  have hGdet (x : X) : IsUnit (G x).det := by
    rcases lt_or_ge ‖Λ x‖ t with hx | hx
    · have h3 := h2 (mem_ball_zero_iff.2 (hx.trans htδ)) (χ (Λ x)) ⟨χ.nonneg, χ.le_one⟩
      rw [Λ.symm_apply_apply] at h3
      simpa only [G, hρ1 _ (hx.trans ht1).le, mul_one] using h3.ne'.isUnit
    · simp only [G, hχ0 _ hx, zero_smul, zero_add, sub_zero, one_mul, Matrix.det_smul, hO2, mul_one]
      exact (pow_pos (hρ0 _) _).ne'.isUnit
  refine ⟨fun i x => ∑ l, G x i l • b l x, t / 2, O,
    ⟨fun {x} hx => (isLocalFrameOn_matrix_smul hb (hGdet x)).linearIndependent hx,
      fun {x} hx => (isLocalFrameOn_matrix_smul hb (hGdet x)).generating hx, fun i =>
      ContMDiffOn.sum_section fun l _ => (hG i l).contMDiffOn.smul_section (hb.contMDiffOn l)⟩,
    by positivity, by linarith, fun x hx i => ?_, hO, fun x hx i => ?_⟩
  · have h3 : χ (Λ x) = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hx.le)
    simp only [G, h3, one_smul, sub_self, zero_mul, zero_smul, add_zero]
    exact hWe x i
  · rw [map_sum]
    refine (Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
      (congrArg (G x i l • ·) (hΛb x l))).trans ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h3 : G x i l = ‖Λ x‖ * O i l := by
      simp [G, hχ0 _ (by linarith : t ≤ ‖Λ x‖), hρ' _ hx]
    exact (congrArg (fun a : ℝ => a • (quaternionBasis l : ℍ[ℝ])) h3).trans (mul_smul _ _ _)

end FurtherProofs.PropertyP
