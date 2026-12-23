/-
Two Riemannian metrics with one orientation: positive matrices and rotations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gram
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces

/-!
# Polar decomposition of frames

Let a manifold carry two Riemannian metrics which define the same orientation.  Then the frames of
the second one are those of the first one, changed by a positive definite matrix and then by a
rotation.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsPositive.exists_posDef`: the two matrices.
* `FurtherProofs.InstantonKnot.MetricFrame.volume_eq_of_rotation`: rotations do not change the
  volume.
-/

open scoped Manifold ContDiff Matrix MatrixOrder
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

/-- The orthogonal part of a matrix with positive determinant. -/
private theorem mul_inv_sqrt_mem {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : 0 < B.det) :
    (Bᵀ * B).PosDef ∧
      B * (CFC.sqrt (Bᵀ * B))⁻¹ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have hP : (Bᵀ * B).PosDef := by
    simpa using Matrix.PosDef.conjTranspose_mul_self B
      (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hB.ne'.isUnit))
  refine ⟨hP, ?_⟩
  set G := CFC.sqrt (Bᵀ * B)
  have hG : G.PosDef := posDef_sqrt hP
  have hu : IsUnit G.det := hG.det_pos.ne'.isUnit
  have hGT : Gᵀ = G := by simpa using hG.isHermitian.eq
  have h : (B * G⁻¹)ᵀ * (B * G⁻¹) = 1 := by
    calc (B * G⁻¹)ᵀ * (B * G⁻¹) = G⁻¹ * (Bᵀ * B) * G⁻¹ := by
          rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hGT]
          simp only [Matrix.mul_assoc]
      _ = G⁻¹ * (G * G) * G⁻¹ := by rw [CFC.sqrt_mul_sqrt_self _ hP.posSemidef.nonneg]
      _ = 1 := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul, Matrix.mul_nonsing_inv _ hu]
  refine Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).2 h, ?_⟩
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  refine (mul_self_eq_one_iff.1 h1).resolve_right fun h2 => ?_
  have h3 : 0 < (B * G⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos hB (inv_pos.2 hG.det_pos)
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T T' : MetricFrame I M n}

/-- **Rotations of the frames do not change the volume.** -/
theorem volume_eq_of_rotation [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {R : M → Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, StronglyMeasurable fun x => R x i j)
    (h : ∀ i x, T'.frame i x = ∑ l, R x i l • T.frame l x) : T'.volume = T.volume := by
  cases isEmpty_or_nonempty M with
  | inl h0 => exact Subsingleton.elim _ _
  | inr h0 =>
    obtain ⟨x⟩ := h0
    have hm' (i j : Fin n) : Measurable[borel M] fun x => R x i j := by
      have := (hm i j).measurable
      rwa [BorelSpace.measurable_eq (α := M)] at this
    set T₁ := T.regauge R hR hm'
    have h1 : T'.frame = T₁.frame := funext fun i => funext fun x => h i x
    have h2 : T₁.gauge (T.index x) = T.gauge (T.index x) := by
      funext i y
      show ∑ j, (T.turn (T.index x) y * (R y)ᵀ) i j • ∑ l, R y j l • T.frame l y = _
      rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (hR y), mul_one]
      rfl
    calc T'.volume = T₁.volume := congrArg frameVolume h1
      _ = frameVolume (T₁.gauge (T.index x)) := (T₁.frameVolume_gauge _).symm
      _ = T.volume := by rw [h2, frameVolume_gauge]

/-- **The frames of two metrics** with the same orientation. -/
theorem IsPositive.exists_posDef (h : T'.IsPositive T (.refl M)) :
    ∃ (G : T.Stretch) (R : M → Matrix (Fin n) (Fin n) ℝ), (∀ x, (G.toFun x).PosDef) ∧
      (∀ x, R x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) ∧
      (∀ i j, StronglyMeasurable fun x => R x i j) ∧
      ∀ i x, T'.frame i x = ∑ l, (R x * G.toFun x) i l • T.frame l x := by
  obtain ⟨B, -, hB⟩ := exists_isIsometry_stretch h (φ := fun _ => 1) contMDiff_const
    (fun _ => zero_le_one) (fun _ => le_rfl) (subset_univ _)
  obtain ⟨S, hS, hSm, hS', -⟩ := (hB isOpen_univ fun _ _ => rfl).exists_regauge
  have hd (x : M) := mul_inv_sqrt_mem (B.det_pos x)
  let G : T.Stretch := .ofGram T (fun x => (B.toFun x)ᵀ * B.toFun x) (fun x => (hd x).1)
    fun k i j => by
      have h1 (x : M) : T.turn k x * ((B.toFun x)ᵀ * B.toFun x) * (T.turn k x)ᵀ =
          (B.turned k x)ᵀ * B.turned k x := by
        calc _ = T.turn k x * (B.toFun x)ᵀ * ((T.turn k x)ᵀ * T.turn k x) * B.toFun x *
              (T.turn k x)ᵀ := by
              rw [transpose_mul_of_mem (T.turn_mem k x), mul_one]
              simp only [Matrix.mul_assoc]
          _ = _ := by
              simp only [Stretch.turned, Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.mul_assoc]
      exact (contMDiffOn_finsetSum (t := Finset.univ) fun l _ => (B.contMDiffOn_turned k l i).mul
        (B.contMDiffOn_turned k l j)).congr fun x _ => congrFun (congrFun (h1 x) i) j
  have hG (x : M) : G.toFun x = CFC.sqrt ((B.toFun x)ᵀ * B.toFun x) := rfl
  have hp (x : M) : (G.toFun x).PosDef := posDef_sqrt (hd x).1
  refine ⟨G, fun x => S x * (B.toFun x * (G.toFun x)⁻¹), hp, fun x => mul_mem (hS x) (hd x).2,
    fun i j => ?_, fun i x => ?_⟩
  · have h1 (i j) : StronglyMeasurable fun x => S x i j := by
      have h2 := hSm i j
      rw [← BorelSpace.measurable_eq (α := M)] at h2
      exact h2.stronglyMeasurable
    simp only [Matrix.mul_apply]
    exact Finset.stronglyMeasurable_fun_sum _ fun l _ => (h1 i l).mul
      (Finset.stronglyMeasurable_fun_sum _ fun m _ => (B.stronglyMeasurable_apply l m).mul
        (G.inv.stronglyMeasurable_apply m j))
  · have h1 := hS'.mfderiv_frame i x ⟨mem_univ x, mem_univ x⟩
    have h2 : mfderiv I I ((OpenPartialHomeomorph.refl M).restrOpen univ isOpen_univ) x =
        ContinuousLinearMap.id ℝ (TangentSpace I x) := mfderiv_id
    rw [h2] at h1
    refine h1.trans ?_
    show ∑ l, S x i l • ∑ j, B.toFun x l j • T.frame j x = _
    rw [← sum_mul_smul]
    have h3 : S x * (B.toFun x * (G.toFun x)⁻¹) * G.toFun x = S x * B.toFun x := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit,
        mul_one]
    rw [h3]

end FurtherProofs.InstantonKnot.MetricFrame
