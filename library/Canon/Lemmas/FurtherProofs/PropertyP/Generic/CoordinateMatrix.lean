/-
Coordinates of a framed manifold whose coordinate fields are given by a matrix in the frame.
-/
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn

/-!
# The matrix of coordinates

A smooth map from `ι → ℝ` to a manifold with a frame `e` carries the coordinate fields to the
combinations of the fields of the frame given by a matrix.  Where this matrix is invertible the map
is a local diffeomorphism, and the volume of the frame on the image of a set is the integral over
the set of the absolute value of the determinant.

## Main results

* `FurtherProofs.PropertyP.contDiffOn_matrix_inv_apply`: inverse matrices are smooth.
* `FurtherProofs.PropertyP.map_inv_row_eq`, `FurtherProofs.PropertyP.bijective_of_matrix`: the
  differential of the coordinates.
* `FurtherProofs.PropertyP.frameVolume_image_eq_lintegral_det`: the volume.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}

/-- The entries of the inverse of a smooth field of invertible matrices are smooth. -/
theorem contDiffOn_matrix_inv_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {A : X → Matrix ι ι ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s)
    (h0 : ∀ x ∈ s, (A x).det ≠ 0) (i j : ι) : ContDiffOn ℝ ∞ (fun x => (A x)⁻¹ i j) s := by
  have hdet : ∀ {B : X → Matrix ι ι ℝ}, (∀ i j, ContDiffOn ℝ ∞ (fun x => B x i j) s) →
      ContDiffOn ℝ ∞ (fun x => (B x).det) s := fun hB => by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hB _ _)
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine ((hdet hA).inv h0).mul (hdet fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffOn_const
  · exact hA k l

section Linear

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {A : Matrix ι ι ℝ} {v : ι → F}
  {D : (ι → ℝ) →ₗ[ℝ] F}

/-- The rows of the inverse matrix go to the vectors in which the matrix describes the map. -/
theorem map_inv_row_eq (hA : A.det ≠ 0) (hD : ∀ i, D (Pi.single i 1) = ∑ j, A i j • v j) (k : ι) :
    D (A⁻¹ k) = v k := by
  rw [pi_eq_sum_univ' (A⁻¹ k)]
  simp only [map_sum, map_smul, hD, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul A hA.isUnit,
    Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- A map given by an invertible matrix in a basis is bijective. -/
theorem bijective_of_matrix (b : Basis ι ℝ F) (hA : A.det ≠ 0)
    (hD : ∀ i, D (Pi.single i 1) = ∑ j, A i j • b j) : Function.Bijective D := by
  have hs : Function.Surjective D := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨A⁻¹ k, map_inv_row_eq hA hD k⟩
  have hdim : finrank ℝ (ι → ℝ) = finrank ℝ F := by
    rw [finrank_eq_card_basis b, finrank_fintype_fun_eq_card]
  have : FiniteDimensional ℝ F := b.finiteDimensional_of_finite
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hs, hs⟩

end Linear

/-- The components in the frame of a vector of the coordinates. -/
theorem coeff_apply_eq_sum [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ) {x : M}
    {D : (ι → ℝ) →L[ℝ] TangentSpace I x} {A : Matrix ι ι ℝ}
    (hD : ∀ i, D (Pi.single i 1) = ∑ j, A i j • e j x) (v : ι → ℝ) (j : ι) :
    he.coeff j x (D v) = ∑ i, v i * A i j := by
  have h : D v = ∑ j, (∑ i, v i * A i j) • e j x := by
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    simp only [map_smul, hD, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  exact (congrArg (he.coeff j x) h).trans (he.coeff_sum_smul (mem_univ _) _ j)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- **The volume of a frame in coordinates** is the integral of the absolute value of the
determinant of the coordinate fields. -/
theorem frameVolume_image_eq_lintegral_det (he : IsLocalFrameOn I E ∞ e univ) {Φ : (ι → ℝ) → M}
    (hΦ : ContMDiff 𝓘(ℝ, ι → ℝ) I ∞ Φ) {O : Set (ι → ℝ)} (hO : IsOpen O) (hinj : InjOn Φ O)
    {A : (ι → ℝ) → Matrix ι ι ℝ} (hA : ∀ y ∈ O, (A y).det ≠ 0)
    (hd : ∀ y ∈ O, ∀ i, mfderiv 𝓘(ℝ, ι → ℝ) I Φ y (Pi.single i 1) = ∑ j, A y i j • e j (Φ y))
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) (hSO : S ⊆ O) :
    frameVolume e (Φ '' S) = ∫⁻ y in S, ENNReal.ofReal |(A y).det| := by
  have := FiniteDimensional.complete ℝ E
  rcases S.eq_empty_or_nonempty with rfl | ⟨y₁, hy₁⟩
  · simp
  let b : Basis ι ℝ E := he.toBasisAt (mem_univ (Φ y₁))
  set T : (ι → ℝ) ≃L[ℝ] E := b.equivFun.symm.toContinuousLinearEquiv
  have hT : MeasurableEmbedding T := T.toHomeomorph.measurableEmbedding
  have hΨ : ContMDiff 𝓘(ℝ, E) I ∞ (Φ ∘ T.symm) := hΦ.comp T.symm.contDiff.contMDiff
  have hchain : ∀ z, ∀ x : E, mfderiv 𝓘(ℝ, E) I (Φ ∘ T.symm) z x =
      mfderiv 𝓘(ℝ, ι → ℝ) I Φ (T.symm z) (T.symm x) := fun z x => by
    rw [mfderiv_comp z (hΦ.mdifferentiableAt (by simp))
      T.symm.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  set e' : ι → (z : E) → TangentSpace 𝓘(ℝ, E) z := fun k z => T ((A (T.symm z))⁻¹ k) with he'
  have hbij : ∀ z, T.symm z ∈ O → Function.Bijective (mfderiv 𝓘(ℝ, E) I (Φ ∘ T.symm) z) :=
    fun z hz => by
      let D : (ι → ℝ) →ₗ[ℝ] TangentSpace I (Φ (T.symm z)) :=
        (mfderiv 𝓘(ℝ, ι → ℝ) I Φ (T.symm z)).toLinearMap
      have h1 := bijective_of_matrix (D := D) (he.toBasisAt (mem_univ (Φ (T.symm z)))) (hA _ hz)
        fun i => by
          simp only [he.toBasisAt_coe]
          exact hd _ hz i
      have h2 : ⇑(mfderiv 𝓘(ℝ, E) I (Φ ∘ T.symm) z) = D ∘ T.symm := funext (hchain z)
      rw [h2]
      exact h1.comp T.symm.bijective
  obtain ⟨P, hPs, -, hP⟩ := exists_partialDiffeomorph_of_injOn (n := ∞) (f := Φ ∘ T.symm)
    (U := T.symm ⁻¹' O) (I := 𝓘(ℝ, E)) (J := I) (fun z hz =>
      isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
        (Filter.Eventually.of_forall fun w => hΨ w) (hbij z hz))
    (fun z hz w hw h => T.symm.injective (hinj hz hw h)) (hO.preimage T.symm.continuous)
  have hj : IsFrameIdentification e' e P.toOpenPartialHomeomorph := by
    refine ⟨P.contMDiffOn_toFun, P.contMDiffOn_invFun, fun z hz k => ?_⟩
    have hz' : T.symm z ∈ O := by
      have h1 : z ∈ P.source := hz
      rwa [hPs] at h1
    change mfderiv 𝓘(ℝ, E) I P z (e' k z) = e k (P z)
    rw [hP]
    refine (hchain z _).trans ?_
    rw [he', T.symm_apply_apply]
    exact map_inv_row_eq (D := (mfderiv 𝓘(ℝ, ι → ℝ) I Φ (T.symm z)).toLinearMap) (hA _ hz')
      (hd _ hz') k
  set μ : Measure E := volume.map T
  have hμ : μ.IsAddHaarMeasure := T.isAddHaarMeasure_map volume
  have hμB : ∀ B : Matrix ι ι ℝ, μ (parallelepiped fun k => T (B k)) = ENNReal.ofReal |B.det| :=
    fun B => by
      have h1 : parallelepiped (fun k => T (B k)) = T '' parallelepiped fun k => B k :=
        (image_parallelepiped (T : (ι → ℝ) →ₗ[ℝ] E) fun k => B k).symm
      rw [h1, hT.map_apply, T.injective.preimage_image, ← addHaarMeasure_eq_volume_pi,
        ← Basis.parallelepiped_basisFun, ← Basis.addHaar_def, Measure.addHaar_parallelepiped,
        Pi.basisFun_det_apply]
      rfl
  have h1 := hj.frameVolume_image (hT.measurableSet_image.2 hS) (s := T '' S) (by
    rintro _ ⟨y, hy, rfl⟩
    change T y ∈ P.source
    rw [hPs]
    simpa using hSO hy)
  have h2 : P.toOpenPartialHomeomorph '' (T '' S) = Φ '' S := by
    change P '' (T '' S) = Φ '' S
    rw [hP, ← image_comp]
    simp [Function.comp_def]
  rw [← h2, h1, frameVolume_vectorSpace μ, withDensity_apply _ (hT.measurableSet_image.2 hS),
    hT.restrict_map, T.injective.preimage_image, hT.lintegral_map]
  refine setLIntegral_congr_fun hS fun y hy => ?_
  refine (congrArg Inv.inv (hμB (A (T.symm (T y)))⁻¹)).trans ?_
  rw [T.symm_apply_apply, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv,
    ENNReal.ofReal_inv_of_pos (abs_pos.2 (hA y (hSO hy))), inv_inv]

end FurtherProofs.PropertyP
