/-
The Pontryagin number of a framing does not see changes of frame with positive leading minors.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.FramingNumber
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Triangular

/-!
# Changes of frame with positive leading minors

A matrix of order three with positive leading minors is the product of a lower and an upper
triangular matrix whose entries are smooth functions of its own.  Triangular changes of frame
leave the Pontryagin number, so a change of frame with positive leading minors leaves it as well.
The changes near one are of this kind.

## Main results

* `FurtherProofs.KuperbergFramed.isFramingNumber_frameMul_of_mem`: the number of the changed
  framing.
* `FurtherProofs.KuperbergFramed.isOpen_positiveMinors`: positive leading minors are an open
  condition.
-/

open Set Filter Module Manifold Manifold3.KKT Matrix
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The endomorphisms of three-space with positive leading minors. -/
def positiveMinors : Set EndThree :=
  {X | 0 < endMatrix X 0 0 ∧
    0 < endMatrix X 0 0 * endMatrix X 1 1 - endMatrix X 0 1 * endMatrix X 1 0 ∧ 0 < X.det}

/-- The determinant is that of the matrix. -/
theorem det_endMatrix (X : EndThree) : (endMatrix X).det = X.det :=
  LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (X : VecThree →ₗ[ℝ] VecThree)

/-- The entries of the identity. -/
theorem one_mem_positiveMinors : (1 : EndThree) ∈ positiveMinors := by
  have h := det_endMatrix 1
  rw [map_one, Matrix.det_one] at h
  simp [positiveMinors, ← h]

/-- An entry depends continuously on the endomorphism. -/
theorem continuous_endMatrix (i j : Fin 3) : Continuous fun X : EndThree => endMatrix X i j := by
  simp only [endMatrix_apply]
  fun_prop

/-- **Positive leading minors are an open condition.** -/
theorem isOpen_positiveMinors : IsOpen positiveMinors := by
  have hdet : Continuous fun X : EndThree => X.det := by
    simp only [← det_endMatrix, Matrix.det_fin_three]
    have := continuous_endMatrix
    fun_prop
  have := continuous_endMatrix
  exact (isOpen_lt continuous_const (this 0 0)).inter
    ((isOpen_lt continuous_const (((this 0 0).mul (this 1 1)).sub
      ((this 0 1).mul (this 1 0)))).inter (isOpen_lt continuous_const hdet))

/-- The lower triangular factor. -/
def lowerEntries (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
    A 1 0 / A 0 0, 1, 0;
    A 2 0 / A 0 0, (A 0 0 * A 2 1 - A 2 0 * A 0 1) / (A 0 0 * A 1 1 - A 0 1 * A 1 0), 1]

/-- The upper triangular factor. -/
def upperEntries (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A 0 0, A 0 1, A 0 2;
    0, (A 0 0 * A 1 1 - A 0 1 * A 1 0) / A 0 0, A 1 2 - A 1 0 * A 0 2 / A 0 0;
    0, 0, A.det / (A 0 0 * A 1 1 - A 0 1 * A 1 0)]

/-- A matrix with nonzero leading minors is the product of its factors. -/
theorem lowerEntries_mul_upperEntries {A : Matrix (Fin 3) (Fin 3) ℝ} (h0 : A 0 0 ≠ 0)
    (h1 : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0) : lowerEntries A * upperEntries A = A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lowerEntries, upperEntries, Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three]
      <;> field_simp <;> ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {τ : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {g : M → EndThree}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A map with smooth entries is smooth. -/
theorem contMDiff_endMatrix_symm {A : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => A x i j) :
    ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ fun x => endMatrix.symm (A x) :=
  (LinearMap.toContinuousLinearMap (endMatrix.symm.toLinearMap ∘ₗ
    (Matrix.ofLinearEquiv ℝ).toLinearMap : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] EndThree)).contMDiff.comp
    (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => hA i j)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The entries of a smooth map are smooth. -/
theorem contMDiff_endMatrix (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g) (i j : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => endMatrix (g x) i j := by
  simp only [endMatrix_apply]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ VecThree (EuclideanSpace.single j (1 : ℝ)))).contMDiff.comp hg

/-- A triangular change of frame leaves the Pontryagin number. -/
theorem isFramingNumber_frameMul_triangular {α : Type*} [LinearOrder α] {b : Fin 3 → α}
    (hb : Function.Injective b) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g)
    (hdet : ∀ x, 0 < (g x).det) (htri : ∀ x, (endMatrix (g x)).BlockTriangular b) {q : ℝ}
    (hq : IsFramingNumber o τ q) : IsFramingNumber o (frameMul τ g) q := by
  have h0 : integral (𝓡 3) o (cubeTraceForm g) = 0 := by
    have h1 : cubeTraceForm g = fun x => (0 : TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) :=
      funext fun x => cubeTraceForm_eq_zero_of_blockTriangular
        (hg.mdifferentiableAt (by simp)) (bijective_of_det_pos (hdet x)) hb htri
    have h2 : ∀ (x : M) (v : Fin 3 → TangentSpace (𝓡 3) x),
        (0 : TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) v = 0 := fun _ _ => rfl
    simp only [h1, Manifold.integral, h2, smul_zero, MeasureTheory.integral_zero, finsum_zero,
      dite_eq_ite, ite_self]
  have h := isFramingNumber_frameMul hg hdet hq
  rwa [h0, mul_zero, sub_zero] at h

/-- **A change of frame with positive leading minors leaves the Pontryagin number.** -/
theorem isFramingNumber_frameMul_of_mem (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g)
    (hm : ∀ x, g x ∈ positiveMinors) {q : ℝ} (hq : IsFramingNumber o τ q) :
    IsFramingNumber o (frameMul τ g) q := by
  have he := contMDiff_endMatrix hg
  have h00 : ∀ x, endMatrix (g x) 0 0 ≠ 0 := fun x => (hm x).1.ne'
  have h11 : ∀ x, endMatrix (g x) 0 0 * endMatrix (g x) 1 1 -
      endMatrix (g x) 0 1 * endMatrix (g x) 1 0 ≠ 0 := fun x => (hm x).2.1.ne'
  have hmin : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => endMatrix (g x) 0 0 * endMatrix (g x) 1 1 -
      endMatrix (g x) 0 1 * endMatrix (g x) 1 0 :=
    ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞
      fun x => endMatrix.symm (lowerEntries (endMatrix (g x))) := by
    refine contMDiff_endMatrix_symm fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact contMDiff_const
    · exact contMDiff_const
    · exact contMDiff_const
    · exact (he 1 0).div₀ (he 0 0) h00
    · exact contMDiff_const
    · exact contMDiff_const
    · exact (he 2 0).div₀ (he 0 0) h00
    · exact (((he 0 0).mul (he 2 1)).sub ((he 2 0).mul (he 0 1))).div₀ hmin h11
    · exact contMDiff_const
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞
      fun x => endMatrix.symm (upperEntries (endMatrix (g x))) := by
    refine contMDiff_endMatrix_symm fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact he 0 0
    · exact he 0 1
    · exact he 0 2
    · exact contMDiff_const
    · exact hmin.div₀ (he 0 0) h00
    · exact (he 1 2).sub (((he 1 0).mul (he 0 2)).div₀ (he 0 0) h00)
    · exact contMDiff_const
    · exact contMDiff_const
    · have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (endMatrix (g x)).det := by
        simp only [Matrix.det_fin_three]
        exact (((((((he 0 0).mul (he 1 1)).mul (he 2 2)).sub (((he 0 0).mul (he 1 2)).mul
          (he 2 1))).sub (((he 0 1).mul (he 1 0)).mul (he 2 2))).add (((he 0 1).mul
          (he 1 2)).mul (he 2 0))).add (((he 0 2).mul (he 1 0)).mul (he 2 1))).sub
          (((he 0 2).mul (he 1 1)).mul (he 2 0))
      exact hd.div₀ hmin h11
  have hdl : ∀ x, 0 < (endMatrix.symm (lowerEntries (endMatrix (g x)))).det := fun x => by
    rw [← det_endMatrix, AlgEquiv.apply_symm_apply]
    simp [lowerEntries, Matrix.det_fin_three]
  have hdu : ∀ x, 0 < (endMatrix.symm (upperEntries (endMatrix (g x)))).det := fun x => by
    have h := hm x
    have h3 := h.2.2
    rw [← det_endMatrix] at h3 ⊢
    have h4 : (upperEntries (endMatrix (g x))).det = (endMatrix (g x)).det := by
      have h5 := congrArg Matrix.det (lowerEntries_mul_upperEntries (h00 x) (h11 x))
      rw [Matrix.det_mul] at h5
      have h6 : (lowerEntries (endMatrix (g x))).det = 1 := by
        simp [lowerEntries, Matrix.det_fin_three]
      rwa [h6, one_mul] at h5
    rw [AlgEquiv.apply_symm_apply]
    exact h4 ▸ h3
  have hlow := isFramingNumber_frameMul_triangular (b := (OrderDual.toDual : Fin 3 → (Fin 3)ᵒᵈ))
    OrderDual.toDual.injective hl hdl (fun x i j hij => by
      rw [AlgEquiv.apply_symm_apply]
      have hij' : i < j := hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij' (by decide)) hq
  have hup := isFramingNumber_frameMul_triangular (b := (id : Fin 3 → Fin 3))
    Function.injective_id hu hdu (fun x i j hij => by
      rw [AlgEquiv.apply_symm_apply]
      have hij' : j < i := hij
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij' (by decide)) hlow
  rw [frameMul_frameMul (fun x => bijective_of_det_pos (hdl x))
    fun x => bijective_of_det_pos (hdu x)] at hup
  have hg' : (fun x => endMatrix.symm (lowerEntries (endMatrix (g x))) *
      endMatrix.symm (upperEntries (endMatrix (g x)))) = g := funext fun x => by
    refine endMatrix.injective ?_
    rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact lowerEntries_mul_upperEntries (h00 x) (h11 x)
  rwa [hg'] at hup

end FurtherProofs.KuperbergFramed

end
