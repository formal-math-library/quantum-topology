/-
Limits of determinants of coordinates in orthonormal bases.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsVolume

/-!
# Limits of densities

The density of the volume of a space of solutions in a parametrisation is the determinant of the
coordinates of the derivatives in an orthonormal basis of the tangent space.  If vectors which span
the tangent spaces have inner products which converge, then so do these determinants.

## Main result

* `FurtherProofs.InstantonKnot.tendsto_abs_det_innerCoordinates`
-/

open Filter Set Module
open scoped Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The determinant of an endomorphism as one of a matrix. -/
private theorem det_eq_det_matrix {k : ℕ}
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    A.det = (Matrix.of fun m n => A (EuclideanSpace.single n 1) m).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin k) ℝ).toBasis]
  rfl

section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ} {f : Fin k → V}

/-- Inner products with vectors in the span of an orthonormal family. -/
private theorem sum_inner_mul_inner_eq (hf : Orthonormal ℝ f) {u : V}
    (hu : u ∈ Submodule.span ℝ (range f)) (v : V) : ∑ n, ⟪f n, u⟫ * ⟪f n, v⟫ = ⟪u, v⟫ := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨j, rfl⟩ := hu
    simp [orthonormal_iff_ite.1 hf]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [inner_add_right, inner_add_left, add_mul, Finset.sum_add_distrib, ha, hb]
  | smul c a _ ha => simp only [inner_smul_right, inner_smul_left, mul_assoc, ← Finset.mul_sum, ha,
      conj_trivial]

/-- Determinants of inner products. -/
private theorem det_inner_eq (hf : Orthonormal ℝ f) {u v : EuclideanSpace ℝ (Fin k) →L[ℝ] V}
    (hu : ∀ w, u w ∈ Submodule.span ℝ (range f)) :
    (Matrix.of fun m n => ⟪u (EuclideanSpace.single m 1), v (EuclideanSpace.single n 1)⟫).det =
      (innerCoordinates f ∘L u).det * (innerCoordinates f ∘L v).det := by
  rw [det_eq_det_matrix, det_eq_det_matrix, ← Matrix.det_transpose (Matrix.of fun m n =>
    (innerCoordinates f ∘L u) _ m), ← Matrix.det_mul]
  congr 1
  ext m n
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Matrix.transpose_apply, ContinuousLinearMap.comp_apply,
    innerCoordinates_apply]
  exact (sum_inner_mul_inner_eq hf (hu _) _).symm

end

/-- **Limits of determinants** of coordinates in orthonormal bases `f i`.  The vectors `u i` are
bases of the same spaces. -/
theorem tendsto_abs_det_innerCoordinates {ι : Type*} {l : Filter ι} {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] {k : ℕ} {f : ∀ i, Fin k → V i}
    {u v : ∀ i, EuclideanSpace ℝ (Fin k) →L[ℝ] V i} (h : ∀ᶠ i in l, Orthonormal ℝ (f i) ∧
      ∀ w, u i w ∈ Submodule.span ℝ (range (f i)))
    (hu : ∀ m n, Tendsto (fun i => ⟪u i (EuclideanSpace.single m 1),
      u i (EuclideanSpace.single n 1)⟫) l (𝓝 (if m = n then 1 else 0)))
    {C : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hv : ∀ m n, Tendsto (fun i => ⟪u i (EuclideanSpace.single m 1),
      v i (EuclideanSpace.single n 1)⟫) l (𝓝 (C (EuclideanSpace.single n 1) m))) :
    Tendsto (fun i => |(innerCoordinates (f i) ∘L v i).det|) l (𝓝 |C.det|) := by
  have h1 {w : ∀ i, EuclideanSpace ℝ (Fin k) →L[ℝ] V i}
      {A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)}
      (hw : ∀ m n, Tendsto (fun i => ⟪u i (EuclideanSpace.single m 1),
        w i (EuclideanSpace.single n 1)⟫) l (𝓝 (A (EuclideanSpace.single n 1) m))) :
      Tendsto (fun i => (innerCoordinates (f i) ∘L u i).det * (innerCoordinates (f i) ∘L w i).det) l
        (𝓝 A.det) := by
    rw [det_eq_det_matrix]
    refine ((Continuous.matrix_det continuous_id).tendsto _ |>.comp (tendsto_pi_nhds.2 fun m =>
      tendsto_pi_nhds.2 fun n => hw m n)).congr' ?_
    filter_upwards [h] with i hi
    exact det_inner_eq hi.1 hi.2
  have h2 := h1 (w := u) (A := .id ℝ _) fun m n => by simpa using hu m n
  have h3 : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).det = 1 := LinearMap.det_id
  rw [h3] at h2
  have h4 := (Real.continuous_sqrt.tendsto _).comp h2
  rw [Real.sqrt_one] at h4
  have h5 := (h1 hv).abs.div h4 one_ne_zero
  rw [div_one] at h5
  refine h5.congr' ?_
  filter_upwards [h2.eventually_ne one_ne_zero] with i hi
  rw [Pi.div_apply, Function.comp_apply, Real.sqrt_mul_self_eq_abs, abs_mul, mul_div_cancel_left₀]
  exact abs_ne_zero.2 (left_ne_zero_of_mul hi)

end FurtherProofs.InstantonKnot
