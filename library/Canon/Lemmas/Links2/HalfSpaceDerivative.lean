/-
Derivatives, in coordinates, of functions on hyperbolic 3-space.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Hyperbolic.MoebiusDerivative

/-!
# Derivatives of functions on hyperbolic 3-space

A function `u` on hyperbolic 3-space is extended by zero to `ℂ × ℝ`, and the derivative of the
extension is taken at the points of the half-space.

* `Published2.HalfSpaceDerivative.exists_volume_pos`: sets of finite and positive volume.
* `Published2.HalfSpaceDerivative.fderiv_extend`: the derivative of a function given by a formula in
  the coordinates.
* `Published2.HalfSpaceDerivative.fderiv_extend_comp`: the chain rule for an isometry.
* `Published2.HalfSpaceDerivative.sum_comp`, `Published2.HalfSpaceDerivative.sum_inner_comp`: the
  trace of a bilinear form and the inner product of two differentials, for the hyperbolic metric,
  are not changed by an isometry.
-/

noncomputable section

namespace Published2.HalfSpaceDerivative

open Filter Hyperbolic MeasureTheory Topology UpperHalfSpace
open scoped RealInnerProductSpace

/-- An open set of heights contains the heights of a set of finite and positive volume. -/
theorem exists_volume_pos {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : 0 < t) (htU : t ∈ U) :
    ∃ S : Set UpperHalfSpace, MeasurableSet S ∧ (∀ p ∈ S, p.t ∈ U) ∧
      0 < volume S ∧ volume S < ⊤ := by
  have h1 : IsOpen {p : UpperHalfSpace | p.t ∈ U} :=
    hU.preimage (continuous_snd.comp continuous_coords)
  obtain ⟨S, hS, hSU, h0, h⟩ := Measure.exists_subset_measure_lt_top h1.measurableSet
    (h1.measure_pos volume ⟨UpperHalfSpace.mk 0 t ht, htU⟩)
  exact ⟨S, hS, hSU, h0, h⟩

variable {E : Type*} [NormedAddCommGroup E]

/-- The extension by zero takes the value of the function at the coordinates of a point. -/
theorem extend_apply (u : UpperHalfSpace → E) (p : UpperHalfSpace) :
    Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) u 0 (p.z, p.t) = u p :=
  isOpenEmbedding_coords.injective.extend_apply u 0 p

/-- Near the coordinates of a point the extension by zero is the given formula. -/
theorem extend_eventuallyEq (U : ℂ × ℝ → E) (p : UpperHalfSpace) :
    Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) (fun q => U (q.z, q.t)) 0
      =ᶠ[𝓝 (p.z, p.t)]
      U := by
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
    (show (0 : ℝ) < (p.z, p.t).2 from p.t_pos)] with y hy
  exact extend_apply (fun q => U (q.z, q.t)) (UpperHalfSpace.mk y.1 y.2 hy)

variable [NormedSpace ℝ E]

/-- The derivative of a function that is given by a formula in the coordinates. -/
theorem fderiv_extend (U : ℂ × ℝ → E) (p : UpperHalfSpace) :
    fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) (fun q => U (q.z, q.t)) 0)
      (p.z, p.t) = fderiv ℝ U (p.z, p.t) :=
  (extend_eventuallyEq U p).fderiv_eq

/-- The chain rule for an isometry. -/
theorem fderiv_extend_comp (u : UpperHalfSpace → E) (f : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (p : UpperHalfSpace) :
    fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) (u ∘ f) 0) (p.z, p.t) =
      (fderiv ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) u 0)
        ((f p).z, (f p).t)).comp
        (fderiv ℝ (coordinateMap f) (p.z, p.t)) := by
  have h (u : UpperHalfSpace → E) (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
      Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) (u ∘ f) 0 =ᶠ[𝓝 (p.z, p.t)]
        Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) u 0 ∘ coordinateMap f := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show (0 : ℝ) < (p.z, p.t).2 from p.t_pos)] with y hy
    have h1 := extend_apply (u ∘ f) (UpperHalfSpace.mk y.1 y.2 hy)
    have h2 := extend_apply u (f (UpperHalfSpace.mk y.1 y.2 hy))
    rw [Function.comp_apply, coordinateMap, dif_pos hy]
    exact h1.trans h2.symm
  have hd (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
      DifferentiableAt ℝ (coordinateMap f) (p.z, p.t) := differentiableAt_coordinateMap f p
  have hc (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
      coordinateMap f (p.z, p.t) = ((f p).z, (f p).t) := coordinateMap_coords f p
  by_cases hu : DifferentiableAt ℝ (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) u 0)
      ((f p).z, (f p).t)
  · rw [(h u f p).fderiv_eq, ← hc f p]
    exact fderiv_comp _ (by rwa [hc]) (hd f p)
  · have h3 : ¬ DifferentiableAt ℝ
        (Function.extend (fun q : UpperHalfSpace => (q.z, q.t)) (u ∘ f) 0) (p.z, p.t) := by
      intro h4
      refine hu ?_
      have h5 := h (u ∘ f) f.symm (f p)
      have h6 : (u ∘ f) ∘ f.symm = u := funext fun q => congrArg u (f.apply_symm_apply q)
      rw [h6] at h5
      refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.comp _ ?_ (hd f.symm (f p)))
        h5
      rwa [hc, f.symm_apply_apply]
    rw [fderiv_zero_of_not_differentiableAt h3, fderiv_zero_of_not_differentiableAt hu,
      ContinuousLinearMap.zero_comp]

/-- The three vectors of the standard basis of `ℂ × ℝ`. -/
def basis : Fin 3 → ℂ × ℝ :=
  ![(1, 0), (Complex.I, 0), (0, 1)]

/-- The three coordinates of `ℂ × ℝ`. -/
def coordinate (x : ℂ × ℝ) : Fin 3 → ℝ :=
  ![x.1.re, x.1.im, x.2]

/-- A vector is the combination of the standard basis with its coordinates. -/
theorem sum_coordinate (x : ℂ × ℝ) : ∑ i, coordinate x i • basis i = x := by
  rw [Fin.sum_univ_three]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [coordinate, basis]

/-- The Euclidean inner product in coordinates. -/
theorem sum_coordinate_mul (x y : ℂ × ℝ) :
    ∑ i, coordinate x i * coordinate y i = (x.1 * (starRingEnd ℂ) y.1).re + x.2 * y.2 := by
  rw [Fin.sum_univ_three]
  simp [coordinate, Complex.mul_re]

/-- The coordinates of the standard basis. -/
theorem coordinate_basis (i j : Fin 3) : coordinate (basis i) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coordinate, basis]

/-- The trace of a bilinear form, for the hyperbolic metric, is not changed by the differential of
an isometry. -/
theorem sum_comp (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace)
    (b : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ →ₗ[ℝ] ℝ) :
    p.t ^ 2 * ∑ i, b (fderiv ℝ (coordinateMap f) (p.z, p.t) (basis i))
        (fderiv ℝ (coordinateMap f) (p.z, p.t) (basis i)) =
      (f p).t ^ 2 * ∑ i, b (basis i) (basis i) := by
  set A := fderiv ℝ (coordinateMap f) (p.z, p.t)
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => p.t / (f p).t * coordinate (A (basis i)) j
  have hp := p.t_pos.ne'
  have hf := (f p).t_pos.ne'
  have h1 : M * M.transpose = 1 := by
    ext i j
    have h : ((A (basis i)).1 * (starRingEnd ℂ) (A (basis j)).1).re * p.t ^ 2 +
        (A (basis i)).2 * (A (basis j)).2 * p.t ^ 2 =
          (((basis i).1 * (starRingEnd ℂ) (basis j).1).re + (basis i).2 * (basis j).2) *
            (f p).t ^ 2 := by
      rw [← add_mul]
      exact inner_fderiv_coordinateMap f p (basis i) (basis j)
    rw [← add_mul, ← sum_coordinate_mul, ← sum_coordinate_mul] at h
    have h3 : ∑ k, coordinate (basis i) k * coordinate (basis j) k = if i = j then 1 else 0 := by
      simp [coordinate_basis]
    rw [h3] at h
    have h4 : (M * M.transpose) i j = (p.t / (f p).t) ^ 2 *
        ∑ k, coordinate (A (basis i)) k * coordinate (A (basis j)) k := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      change p.t / (f p).t * coordinate (A (basis i)) k *
        (p.t / (f p).t * coordinate (A (basis j)) k) = _
      ring
    rw [h4, div_pow, div_mul_eq_mul_div, mul_comm, h, mul_div_assoc, div_self (pow_ne_zero 2 hf),
      mul_one,
      Matrix.one_apply]
  have h2 : M.transpose * M = 1 := mul_eq_one_comm.1 h1
  have h5 (i : Fin 3) : p.t ^ 2 * b (A (basis i)) (A (basis i)) =
      ∑ j, ∑ k, (f p).t ^ 2 * (M i j * M i k * b (basis j) (basis k)) := by
    rw [← sum_coordinate (A (basis i)), LinearMap.map_sum₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    change _ = (f p).t ^ 2 * (p.t / (f p).t * coordinate (A (basis i)) j *
      (p.t / (f p).t * coordinate (A (basis i)) k) * _)
    field_simp
  rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have h6 (k : Fin 3) : ∑ i, (f p).t ^ 2 * (M i j * M i k * b (basis j) (basis k)) =
      (f p).t ^ 2 * ((if j = k then 1 else 0) * b (basis j) (basis k)) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Matrix.one_apply, ← h2, Matrix.mul_apply]
    rfl
  rw [Finset.sum_congr rfl fun k _ => h6 k]
  simp

/-- The inner product of two linear maps, for the hyperbolic metric, is not changed by the
differential of an isometry. -/
theorem sum_inner_comp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) (L L' : ℂ × ℝ →L[ℝ] F) :
    p.t ^ 2 * ∑ i, ⟪L (fderiv ℝ (coordinateMap f) (p.z, p.t) (basis i)),
        L' (fderiv ℝ (coordinateMap f) (p.z, p.t) (basis i))⟫ =
      (f p).t ^ 2 * ∑ i, ⟪L (basis i), L' (basis i)⟫ :=
  sum_comp f p ((innerₗ F).compl₁₂ L.toLinearMap L'.toLinearMap)

end Published2.HalfSpaceDerivative

end
