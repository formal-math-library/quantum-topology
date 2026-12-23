/-
Isometries of hyperbolic 3-space are restrictions of linear maps of Minkowski space.
-/
import Canon.Lemmas.Hyperbolic.IsometryClassification
import Canon.Published3.Hyperbolic.HyperboloidModel

/-!
# Isometries and Lorentz transformations

The Minkowski form of the vectors of two points of hyperbolic 3-space is minus the hyperbolic cosine
of their distance. Four points in general position have linearly independent vectors, so an isometry
is the restriction of exactly one linear map, and this map keeps the form.

## Main results

* `Published3.HyperboloidModel.minkowskiForm_ofHalfSpace`: the form and the distance.
* `Published3.HyperboloidModel.exists_lorentz`: the linear extension of an isometry.
* `Published3.HyperboloidModel.eq_of_mulVec_eq`: a matrix is determined by its values on the
  vectors of the points.
-/

noncomputable section

open Complex Matrix Hyperboloid

namespace Published3.HyperboloidModel

/-- The Minkowski form is linear in its first argument. -/
theorem minkowskiForm_smul {n : ℕ} (c : ℝ) (v w : Fin (n + 1) → ℝ) :
    minkowskiForm (c • v) w = c * minkowskiForm v w := by
  simp only [minkowskiForm, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc,
    mul_neg]

/-- The Minkowski form is symmetric. -/
theorem minkowskiForm_comm {n : ℕ} (v w : Fin (n + 1) → ℝ) :
    minkowskiForm v w = minkowskiForm w v := by
  simp only [minkowskiForm, mul_comm]

/-- The Minkowski form is additive in its first argument. -/
theorem minkowskiForm_add {n : ℕ} (u v w : Fin (n + 1) → ℝ) :
    minkowskiForm (u + v) w = minkowskiForm u w + minkowskiForm v w := by
  simp only [minkowskiForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

/-- The Minkowski form of the vectors of two points is minus the hyperbolic cosine of their
distance. -/
theorem minkowskiForm_ofHalfSpace (p q : Hyperbolic.UpperHalfSpace) :
    minkowskiForm (ofHalfSpace p).1 (ofHalfSpace q).1 = -Real.cosh (dist p q) := by
  have hp := p.t_pos
  have hq := q.t_pos
  rw [Hyperbolic.UpperHalfSpace.cosh_dist, minkowskiForm_four]
  simp only [ofHalfSpace, Equiv.coe_fn_mk, cons_val_zero, cons_val_one, cons_val, normSq_apply,
    sub_re, sub_im]
  field_simp
  ring

/-- The distance of two points is determined by the Minkowski form of their vectors. -/
theorem dist_eq_of_minkowskiForm_eq {p q p' q' : Hyperbolic.UpperHalfSpace}
    (h : minkowskiForm (ofHalfSpace p).1 (ofHalfSpace q).1 =
      minkowskiForm (ofHalfSpace p').1 (ofHalfSpace q').1) : dist p q = dist p' q' := by
  rw [minkowskiForm_ofHalfSpace, minkowskiForm_ofHalfSpace, neg_inj] at h
  exact Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg h

/-- The matrix whose columns are the vectors of four points. -/
def columns (p : Fin 4 → Hyperbolic.UpperHalfSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  of fun i j => (ofHalfSpace (p j)).1 i

/-- Four points in general position. -/
def frame : Fin 4 → Hyperbolic.UpperHalfSpace :=
  ![Hyperbolic.refPoint₀, Hyperbolic.refPoint₁, Hyperbolic.refPoint₂, Hyperbolic.refPoint₃]

/-- The vectors of the four points of `frame` are linearly independent. -/
theorem isUnit_det_columns_frame : IsUnit (columns frame).det := by
  rw [columns, frame, det_succ_row_zero, isUnit_iff_ne_zero]
  simp [Fin.sum_univ_succ, ofHalfSpace, det_fin_three, Fin.succAbove]
  norm_num

/-- The matrix of the Minkowski form of `ℝ⁴`. -/
def formMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![-1, 1, 1, 1]

/-- The Minkowski form is not degenerate. -/
theorem isUnit_det_formMatrix : IsUnit formMatrix.det := by
  simp [formMatrix, Fin.prod_univ_four]

/-- The Minkowski form by its matrix. -/
theorem minkowskiForm_eq_dotProduct (v w : Fin 4 → ℝ) :
    minkowskiForm v w = v ⬝ᵥ (formMatrix *ᵥ w) := by
  rw [minkowskiForm_four, formMatrix]
  simp [dotProduct, Fin.sum_univ_four, mulVec_diagonal]
  ring

/-- The Gram matrix of the vectors of the points. -/
theorem transpose_mul_columns (p q : Fin 4 → Hyperbolic.UpperHalfSpace) :
    (columns p)ᵀ * formMatrix * columns q = of fun i j => -Real.cosh (dist (p i) (q j)) := by
  ext i j
  rw [of_apply, ← minkowskiForm_ofHalfSpace, minkowskiForm_eq_dotProduct, Matrix.mul_assoc]
  rfl

/-- A vector is determined by its products with the vectors of four points in general position. -/
theorem eq_of_minkowskiForm_eq {p : Fin 4 → Hyperbolic.UpperHalfSpace}
    (hp : IsUnit (columns p).det) {v w : Fin 4 → ℝ}
    (h : ∀ j, minkowskiForm (ofHalfSpace (p j)).1 v = minkowskiForm (ofHalfSpace (p j)).1 w) :
    v = w := by
  have h1 : ((columns p)ᵀ * formMatrix) *ᵥ v = ((columns p)ᵀ * formMatrix) *ᵥ w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    ext j
    have := h j
    rwa [minkowskiForm_eq_dotProduct, minkowskiForm_eq_dotProduct] at this
  refine mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 ?_) h1
  rw [det_mul, det_transpose]
  exact hp.mul isUnit_det_formMatrix

/-- A matrix is determined by its values on the vectors of the points. -/
theorem eq_of_mulVec_eq {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ p, A *ᵥ (ofHalfSpace p).1 = B *ᵥ (ofHalfSpace p).1) : A = B :=
  mul_left_injective_of_inv _ _ (mul_nonsing_inv _ isUnit_det_columns_frame) (by
    ext i j
    exact congrFun (h (frame j)) i)

/-- Every isometry of hyperbolic 3-space is the restriction of a Lorentz transformation. -/
theorem exists_lorentz (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :
    ∃ A : lorentzGroup 3, ∀ p, A.1.1 *ᵥ (ofHalfSpace p).1 = (ofHalfSpace (f p)).1 := by
  set V := columns frame
  set W := columns (f ∘ frame)
  have hV : IsUnit V.det := isUnit_det_columns_frame
  have hG : Wᵀ * formMatrix * W = Vᵀ * formMatrix * V := by
    rw [transpose_mul_columns, transpose_mul_columns]
    simp [f.dist_eq]
  have hW : IsUnit W.det := by
    have h := congrArg det hG
    simp only [det_mul, det_transpose] at h
    refine isUnit_of_mul_isUnit_right (x := W.det * formMatrix.det) ?_
    rw [h]
    exact (hV.mul isUnit_det_formMatrix).mul hV
  obtain ⟨A, hAV, hA⟩ : ∃ A, A * V = W ∧ Aᵀ * formMatrix * A = formMatrix := by
    refine ⟨W * V⁻¹, by rw [Matrix.mul_assoc, nonsing_inv_mul _ hV, Matrix.mul_one], ?_⟩
    have h1 : (V⁻¹)ᵀ * Vᵀ = 1 := by rw [← transpose_mul, mul_nonsing_inv _ hV, transpose_one]
    calc (W * V⁻¹)ᵀ * formMatrix * (W * V⁻¹) = (V⁻¹)ᵀ * (Wᵀ * formMatrix * W) * V⁻¹ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = ((V⁻¹)ᵀ * Vᵀ) * formMatrix * (V * V⁻¹) := by rw [hG]; simp only [Matrix.mul_assoc]
      _ = formMatrix := by rw [h1, mul_nonsing_inv _ hV, Matrix.one_mul, Matrix.mul_one]
  have hdet : IsUnit A.det := by
    rw [← hAV, det_mul] at hW
    exact isUnit_of_mul_isUnit_left hW
  have hform : ∀ v w, minkowskiForm (A *ᵥ v) (A *ᵥ w) = minkowskiForm v w := fun v w => by
    rw [minkowskiForm_eq_dotProduct, minkowskiForm_eq_dotProduct, ← vecMul_transpose,
      ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hA]
  have hframe : ∀ j, A *ᵥ (ofHalfSpace (frame j)).1 = (ofHalfSpace (f (frame j))).1 := fun j => by
    ext i
    exact congrFun (congrFun hAV i) j
  have hp : ∀ p, A *ᵥ (ofHalfSpace p).1 = (ofHalfSpace (f p)).1 := fun p =>
    eq_of_minkowskiForm_eq (p := f ∘ frame) hW fun j => by
      rw [Function.comp_apply, ← hframe, hform, hframe, minkowskiForm_ofHalfSpace,
        minkowskiForm_ofHalfSpace, f.dist_eq]
  refine ⟨⟨GeneralLinearGroup.mk'' A hdet, hform, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩, hp⟩
  · obtain ⟨q, hq⟩ := ofHalfSpace.surjective ⟨_, hx⟩
    have h := hp (f.symm q)
    rw [f.apply_symm_apply, hq] at h
    exact mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 hdet) h ▸ (ofHalfSpace _).2
  · obtain ⟨q, hq⟩ := ofHalfSpace.surjective ⟨_, hx⟩
    have h := hp q
    rw [hq] at h
    exact h.symm ▸ (ofHalfSpace _).2

end Published3.HyperboloidModel
