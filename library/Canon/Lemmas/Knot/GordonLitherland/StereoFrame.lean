/-
The moving frame of the inverse stereographic projection.
-/
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere

/-!
# The frame of the inverse stereographic projection

The differential of `stereoInv` at `x` multiplies inner products by `λ(x)²`, with
`λ(x) = 2 / (‖x‖² + 1)`, and is orthogonal to the position vector.  The images of the standard
basis followed by the position vector form a frame of `ℝ⁴` with negative determinant.

## Main definitions

* `Knot.stereoLam`: the conformal factor.

## Main results

* `Knot.inner_fderiv_stereoInv_eq_stereoLam`: conformality in terms of the factor.
* `Knot.det_stereoFrame_neg`: the orientation of the frame.
-/

open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace Knot

/-- The conformal factor `2 / (‖x‖² + 1)` of the inverse stereographic projection. -/
def stereoLam (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 2 / (‖x‖ ^ 2 + 1)

/-- The conformal factor is positive. -/
theorem stereoLam_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < stereoLam x := by
  unfold stereoLam
  positivity

/-- The conformal factor is smooth. -/
theorem contDiff_stereoLam : ContDiff ℝ ∞ stereoLam :=
  contDiff_const.div ((contDiff_norm_sq ℝ).add contDiff_const) fun x => by positivity

/-- The differential of the inverse stereographic projection multiplies inner products by the
square of the conformal factor. -/
theorem inner_fderiv_stereoInv_eq_stereoLam (x u w : EuclideanSpace ℝ (Fin 3)) :
    ⟪fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x u,
        fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x w⟫_ℝ =
      stereoLam x ^ 2 * ⟪u, w⟫_ℝ := by
  rw [inner_fderiv_stereoInv, stereoLam, div_pow]
  norm_num

/-- The position vector has length one. -/
theorem inner_stereoInv_self (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪(stereoInv x : EuclideanSpace ℝ (Fin 4)), (stereoInv x : EuclideanSpace ℝ (Fin 4))⟫_ℝ =
      1 := by
  simp

/-- The frame made of the partial derivatives of the inverse stereographic projection and the
position vector. -/
def stereoFrame (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    (fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x
      (EuclideanSpace.single 0 1)).ofLp,
    (fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x
      (EuclideanSpace.single 1 1)).ofLp,
    (fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x
      (EuclideanSpace.single 2 1)).ofLp,
    (stereoInv x : EuclideanSpace ℝ (Fin 4)).ofLp]

/-- The frame of the inverse stereographic projection has negative determinant. -/
theorem det_stereoFrame_neg (x : EuclideanSpace ℝ (Fin 3)) : (stereoFrame x).det < 0 := by
  have hne : ∀ y, (stereoFrame y).det ≠ 0 := fun y => by
    have h : (stereoFrame y * (stereoFrame y).transpose).det = stereoLam y ^ 6 := by
      have hM : stereoFrame y * (stereoFrame y).transpose = Matrix.diagonal
          ![stereoLam y ^ 2, stereoLam y ^ 2, stereoLam y ^ 2, 1] := by
        have hin : ∀ a b : EuclideanSpace ℝ (Fin 4),
            a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 = ⟪a, b⟫_ℝ := fun a b => by
          simp [PiLp.inner_apply, Fin.sum_univ_four]
          ring
        have hJs : ∀ u, ⟪fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) y u,
            (stereoInv y : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0 := fun u =>
          (real_inner_comm _ _).trans (inner_stereoInv_fderiv y u)
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_four]
        fin_cases i <;> fin_cases j <;>
          simp only [stereoFrame, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hin] <;>
          simp [inner_fderiv_stereoInv_eq_stereoLam, inner_stereoInv_self, inner_stereoInv_fderiv,
            hJs,
            EuclideanSpace.inner_single_left, -inner_self_eq_norm_sq_to_K]
      rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
      simp
      ring
    intro h0
    rw [Matrix.det_mul, h0, zero_mul] at h
    exact (pow_pos (stereoLam_pos y) 6).ne h
  have hcont : Continuous fun y => (stereoFrame y).det := by
    refine Continuous.matrix_det (continuous_pi fun i => ?_)
    have hJ := contDiff_coe_stereoInv.continuous_fderiv (by simp)
    have hl : Continuous fun v : EuclideanSpace ℝ (Fin 4) => v.ofLp :=
      PiLp.continuous_ofLp 2 fun _ : Fin 4 => ℝ
    fin_cases i
    · exact hl.comp (hJ.clm_apply continuous_const)
    · exact hl.comp (hJ.clm_apply continuous_const)
    · exact hl.comp (hJ.clm_apply continuous_const)
    · exact hl.comp contDiff_coe_stereoInv.continuous
  have h0 : (stereoFrame 0).det < 0 := by
    simp [stereoFrame, fderiv_coe_stereoInv_zero_single, stereoInv_zero,
      Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  by_contra hx
  obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨0, h0.le⟩ ⟨x, not_lt.1 hx⟩
  exact hne y hy

/-- A vector orthogonal to the frame is zero. -/
theorem eq_zero_of_forall_inner_stereoFrame (x : EuclideanSpace ℝ (Fin 3))
    {d : EuclideanSpace ℝ (Fin 4)} (h1 : ⟪(stereoInv x : EuclideanSpace ℝ (Fin 4)), d⟫_ℝ = 0)
    (h2 : ∀ u, ⟪fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x u, d⟫_ℝ = 0) :
    d = 0 := by
  have h : (stereoFrame x).mulVec d.ofLp = 0 := by
    have h2' : ∀ j : Fin 3, _ := fun j => h2 (EuclideanSpace.single j 1)
    simp only [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial] at h1 h2'
    funext i
    fin_cases i
    · simpa [stereoFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm] using h2' 0
    · simpa [stereoFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm] using h2' 1
    · simpa [stereoFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm] using h2' 2
    · simpa [stereoFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm] using h1
  have := Matrix.eq_zero_of_mulVec_eq_zero (det_stereoFrame_neg x).ne h
  ext i
  exact congrFun this i

end Knot
