/-
Elementary properties of the points of hyperbolic space of Hermitian matrices.
-/
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Canon.Lemmas.Links3.Hyperbolic.PosDefFinTwo
import Canon.Published2.HermitianModel

/-!
# The points of Hermitian matrices

The point of a positive definite Hermitian matrix determines the matrix up to a positive factor, it
depends continuously on it, and congruent matrices have congruent points.
-/

noncomputable section

open Hyperbolic Matrix Published2.HermitianModel

open scoped ComplexOrder MatrixGroups

namespace Published3.HermitianPoint

variable {M : Matrix (Fin 2) (Fin 2) ℂ}

/-- The matrix `t⁻¹ (|z|² + t², z; conj z, 1)` of the point `(z, t)` of a matrix is proportional to
that matrix. -/
theorem herm_ofHermitian (hM : M.PosDef) :
    HalfSpaceAux.herm (ofHermitian M hM).z (ofHermitian M hM).t = (√M.det.re)⁻¹ • M := by
  have hd := (Complex.lt_def.1 hM.det_pos).1
  have h1 := Complex.lt_def.1 (hM.diag_pos (i := 1))
  have e0 : M 0 0 = ((M 0 0).re : ℂ) :=
    Complex.ext rfl (Complex.lt_def.1 (hM.diag_pos (i := 0))).2.symm
  have e1 : M 1 1 = ((M 1 1).re : ℂ) := Complex.ext rfl h1.2.symm
  have e2 : M 1 0 = (starRingEnd ℂ) (M 0 1) := (hM.isHermitian.apply 1 0).symm
  have hdet : M.det.re = (M 0 0).re * (M 1 1).re - Complex.normSq (M 0 1) := by
    rw [det_fin_two, e0, e1, e2, Complex.mul_conj]
    norm_cast
  have hq := Real.sq_sqrt hd.le
  have hs : (√M.det.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hd).ne'
  have h1r : (M 1 1).re ≠ 0 := h1.1.ne'
  have h1' : ((M 1 1).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1r
  have hz : (ofHermitian M hM).z = M 0 1 / (M 1 1).re := by rw [← e1]; rfl
  have ht : (ofHermitian M hM).t = √M.det.re / (M 1 1).re := rfl
  rw [hz, ht]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [HalfSpaceAux.herm, Matrix.smul_apply, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Complex.real_smul, map_div₀,
      Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_inv]
  · rw [e0, Complex.normSq_ofReal]
    norm_cast
    rw [div_pow, hq, hdet, ← sq, ← add_div, add_sub_cancel]
    field_simp
  · field_simp
  · rw [e2]; field_simp
  · rw [e1]; field_simp; simp

/-- The matrix of a point is positive definite. -/
theorem posDef_herm (p : UpperHalfSpace) : (HalfSpaceAux.herm p.z p.t).PosDef := by
  have e : HalfSpaceAux.herm p.z p.t =
      !![(((Complex.normSq p.z + p.t ^ 2) / p.t : ℝ) : ℂ), p.z / p.t;
        (starRingEnd ℂ) (p.z / p.t), (1 / p.t : ℝ)] := by
    simp [HalfSpaceAux.herm]
  rw [e]
  refine posDef_of_pos (one_div_pos.2 p.t_pos) ?_
  rw [Complex.normSq_div, Complex.normSq_ofReal]
  have := p.t_pos
  field_simp
  nlinarith

/-- The matrix of a point has determinant one. -/
theorem det_herm (p : UpperHalfSpace) : (HalfSpaceAux.herm p.z p.t).det = 1 := by
  have ht : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
  rw [HalfSpaceAux.herm, det_fin_two_of, div_mul_div_comm, div_mul_div_comm, Complex.mul_conj]
  push_cast
  field_simp
  ring

/-- The positive multiples of the matrix of a point have this point. -/
theorem ofHermitian_smul_herm (p : UpperHalfSpace) {c : ℝ} (hc : 0 < c)
    (h : (c • HalfSpaceAux.herm p.z p.t).PosDef) : ofHermitian _ h = p := by
  have h1 := herm_ofHermitian h
  rw [det_smul_of_tower, Fintype.card_fin, det_herm, Complex.smul_re, Complex.one_re, smul_eq_mul,
    mul_one, Real.sqrt_sq hc.le, inv_smul_smul₀ hc.ne'] at h1
  have h2 := HalfSpaceAux.herm_inj (ofHermitian _ h).t_pos.ne' p.t_pos.ne' h1
  exact UpperHalfSpace.ext h2.1 h2.2

/-- Congruent matrices have congruent points. -/
theorem ofHermitian_congr (g : SL(2, ℂ)) (hM : M.PosDef)
    (h : ((g : Matrix (Fin 2) (Fin 2) ℂ) * M * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).PosDef) :
    ofHermitian _ h = g • ofHermitian M hM := by
  have hdet : ((g : Matrix (Fin 2) (Fin 2) ℂ) * M *
      (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).det = M.det := by
    rw [det_mul, det_mul, det_conjTranspose, g.det_coe, one_mul, star_one, mul_one]
  have h1 : HalfSpaceAux.herm (ofHermitian _ h).z (ofHermitian _ h).t =
      HalfSpaceAux.herm (g • ofHermitian M hM).z (g • ofHermitian M hM).t := by
    rw [herm_smul_point, herm_ofHermitian, herm_ofHermitian, hdet, Matrix.mul_smul,
      Matrix.smul_mul]
  have h2 := HalfSpaceAux.herm_inj (ofHermitian _ h).t_pos.ne'
    (g • ofHermitian M hM).t_pos.ne' h1
  exact UpperHalfSpace.ext h2.1 h2.2

/-- A matrix congruent to a positive definite one by an element of `SL(2, ℂ)` is positive
definite. -/
theorem posDef_congr (g : SL(2, ℂ)) (hM : M.PosDef) :
    ((g : Matrix (Fin 2) (Fin 2) ℂ) * M * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ).PosDef :=
  hM.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).2 (by rw [g.det_coe]; exact isUnit_one)))

/-- The point depends continuously on the matrix. -/
theorem continuous_ofHermitian {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin 2) (Fin 2) ℂ} (hf : Continuous f) (h : ∀ x, (f x).PosDef) :
    Continuous fun x => ofHermitian (f x) (h x) := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact (hf.matrix_elem 0 1).div (hf.matrix_elem 1 1) fun x => ((h x).diag_pos (i := 1)).ne'
  · exact ((Complex.continuous_re.comp hf.matrix_det).sqrt).div
      (Complex.continuous_re.comp (hf.matrix_elem 1 1)) fun x =>
        (Complex.lt_def.1 ((h x).diag_pos (i := 1))).1.ne'

end Published3.HermitianPoint

end
