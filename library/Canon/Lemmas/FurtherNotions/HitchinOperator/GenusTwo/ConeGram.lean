/-
The density on the moduli space as a real determinant of homogeneous coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.KahlerVolume
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeVolume

/-!
# The density as a real determinant

The density that homogeneous coordinates give on the moduli space, times the volume of the curvature
form, is the real determinant of the coordinates and their derivatives.  No complex structure occurs
in this determinant.

## Main results

* `FurtherNotions.HitchinOperator.exists_det_im_eq`: the Gram determinant of the imaginary part of a
  sesquilinear form.
* `FurtherNotions.HitchinOperator.exists_exp_coneDensity_mul`: the density as a real determinant.
-/

open FurtherTheory.Faithful Matrix QuantumRep.SUn Disproofs
open scoped ComplexOrder Manifold

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- The Gram determinant of the imaginary part of a sesquilinear form. -/
theorem exists_det_im_eq {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Fin m → ℂ)) : ∃ A : ℝ, 0 < A ∧
      ∀ (K : Matrix (Fin m) (Fin m) ℂ) (F : ι → Fin m → ℂ),
        (Matrix.of fun i j => (F i ⬝ᵥ K *ᵥ star (F j)).im).det = A * (‖K.det‖ * b.det F) ^ 2 := by
  refine ⟨(LinearMap.BilinForm.toMatrix b (reProduct m)).det, ?_, fun K F => ?_⟩
  · refine (PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j => ?_) fun x hx => ?_).det_pos
    · simp only [conjTranspose_apply, LinearMap.BilinForm.toMatrix_apply, star_trivial]
      change (b j ⬝ᵥ star (b i)).re = (b i ⬝ᵥ star (b j)).re
      rw [dotProduct_star (b i), Complex.star_def, Complex.conj_re]
    · rw [star_trivial, LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
      set u := b.equivFun.symm x
      have hu : u ≠ 0 := fun h => hx (b.equivFun.symm.map_eq_zero_iff.1 h)
      exact (Complex.pos_iff.1 (dotProduct_self_star_pos_iff.2 hu)).1
  · set T : (Fin m → ℂ) →ₗ[ℝ] Fin m → ℂ := (toLin' ((-Complex.I) • Kᵀ)).restrictScalars ℝ with hT
    have h1 : LinearMap.det T = ‖K.det‖ ^ 2 := by
      rw [hT, LinearMap.det_restrictScalars, Algebra.norm_complex_eq, LinearMap.det_toLin',
        det_smul, det_transpose]
      simp [Complex.normSq_eq_norm_sq]
    have h2 : (Matrix.of fun i j => (F i ⬝ᵥ K *ᵥ star (F j)).im) = LinearMap.BilinForm.toMatrix b
        ((reProduct m).comp (T ∘ₗ b.constr ℝ F) (b.constr ℝ F)) := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.comp_apply, LinearMap.comp_apply,
        b.constr_basis, b.constr_basis]
      change _ = (((-Complex.I) • Kᵀ) *ᵥ F i ⬝ᵥ star (F j)).re
      rw [smul_mulVec, smul_dotProduct, mulVec_transpose, ← dotProduct_mulVec]
      simp
    rw [h2, LinearMap.BilinForm.toMatrix_comp b b, det_mul, det_mul, det_transpose,
      LinearMap.det_toMatrix, LinearMap.det_toMatrix, LinearMap.det_comp, h1]
    have h3 : LinearMap.det (b.constr ℝ F) = b.det F := by
      rw [← LinearMap.det_toMatrix b, b.det_apply, b.toMatrix_eq_toMatrix_constr]
      rfl
    rw [h3]
    ring

/-- The determinant of a matrix whose first block is the standard symplectic form, and whose other
blocks lie in its first row and first column. -/
theorem det_fromBlocks_symplectic {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)
    (D : Matrix ι ι ℝ) : (fromBlocks !![0, -1; 1, 0] (Matrix.of ![x, 0])
      (-(Matrix.of ![x, 0])ᵀ) D).det = D.det := by
  let : Invertible (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) :=
    ⟨!![0, 1; -1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩
  have h : -(Matrix.of ![x, 0])ᵀ * ⅟(!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.of ![x, 0] = 0 := by
    change -(Matrix.of ![x, 0])ᵀ * !![0, 1; -1, 0] * Matrix.of ![x, 0] = 0
    ext i j
    simp [Matrix.mul_apply]
  rw [det_fromBlocks₁₁, h, sub_zero, det_fin_two_of]
  simp

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- **The density as a real determinant.** The density times the volume of the curvature form is the
determinant of the coordinates and their derivatives, up to a factor that depends on the basis. -/
theorem exists_exp_coneDensity_mul (hF : IsHitchinFrame Q C V Z q) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ V) (hm : moduliDim g n + 2 = 2 * m)
    (b : Module.Basis (Fin 2 ⊕ Fin (moduliDim g n)) ℝ (Fin m → ℂ)) : ∃ A : ℝ, 0 < A ∧
      ∀ (p : IrrTotal Q) (v : Fin (moduliDim g n) → EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
        Real.exp (coneDensity Z y (Q.projIrr p)) * √(Matrix.of fun i j =>
            Q.curvatureForm (Q.projIrr p) (Q.dproj p (v i)) (Q.dproj p (v j))).det =
          A * |b.det (Sum.elim ![Z y p.1, Complex.I • Z y p.1] fun j =>
            rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
              (fun p : IrrTotal Q => Z y p.1) p (v j))| := by
  obtain ⟨A, hA, h⟩ := exists_det_im_eq b
  refine ⟨√(2 ^ moduliDim g n * A), Real.sqrt_pos.2 (by positivity), fun p v => ?_⟩
  set K := levi (coneNorm Z y) (Z y p.1) with hK
  set ξ := fun j => rawDeriv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
    (fun p : IrrTotal Q => Z y p.1) p (v j)
  set D : Matrix (Fin (moduliDim g n)) (Fin (moduliDim g n)) ℝ := Matrix.of fun i j =>
    Q.curvatureForm (Q.projIrr p) (Q.dproj p (v i)) (Q.dproj p (v j))
  have h1 := h K (Sum.elim ![Z y p.1, Complex.I • Z y p.1] ξ)
  have h2 : (Matrix.of fun i j => (Sum.elim ![Z y p.1, Complex.I • Z y p.1] ξ i ⬝ᵥ K *ᵥ
      star (Sum.elim ![Z y p.1, Complex.I • Z y p.1] ξ j)).im) =
        fromBlocks !![0, -1; 1, 0] (Matrix.of ![fun j => Q.θ p (v j), 0])
          (-(Matrix.of ![fun j => Q.θ p (v j), 0])ᵀ) ((2 : ℝ)⁻¹ • Dᵀ) := by
    have e1 : ∀ u : Fin m → ℂ, u ⬝ᵥ K *ᵥ star (Z y p.1) = frameCovector Z y p ⬝ᵥ u := fun u => by
      rw [hK, levi_coneNorm_self hF hy hm, dotProduct_comm]
    have e2 : ∀ u w : Fin m → ℂ, u ⬝ᵥ K *ᵥ star w = star (w ⬝ᵥ K *ᵥ star u) := fun u w => by
      rw [← star_dotProduct_star, star_mulVec, star_star,
        (posDef_levi_coneNorm hF hy hm p).isHermitian.eq, dotProduct_mulVec]
    have e3 : ∀ j, frameCovector Z y p ⬝ᵥ ξ j = -(Q.θ p (v j) * Complex.I) := fun j =>
      hF.frameCovector_dotProduct_rawDeriv hy hm p (v j)
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;>
        simp [e1, hF.frameCovector_dotProduct_self hy hm, mulVec_smul, mulVec_neg]
    · rw [of_apply, Sum.elim_inr, e2]
      fin_cases i <;> simp [e1, e3, mulVec_smul, mulVec_neg]
    · fin_cases j <;> simp [e1, e3, mulVec_smul, mulVec_neg]
    · have h4 := im_dotProduct_levi_coneNorm hF hy hm p 0 0 (v i) (v j)
      rw [zero_smul, zero_add, zero_add, zero_mul, mul_zero, sub_zero, zero_add] at h4
      exact h4.trans (div_eq_inv_mul _ _)
  have h3 : K.det.re = ‖K.det‖ := Complex.re_eq_norm.2 (det_levi_coneNorm_pos hF hy hm p).le
  have h4 : 0 < ‖K.det‖ := norm_pos_iff.2 (det_levi_coneNorm_pos hF hy hm p).ne'
  rw [h2, det_fromBlocks_symplectic, det_smul, det_transpose, Fintype.card_fin] at h1
  have h5 : D.det = 2 ^ moduliDim g n * A *
      (‖K.det‖ * b.det (Sum.elim ![Z y p.1, Complex.I • Z y p.1] ξ)) ^ 2 := by
    rw [mul_assoc, ← h1, ← mul_assoc, ← mul_pow]
    norm_num
  rw [h5, coneDensity_projIrr hF hy hm, ← hK, h3, Real.exp_neg, Real.exp_log h4,
    Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, abs_mul, abs_norm]
  field_simp

end FurtherNotions.HitchinOperator

end
