/-
A positive definite, conjugation-invariant bilinear form that is not symmetric.
-/
import Canon.Lemmas.Gauge.SpecialUnitary

/-!
# The diagonal torus of `U(2)` and a form on its Lie algebra that is not symmetric

The diagonal unitary matrices of size two form a torus; its Lie algebra consists of the diagonal
matrices with purely imaginary entries `(i x₀, i x₁)`, on which conjugation by the torus is the
identity.  Hence every bilinear form there is invariant, and the positive definite form
`x₀ y₀ + x₁ y₁ + x₀ y₁ - x₁ y₀` is invariant without being symmetric.

* `Gauge.diagonalTorus`: the diagonal unitary matrices of size two.
* `Gauge.skewForm`: the form above, on all matrices of size two.
* `Gauge.skewForm_self_pos`, `Gauge.skewForm_conj`, `Gauge.exists_skewForm_ne`: it is positive
  definite and invariant on the Lie algebra of the torus, and not symmetric there.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

namespace Gauge

/-- The diagonal unitary matrices of size two. -/
def diagonalTorus : Submonoid (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {U | U ∈ unitaryGroup (Fin 2) ℂ ∧ U 0 1 = 0 ∧ U 1 0 = 0}
  one_mem' := ⟨one_mem _, by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩
    refine ⟨mul_mem ha hb, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha1, hb1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, ha2, hb2]

/-- An entry of `X` is the derivative at zero of the entry of `exp (t X)`. -/
theorem hasDerivAt_exp_smul_apply (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) i j) (X i j) 0 := by
  have hf : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have hφ := (LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℂ i j : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ)).hasFDerivAt
    (x := NormedSpace.exp ((0 : ℝ) • X))
  exact hφ.comp_hasDerivAt (0 : ℝ) hf

/-- The Lie algebra of the torus consists of diagonal skew-Hermitian matrices. -/
theorem conjTranspose_eq_neg_of_mem_span_lieAlgebra_diagonalTorus
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ Submodule.span ℝ (lieAlgebra diagonalTorus)) :
    Xᴴ = -X ∧ X 0 1 = 0 ∧ X 1 0 = 0 := by
  induction hX using Submodule.span_induction with
  | mem X hX =>
    refine ⟨conjTranspose_eq_neg_of_forall_exp_mem_unitaryGroup fun t => (hX t).1, ?_, ?_⟩
    · have h0 : (fun t : ℝ => NormedSpace.exp (t • X) 0 1) = fun _ => (0 : ℂ) :=
        funext fun t => (hX t).2.1
      have h := hasDerivAt_exp_smul_apply X 0 1
      rw [h0] at h
      exact h.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    · have h0 : (fun t : ℝ => NormedSpace.exp (t • X) 1 0) = fun _ => (0 : ℂ) :=
        funext fun t => (hX t).2.2
      have h := hasDerivAt_exp_smul_apply X 1 0
      rw [h0] at h
      exact h.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
  | zero => simp
  | add X Y _ _ hX hY =>
    refine ⟨by rw [conjTranspose_add, hX.1, hY.1]; abel, ?_, ?_⟩
    · simp [hX.2.1, hY.2.1]
    · simp [hX.2.2, hY.2.2]
  | smul c X _ hX =>
    refine ⟨by rw [conjTranspose_smul, hX.1]; simp, ?_, ?_⟩
    · simp [hX.2.1]
    · simp [hX.2.2]

/-- A diagonal matrix with purely imaginary entries lies in the Lie algebra of the torus. -/
theorem diagonal_mem_lieAlgebra_diagonalTorus (v : Fin 2 → ℝ) :
    diagonal (fun j => Complex.I * (v j : ℂ)) ∈ lieAlgebra diagonalTorus := by
  intro t
  have h := exp_smul_unitary_mul_diagonal_mul_star (one_mem (unitaryGroup (Fin 2) ℂ)) v t
  simp only [Matrix.one_mul, star_one, Matrix.mul_one] at h
  rw [h]
  exact ⟨diagonal_exp_mem_unitaryGroup _, by simp, by simp⟩

/-- The bilinear form `x₀ y₀ + x₁ y₁ + x₀ y₁ - x₁ y₀` of the imaginary parts `x`, `y` of the
diagonal entries of two matrices of size two. -/
noncomputable def skewForm : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  LinearMap.mk₂ ℝ
    (fun X Y => (X 0 0).im * (Y 0 0).im + (X 1 1).im * (Y 1 1).im +
      (X 0 0).im * (Y 1 1).im - (X 1 1).im * (Y 0 0).im)
    (fun X X' Y => by simp; ring) (fun c X Y => by simp; ring)
    (fun X Y Y' => by simp; ring) (fun c X Y => by simp; ring)

/-- The value of the form on two matrices. -/
theorem skewForm_apply (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    skewForm X Y = (X 0 0).im * (Y 0 0).im + (X 1 1).im * (Y 1 1).im +
      (X 0 0).im * (Y 1 1).im - (X 1 1).im * (Y 0 0).im :=
  rfl

/-- The form is positive definite on the Lie algebra of the torus. -/
theorem skewForm_self_pos {X : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra diagonalTorus)) (h0 : X ≠ 0) : 0 < skewForm X X := by
  obtain ⟨hskew, h01, h10⟩ := conjTranspose_eq_neg_of_mem_span_lieAlgebra_diagonalTorus hX
  have hre : ∀ i, (X i i).re = 0 := by
    intro i
    have h := congrArg Complex.re (congrFun (congrFun hskew i) i)
    simp only [conjTranspose_apply, Matrix.neg_apply, Complex.neg_re, RCLike.star_def,
      Complex.conj_re] at h
    linarith
  have him : (X 0 0).im ≠ 0 ∨ (X 1 1).im ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    apply h0
    ext i j
    fin_cases i <;> fin_cases j
    · exact Complex.ext (hre 0) hcon.1
    · exact h01
    · exact h10
    · exact Complex.ext (hre 1) hcon.2
  rw [skewForm_apply]
  rcases him with h | h
  · nlinarith [sq_nonneg (X 1 1).im, sq_pos_of_ne_zero h]
  · nlinarith [sq_nonneg (X 0 0).im, sq_pos_of_ne_zero h]

/-- Conjugation by the torus is the identity on its Lie algebra. -/
theorem mul_mul_star_eq_of_mem_diagonalTorus {a X : Matrix (Fin 2) (Fin 2) ℂ}
    (ha : a ∈ diagonalTorus) (hX : X ∈ Submodule.span ℝ (lieAlgebra diagonalTorus)) :
    a * X * star a = X := by
  obtain ⟨-, h01, h10⟩ := conjTranspose_eq_neg_of_mem_span_lieAlgebra_diagonalTorus hX
  obtain ⟨hu, a01, a10⟩ := ha
  have hcomm : a * X = X * a := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, a01, a10, mul_comm]
  rw [hcomm, Matrix.mul_assoc, mem_unitaryGroup_iff.mp hu, Matrix.mul_one]

/-- The form is invariant under conjugation by the torus on its Lie algebra. -/
theorem skewForm_conj {a X Y : Matrix (Fin 2) (Fin 2) ℂ} (ha : a ∈ diagonalTorus)
    (hX : X ∈ Submodule.span ℝ (lieAlgebra diagonalTorus))
    (hY : Y ∈ Submodule.span ℝ (lieAlgebra diagonalTorus)) :
    skewForm (a * X * star a) (a * Y * star a) = skewForm X Y := by
  rw [mul_mul_star_eq_of_mem_diagonalTorus ha hX, mul_mul_star_eq_of_mem_diagonalTorus ha hY]

/-- The form is not symmetric on the Lie algebra of the torus. -/
theorem exists_skewForm_ne :
    ∃ X ∈ Submodule.span ℝ (lieAlgebra diagonalTorus),
      ∃ Y ∈ Submodule.span ℝ (lieAlgebra diagonalTorus), skewForm X Y ≠ skewForm Y X := by
  refine ⟨_, Submodule.subset_span (diagonal_mem_lieAlgebra_diagonalTorus ![1, 0]),
    _, Submodule.subset_span (diagonal_mem_lieAlgebra_diagonalTorus ![0, 1]), ?_⟩
  simp only [skewForm_apply, diagonal_apply_eq]
  norm_num

end Gauge
