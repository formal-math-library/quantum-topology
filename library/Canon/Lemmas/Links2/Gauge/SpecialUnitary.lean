/-
The commutant of the special unitary group and the projection to its Lie algebra.
-/
import Canon.Lemmas.Gauge.Serre
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The commutant of the special unitary group

A matrix that commutes with every element of `SU(n)` is a scalar matrix: it commutes with the Lie
algebra, whose complex span is the space of all matrices of trace zero.  The real linear map
`X ↦ X - Xᴴ - tr (X - Xᴴ) / n` maps all matrices to the Lie algebra and is compatible with brackets
with elements of the Lie algebra.
-/

open Matrix Gauge
open scoped Matrix.Norms.L2Operator

namespace Published2

/-- An element of a real Banach algebra that commutes with `exp (t Y)` for all `t` commutes with
`Y`. -/
theorem mul_comm_of_forall_exp_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    {X Y : 𝔸} (h : ∀ t : ℝ, X * NormedSpace.exp (t • Y) = NormedSpace.exp (t • Y) * X) :
    X * Y = Y * X := by
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Y 0
  have h2 := (h1.const_mul X).unique ((h1.mul_const X).congr_of_eventuallyEq (.of_forall h))
  rwa [zero_smul, NormedSpace.exp_zero, one_mul] at h2

/-- A matrix that commutes with every element of `SU(n)` is a scalar matrix. -/
theorem exists_eq_smul_one_of_forall_commute {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ U ∈ specialUnitaryGroup (Fin n) ℂ, X * U = U * X) : ∃ c : ℂ, X = c • 1 := by
  have h1 : ∀ Y ∈ Submodule.span ℂ (lieAlgebra (specialUnitaryGroup (Fin n) ℂ)), X * Y = Y * X := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem Y hY => exact mul_comm_of_forall_exp_smul fun t => h _ (hY t)
    | zero => rw [mul_zero, zero_mul]
    | add Y Z _ _ hY hZ => rw [mul_add, add_mul, hY, hZ]
    | smul c Y _ hY => rw [mul_smul_comm, smul_mul_assoc, hY]
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single (M := X) fun i j hij =>
    (h1 _ ((mem_span_lieAlgebra_specialUnitaryGroup_iff _).2
      (trace_single_eq_of_ne i j 1 hij))).symm
  exact ⟨c, by rw [← hc, smul_one_eq_diagonal]; rfl⟩

/-- A real linear map from all matrices to the Lie algebra of `SU(n)`, compatible with brackets with
skew-Hermitian matrices, such that only scalar matrices are mapped to zero together with their
product by the imaginary unit: the map `X ↦ X - Xᴴ - tr (X - Xᴴ) / n`. -/
theorem exists_projection_specialUnitary (n : ℕ) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ,
      (∀ X, (P X)ᴴ = -P X ∧ (P X).trace = 0) ∧
      (∀ X A, Aᴴ = -A → P (X * A - A * X) = P X * A - A * P X) ∧
      ∀ X, P X = 0 → P (Complex.I • X) = 0 → ∃ c : ℂ, X = c • 1 := by
  let P : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun X => X - Xᴴ - ((X - Xᴴ).trace / n) • 1
      map_add' := fun X Y => by
        rw [conjTranspose_add, add_sub_add_comm, trace_add, add_div, add_smul, add_sub_add_comm]
      map_smul' := fun c X => by
        rw [conjTranspose_smul, star_trivial, ← smul_sub, trace_smul, RingHom.id_apply,
          smul_div_assoc, smul_assoc, ← smul_sub] }
  have hP : ∀ X, P X = X - Xᴴ - ((X - Xᴴ).trace / n) • 1 := fun _ => rfl
  refine ⟨LinearMap.toContinuousLinearMap P, fun X => ?_, fun X A hA => ?_, fun X h1 h2 => ?_⟩
  · show (P X)ᴴ = -P X ∧ (P X).trace = 0
    constructor
    · rw [hP, conjTranspose_sub, conjTranspose_sub, conjTranspose_conjTranspose, conjTranspose_smul,
        conjTranspose_one, star_div₀, ← trace_conjTranspose, conjTranspose_sub,
        conjTranspose_conjTranspose, star_natCast, ← neg_sub X Xᴴ, trace_neg, neg_div, neg_smul]
      abel
    · rw [hP, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [div_mul_cancel₀ _ (by exact_mod_cast hn.ne'), sub_self]
  · show P (X * A - A * X) = P X * A - A * P X
    have h0 : (X * A - A * X - (X * A - A * X)ᴴ).trace = 0 := by
      rw [trace_sub, trace_conjTranspose, trace_sub, trace_mul_comm, sub_self, star_zero, sub_zero]
    rw [hP, hP, h0, zero_div, zero_smul, sub_zero, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_mul, hA]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, neg_mul, mul_neg]
    abel
  · have h3 : X - Xᴴ = ((X - Xᴴ).trace / n) • 1 := sub_eq_zero.1 h1
    have h4 : Complex.I • X - (Complex.I • X)ᴴ =
        ((Complex.I • X - (Complex.I • X)ᴴ).trace / n) • 1 := sub_eq_zero.1 h2
    generalize (X - Xᴴ).trace / n = r at h3
    generalize (Complex.I • X - (Complex.I • X)ᴴ).trace / n = s at h4
    refine ⟨(r - Complex.I * s) / 2, ?_⟩
    have h5 : X + Xᴴ = (-Complex.I * s) • 1 := by
      rw [mul_smul, ← h4, conjTranspose_smul, smul_sub, smul_smul, smul_smul]
      simp
    have h6 : (2 : ℂ) • X = (r - Complex.I * s) • 1 := by
      rw [two_smul, sub_eq_add_neg, ← neg_mul, add_smul, ← h3, ← h5]
      abel
    rw [div_eq_inv_mul, mul_smul, ← h6, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

end Published2
