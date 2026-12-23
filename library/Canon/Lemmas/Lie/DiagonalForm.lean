import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.StdBasis

/-!
# The abelian Lie algebra `n → K` with a diagonal form

The commutative algebra `n → K` is an abelian Lie algebra. A family `w` of nonzero scalars gives
the symmetric, invariant, nondegenerate form `(x, y) ↦ ∑ i, w i * x i * y i`, for which the dual
of the standard basis is `i ↦ (w i)⁻¹ • e i`. A family `a` gives the character
`x ↦ ∑ i, a i * x i`, and with it an evaluation of the universal enveloping algebra in `K`.
-/

namespace LieAlgebra.DiagonalForm

attribute [local instance] LieRing.ofAssociativeRing

variable {K n : Type*} [Field K] [Fintype n]

/-- The diagonal form `(x, y) ↦ ∑ i, w i * x i * y i` on `n → K`. -/
def form (w : n → K) : LinearMap.BilinForm K (n → K) :=
  LinearMap.mk₂ K (fun x y => ∑ i, w i * x i * y i)
    (fun x x' y => by simp [mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_assoc, mul_left_comm])
    (fun x y y' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_left_comm])

/-- The value of the diagonal form. -/
theorem form_apply (w x y : n → K) : form w x y = ∑ i, w i * x i * y i := rfl

/-- The diagonal form is symmetric. -/
theorem isSymm_form (w : n → K) : (form w).IsSymm :=
  ⟨fun x y => by simp [form_apply, mul_assoc, mul_comm (x _)]⟩

/-- The diagonal form is invariant: the bracket of `n → K` vanishes. -/
theorem lieInvariant_form (w : n → K) : (form w).lieInvariant (n → K) := by
  intro x y z
  simp [Ring.lie_def, mul_comm]

/-- The diagonal form with nonzero weights is nondegenerate. -/
theorem nondegenerate_form [DecidableEq n] {w : n → K} (hw : ∀ i, w i ≠ 0) :
    (form w).Nondegenerate := by
  refine (isSymm_form w).isRefl.nondegenerate_iff_separatingLeft.2 fun x hx => ?_
  funext i
  have h := hx (Pi.single i 1)
  simp only [form_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  simpa [hw i] using h

/-- The dual of the standard basis for the diagonal form. -/
theorem dualBasis_form [DecidableEq n] {w : n → K} (hw : ∀ i, w i ≠ 0) (i : n) :
    (form w).dualBasis (nondegenerate_form hw) (Pi.basisFun K n) i = (w i)⁻¹ • Pi.single i 1 := by
  have h := (LinearMap.BilinForm.dualBasis_eq_iff (nondegenerate_form hw) (Pi.basisFun K n)
    (fun i => (w i)⁻¹ • Pi.single i (1 : K))).2 (fun i j => by
      simp only [form_apply, Pi.basisFun_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hji : j = i
      · subst hji
        simp [hw j]
      · simp [hji])
  exact congrFun h i

/-- The character `x ↦ ∑ i, a i * x i` of the abelian Lie algebra `n → K`. -/
def character (a : n → K) : (n → K) →ₗ⁅K⁆ K where
  toFun x := ∑ i, a i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]
  map_lie' {x y} := by simp [Ring.lie_def, mul_comm]

/-- The evaluation of the enveloping algebra of `n → K` at a character. -/
noncomputable def evalAt (a : n → K) : UniversalEnvelopingAlgebra K (n → K) →ₐ[K] K :=
  UniversalEnvelopingAlgebra.lift K (character a)

/-- The evaluation at a character on the generators of the enveloping algebra. -/
theorem evalAt_ι (a x : n → K) :
    evalAt a (UniversalEnvelopingAlgebra.ι K x) = ∑ i, a i * x i :=
  UniversalEnvelopingAlgebra.lift_ι_apply K (character a) x

end LieAlgebra.DiagonalForm
