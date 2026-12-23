/-
The localised equivariant homology and the homology of the fixed points.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.Homology
import Canon.Lemmas.GromovWitten.BehrendFantechi.Localisation.FixedPoints

/-!
# The equivariant homology and the fixed points

Let the multiplicative group act on a space.  By the localisation theorem the equivariant homology,
with the parameter inverted, is the homology of the fixed points with Laurent polynomials as
coefficients.

## Main definitions

* `GromovWitten.EquivariantHomology.ofFixedPoints`: the homology of the fixed points in the
  equivariant homology.

## Main results

* `GromovWitten.EquivariantHomology.degree_ofFixedPoints`: it respects the degree.
* `GromovWitten.EquivariantHomology.bijective_ofFixedPoints`: the localisation theorem.
-/

open AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli Polynomial MulAction
open LaurentPolynomial (T)
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

section

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A linear form with values in the Laurent polynomials, applied to the coefficients of
polynomials. -/
def laurentForm (w : A →ₗ[ℂ] ℂ[T;T⁻¹]) : A[X] →ₗ[ℂ] ℂ[T;T⁻¹] :=
  Polynomial.lsum fun n => LinearMap.mulLeft ℂ (T n) ∘ₗ w

theorem laurentForm_monomial (w : A →ₗ[ℂ] ℂ[T;T⁻¹]) (n : ℕ) (a : A) :
    laurentForm w (monomial n a) = T n * w a :=
  Polynomial.sum_monomial_index _ _ (map_zero _)

theorem laurentForm_add (w w' : A →ₗ[ℂ] ℂ[T;T⁻¹]) (f : A[X]) :
    laurentForm (w + w') f = laurentForm w f + laurentForm w' f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, add_add_add_comm]
  | monomial n a => simp only [laurentForm_monomial, LinearMap.add_apply, mul_add]

theorem laurentForm_smul (p : ℂ[T;T⁻¹]) (w : A →ₗ[ℂ] ℂ[T;T⁻¹]) (f : A[X]) :
    laurentForm (p • w) f = p * laurentForm w f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, mul_add]
  | monomial n a =>
    rw [laurentForm_monomial, laurentForm_monomial, LinearMap.smul_apply, smul_eq_mul,
      mul_left_comm]

/-- It respects the parameter. -/
theorem laurentForm_mul_X (w : A →ₗ[ℂ] ℂ[T;T⁻¹]) (f : A[X]) :
    laurentForm w (f * X) = T 1 * laurentForm w f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_mul, map_add, map_add, hf, hg, mul_add]
  | monomial n a =>
    rw [monomial_mul_X, laurentForm_monomial, laurentForm_monomial, ← mul_assoc,
      ← LaurentPolynomial.T_add, Nat.cast_succ, add_comm]

/-- A form that respects the parameter is given by its values at the constants. -/
theorem eq_laurentForm {u : A[X] →ₗ[ℂ] ℂ[T;T⁻¹]} (hu : ∀ f, u (f * X) = T 1 * u f) :
    u = laurentForm (u ∘ₗ (CAlgHom (R := ℂ) (A := A)).toLinearMap) := by
  refine LinearMap.ext fun f => ?_
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial n a =>
    rw [laurentForm_monomial]
    induction n with
    | zero =>
      rw [Nat.cast_zero, LaurentPolynomial.T_zero, one_mul]
      rfl
    | succ n ih => rw [← monomial_mul_X, hu, ih, ← mul_assoc, ← LaurentPolynomial.T_add,
        Nat.cast_succ, add_comm]

end

variable {P : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P]

/-- The parameter has the value `X`. -/
theorem fixedValue_parameterClass : fixedValue P (parameterClass P) = X :=
  (fixedPullback_pullback _ _ _ _ _).trans (fixedPullback_borelParameter _ _)

namespace EquivariantHomology

variable (P) in
/-- **The homology of the fixed points** in the equivariant homology: a linear form on the
cohomology of the fixed points, with values in the Laurent polynomials, is applied to the values of
equivariant classes on the fixed points. -/
def ofFixedPoints : (ComplexCohomology (fixedPoints (Unit → ℂˣ) P) →ₗ[ℂ] ℂ[T;T⁻¹]) →ₗ[ℂ[T;T⁻¹]]
    EquivariantHomology P where
  toFun w := ⟨laurentForm w ∘ₗ (fixedValue P).toLinearMap, fun x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, map_mul, fixedValue_parameterClass, laurentForm_mul_X]⟩
  map_add' w w' := DFunLike.ext _ _ fun x => laurentForm_add w w' _
  map_smul' p w := DFunLike.ext _ _ fun x => laurentForm_smul p w _

theorem ofFixedPoints_apply (w : ComplexCohomology (fixedPoints (Unit → ℂˣ) P) →ₗ[ℂ] ℂ[T;T⁻¹])
    (x : ComplexCohomology (HomotopyQuotient Unit P)) :
    ofFixedPoints P w x = laurentForm w (fixedValue P x) :=
  rfl

/-- **The degree** of a class of the fixed points is its degree in their homology. -/
theorem degree_ofFixedPoints
    (w : ComplexCohomology (fixedPoints (Unit → ℂˣ) P) →ₗ[ℂ] ℂ[T;T⁻¹]) :
    (ofFixedPoints P w).degree = w 1 := by
  refine (congrArg (laurentForm w) (map_one (fixedValue P))).trans
    ((laurentForm_monomial w 0 1).trans ?_)
  rw [Nat.cast_zero, LaurentPolynomial.T_zero, one_mul]

/-! ### The localisation theorem -/

variable [ContinuousSMul (Unit → ℂˣ) P]

variable {ι : Type} [Fintype ι] {N : ι → SubMulAction (Unit → ℂˣ) P}

/-- **The localisation theorem**: the localised equivariant homology of a space is the homology of
its fixed points, with Laurent polynomials as coefficients. -/
theorem bijective_ofFixedPoints (hN : ∀ i, IsOpen (N i : Set P))
    (hF : ∀ x ∈ fixedPoints (Unit → ℂˣ) P, ∃! i, x ∈ N i)
    (hW : IsOpen (movedPoints P : Set P)) {m : ℕ} (hm : borelParameter (movedPoints P) ^ m = 0)
    (hc : ∀ i, ContractsToFixedPoints (N i)) : Function.Bijective (ofFixedPoints P) := by
  have hT (n : ℕ) : IsUnit (T n : ℂ[T;T⁻¹]) := LaurentPolynomial.isUnit_T _
  choose x hx using exists_fixedValue_eq_mul_pow hW hm hN hF hc
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun w hw => LinearMap.ext fun a => ?_
    have h1 : ofFixedPoints P w (x (C a)) = 0 := DFunLike.congr_fun hw _
    rw [ofFixedPoints_apply, hx, C_mul_X_pow_eq_monomial, laurentForm_monomial] at h1
    exact (hT m).mul_right_eq_zero.1 h1
  · intro v
    have key {y z} (h : fixedValue P y = fixedValue P z) : v y = v z := by
      have h1 := mul_pow_eq_zero_of_fixedValue hW hm hN hF hc (x := y - z) (by
        rw [map_sub, h, sub_self])
      rw [← parameterClass_eq] at h1
      have h2 := (apply_mul_pow (y - z) v _).symm.trans ((congrArg v h1).trans (map_zero v.1))
      exact sub_eq_zero.1 ((map_sub v.1 y z).symm.trans ((hT _).mul_right_eq_zero.1 h2))
    have hX (n : ℕ) : fixedValue P (borelParameter P ^ n) = X ^ n := by
      rw [map_pow]
      exact congrArg (· ^ n) (fixedPullback_borelParameter _ _)
    let u : (ComplexCohomology (fixedPoints (Unit → ℂˣ) P))[X] →ₗ[ℂ] ℂ[T;T⁻¹] :=
      { toFun := fun f => T (-m) * v (x f)
        map_add' := fun f g => by
          rw [key (z := x f + x g) (by rw [map_add, hx, hx, hx, add_mul])]
          exact (congrArg (_ * ·) (map_add v.1 _ _)).trans (mul_add _ _ _)
        map_smul' := fun c f => by
          rw [key (z := c • x f) (by rw [map_smul, hx, hx, smul_mul_assoc])]
          exact (congrArg (_ * ·) (map_smul v.1 _ _)).trans (mul_smul_comm _ _ _) }
    have hu (f) : u (f * X) = T 1 * u f := by
      have h1 : v (x (f * X)) = v (x f * borelParameter P ^ 1) := key (by
        rw [hx, map_mul, hX, hx, pow_one, mul_assoc, mul_assoc, X_mul])
      rw [← parameterClass_eq, apply_mul_pow] at h1
      exact (congrArg (_ * ·) h1).trans (mul_left_comm _ _ _)
    refine ⟨u ∘ₗ (CAlgHom (R := ℂ)).toLinearMap, DFunLike.ext _ _ fun y => ?_⟩
    rw [ofFixedPoints_apply, ← eq_laurentForm hu]
    have h1 : v (x (fixedValue P y)) = v (y * borelParameter P ^ m) := key (by
      rw [hx, map_mul, hX])
    rw [← parameterClass_eq, apply_mul_pow] at h1
    refine (congrArg (_ * ·) h1).trans ?_
    rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]

end EquivariantHomology

end GromovWitten
