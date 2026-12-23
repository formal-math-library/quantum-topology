/-
A twist of a polynomial bialgebra that exists only after completion.
-/
import Canon.Lemmas.Hopf.AdicQuasiBialgebra
import Canon.Lemmas.Hopf.AdicCocycle
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A twist for the completed tensor product that is no twist for the algebraic one

Let `k` be a commutative ring and `k[g]` the monoid algebra of the natural numbers, a
commutative and cocommutative bialgebra in which the generator `g` is group-like. For `a` in an
ideal `I` of `k`, the element `J = 1 - a • (g - 1) ⊗ (g - 1)` becomes invertible in the `I`-adic
completion of `k[g] ⊗ k[g]`, where its inverse is the sum of a geometric series, and it is
normalised by the counit on both sides: it is a twist of `k[g]` for the `I`-adically completed
tensor product (`Hopf.FormalTwist.twist`). Over a domain and for `a ≠ 0` it is not invertible in
`k[g] ⊗ k[g]` itself (`Hopf.FormalTwist.not_isUnit_one_sub_smul_elt`). When `a²` is not in `I³`,
as for `a = ℏ` in `K⟦ℏ⟧` with `I = (ℏ)`, the twist is not a cocycle
(`Hopf.FormalTwist.comulRight_twist_mul_ne_comulLeft_twist_mul`).
-/

open scoped TensorProduct

namespace Hopf

namespace FormalTwist

open AdicAlgebra

variable (k : Type*) [CommRing k]

/-- The generator `g` of the monoid algebra `k[g]` of the natural numbers. -/
noncomputable def g : MonoidAlgebra k (Multiplicative ℕ) :=
  MonoidAlgebra.of k (Multiplicative ℕ) (Multiplicative.ofAdd 1)

/-- The generator is group-like: `Δ g = g ⊗ g`. -/
theorem comul_g :
    Bialgebra.comulAlgHom k (MonoidAlgebra k (Multiplicative ℕ)) (g k) = g k ⊗ₜ[k] g k := by
  simp [g, MonoidAlgebra.of_apply]

/-- The counit takes the value `1` at the generator. -/
theorem counit_g : Bialgebra.counitAlgHom k (MonoidAlgebra k (Multiplicative ℕ)) (g k) = 1 := by
  simp [g, MonoidAlgebra.of_apply]

/-- The element `(g - 1) ⊗ (g - 1)` of `k[g] ⊗ k[g]`. -/
noncomputable def elt :
    MonoidAlgebra k (Multiplicative ℕ) ⊗[k] MonoidAlgebra k (Multiplicative ℕ) :=
  (g k - 1) ⊗ₜ[k] (g k - 1)

/-- The counit applied to the first factor sends `1 - a • (g - 1) ⊗ (g - 1)` to `1`. -/
theorem lid_counit_one_sub_smul_elt (a : k) :
    ((Algebra.TensorProduct.lid k (MonoidAlgebra k (Multiplicative ℕ))).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k (MonoidAlgebra k (Multiplicative ℕ)))
        (AlgHom.id k (MonoidAlgebra k (Multiplicative ℕ))))) (1 - a • elt k) = 1 := by
  simp only [map_sub, map_one, map_smul, elt, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    counit_g, sub_self, TensorProduct.zero_tmul, map_zero, smul_zero, sub_zero]

/-- The counit applied to the second factor sends `1 - a • (g - 1) ⊗ (g - 1)` to `1`. -/
theorem rid_counit_one_sub_smul_elt (a : k) :
    ((Algebra.TensorProduct.rid k k (MonoidAlgebra k (Multiplicative ℕ))).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (MonoidAlgebra k (Multiplicative ℕ)))
        (Bialgebra.counitAlgHom k (MonoidAlgebra k (Multiplicative ℕ))))) (1 - a • elt k) = 1 := by
  simp only [map_sub, map_one, map_smul, elt, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    counit_g, sub_self, TensorProduct.tmul_zero, map_zero, smul_zero, sub_zero]

/-- The algebra map from `k[g]` to the polynomials over `k` that sends `g` to `p`. -/
noncomputable def evalAt (p : Polynomial k) :
    MonoidAlgebra k (Multiplicative ℕ) →ₐ[k] Polynomial k :=
  MonoidAlgebra.lift k (Polynomial k) (Multiplicative ℕ) (powersHom (Polynomial k) p)

/-- The map `evalAt p` sends `g` to `p`. -/
theorem evalAt_g (p : Polynomial k) : evalAt k p (g k) = p := by
  rw [evalAt, g, MonoidAlgebra.lift_of, powersHom_apply, toAdd_ofAdd, pow_one]

/-- The map `evalAt p` sends `g - 1` to `p - 1`. -/
theorem evalAt_g_sub_one (p : Polynomial k) : evalAt k p (g k - 1) = p - 1 := by
  rw [map_sub, map_one, evalAt_g]

/-- The algebra map from `k[g] ⊗ k[g]` to the polynomials over `k` that sends `g ⊗ 1` to the
variable and `1 ⊗ g` to `0`. -/
noncomputable def toPolynomial :
    MonoidAlgebra k (Multiplicative ℕ) ⊗[k] MonoidAlgebra k (Multiplicative ℕ) →ₐ[k]
      Polynomial k :=
  Algebra.TensorProduct.lift (evalAt k Polynomial.X) (evalAt k 0) fun _ _ => Commute.all _ _

/-- The image of `1 - a • (g - 1) ⊗ (g - 1)` in the polynomials is `a X + (1 - a)`. -/
theorem toPolynomial_one_sub_smul_elt (a : k) :
    toPolynomial k (1 - a • elt k) = Polynomial.C a * Polynomial.X + Polynomial.C (1 - a) := by
  rw [map_sub, map_one, map_smul, elt, toPolynomial, Algebra.TensorProduct.lift_tmul,
    evalAt_g_sub_one, evalAt_g_sub_one, Polynomial.smul_eq_C_mul, Polynomial.C_sub,
    Polynomial.C_1]
  ring

/-- Over a domain and for `a ≠ 0`, the element `1 - a • (g - 1) ⊗ (g - 1)` of `k[g] ⊗ k[g]` is
not invertible. -/
theorem not_isUnit_one_sub_smul_elt [IsDomain k] {a : k} (ha : a ≠ 0) :
    ¬ IsUnit (1 - a • elt k) := by
  intro h
  have h' := Polynomial.natDegree_eq_zero_of_isUnit (h.map (toPolynomial k))
  rw [toPolynomial_one_sub_smul_elt, Polynomial.natDegree_linear ha] at h'
  exact one_ne_zero h'

/-- The coefficient of `X⁴` in `a² X² (X - 1)²` is `a²`. -/
theorem coeff_four (a : k) :
    (Polynomial.C (a ^ 2) * (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2)).coeff 4 = a ^ 2 := by
  have e : (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2 : Polynomial k) =
      Polynomial.X ^ 4 - Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
    rw [Polynomial.C_ofNat]
    ring
  rw [Polynomial.coeff_C_mul, e]
  simp [Polynomial.coeff_X_pow]

variable {k}

/-- For `a` in `I`, the element `1 - a • (g - 1) ⊗ (g - 1)` is invertible in the `I`-adic
completion of `k[g] ⊗ k[g]`: a twist of the bialgebra `k[g]` for the completed tensor
product. -/
noncomputable def twist (I : Ideal k) {a : k} (ha : a ∈ I) :
    (completion I
      (MonoidAlgebra k (Multiplicative ℕ) ⊗[k] MonoidAlgebra k (Multiplicative ℕ)))ˣ :=
  (isUnit_of_one_sub_smul I
    (MonoidAlgebra k (Multiplicative ℕ) ⊗[k] MonoidAlgebra k (Multiplicative ℕ)) ha
    (elt k)).unit

/-- The twist is the class of `1 - a • (g - 1) ⊗ (g - 1)`. -/
theorem twist_val (I : Ideal k) {a : k} (ha : a ∈ I) :
    (twist I ha).val = of I
      (MonoidAlgebra k (Multiplicative ℕ) ⊗[k] MonoidAlgebra k (Multiplicative ℕ))
      (1 - a • elt k) :=
  rfl

/-- The twist is normalised by the counit on the left. -/
theorem map_lid_counit_twist (I : Ideal k) {a : k} (ha : a ∈ I) :
    map I ((Algebra.TensorProduct.lid k (MonoidAlgebra k (Multiplicative ℕ))).toAlgHom.comp
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k (MonoidAlgebra k (Multiplicative ℕ)))
        (AlgHom.id k (MonoidAlgebra k (Multiplicative ℕ))))) (twist I ha).val = 1 := by
  rw [twist_val, map_of, lid_counit_one_sub_smul_elt, map_one]

/-- The twist is normalised by the counit on the right. -/
theorem map_rid_counit_twist (I : Ideal k) {a : k} (ha : a ∈ I) :
    map I ((Algebra.TensorProduct.rid k k (MonoidAlgebra k (Multiplicative ℕ))).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (MonoidAlgebra k (Multiplicative ℕ)))
        (Bialgebra.counitAlgHom k (MonoidAlgebra k (Multiplicative ℕ))))) (twist I ha).val =
      1 := by
  rw [twist_val, map_of, rid_counit_one_sub_smul_elt, map_one]

/-- When `a²` is not in `I³`, the twist is not a cocycle for the completed tensor product:
`(id ⊗̂ Δ)(J) (1 ⊗̂ J)` and `(Δ ⊗̂ id)(J) (J ⊗̂ 1)` differ, by
`a² t (s - 1) (t - 1) (u - 1) (s - u)` in the three copies `s`, `t`, `u` of `g`. -/
theorem comulRight_twist_mul_ne_comulLeft_twist_mul {I : Ideal k} {a : k} (ha : a ∈ I)
    (h : a ^ 2 ∉ I ^ 3) :
    comulRight I (MonoidAlgebra k (Multiplicative ℕ))
          ((of I (MonoidAlgebra k (Multiplicative ℕ) ⊗[k]
            MonoidAlgebra k (Multiplicative ℕ))).comp
            (Bialgebra.comulAlgHom k (MonoidAlgebra k (Multiplicative ℕ)))) (twist I ha).val *
        oneTensor I (MonoidAlgebra k (Multiplicative ℕ)) (twist I ha).val ≠
      comulLeft I
          ((of I (MonoidAlgebra k (Multiplicative ℕ) ⊗[k]
            MonoidAlgebra k (Multiplicative ℕ))).comp
            (Bialgebra.comulAlgHom k (MonoidAlgebra k (Multiplicative ℕ)))) (twist I ha).val *
        tensorOne I (MonoidAlgebra k (Multiplicative ℕ)) (twist I ha).val := by
  intro e
  have h₁ := sub_mem_powIdeal_of_comulRight_mul_eq
    (Bialgebra.comulAlgHom k (MonoidAlgebra k (Multiplicative ℕ))) I (comul_g k) a e
    (evalAt k 0) (evalAt k Polynomial.X) (evalAt k Polynomial.X) 3
  have h₂ : (1 - a • ((evalAt k 0 (g k) - 1) *
        (evalAt k Polynomial.X (g k) * evalAt k Polynomial.X (g k) - 1))) *
      (1 - a • ((evalAt k Polynomial.X (g k) - 1) * (evalAt k Polynomial.X (g k) - 1))) -
      (1 - a • ((evalAt k 0 (g k) * evalAt k Polynomial.X (g k) - 1) *
        (evalAt k Polynomial.X (g k) - 1))) *
      (1 - a • ((evalAt k 0 (g k) - 1) * (evalAt k Polynomial.X (g k) - 1))) =
      -(Polynomial.C (a ^ 2) * (Polynomial.X ^ 2 * (Polynomial.X - 1) ^ 2)) := by
    rw [evalAt_g, evalAt_g, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul,
      Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, map_pow]
    ring
  rw [h₂, neg_mem_iff, powIdeal, Polynomial.algebraMap_eq, Ideal.mem_map_C_iff] at h₁
  exact h (coeff_four k a ▸ h₁ 4)

end FormalTwist

end Hopf
