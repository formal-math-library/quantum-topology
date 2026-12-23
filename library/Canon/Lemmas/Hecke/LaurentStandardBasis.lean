/-
The standard basis of the Iwahori–Hecke algebra of a Coxeter system, and the parameters over
`ℤ[q, q⁻¹]`.
-/
import Canon.RepresentationTheory.Hecke.IwahoriStandardBasis
import Canon.GroupTheory.Coxeter.Examples

/-!
# The standard basis of an Iwahori–Hecke algebra and the parameters over `ℤ[q, q⁻¹]`

For parameters `p = (a_s, b_s)` the standard basis `(T_w)` of the Iwahori–Hecke algebra of a
Coxeter system satisfies `T_1 = 1`, `T_w T_w' = T_{w w'}` when the lengths add, and
`T_s T_s = a_s T_s + b_s` at the simple reflections, with these coefficients determined.

`CoxeterMatrix.HeckeParameters.laurent M` are the parameters `a_s = q - 1`, `b_s = q` over the
ring `ℤ[q, q⁻¹]` of Laurent polynomials, `q = T 1`: the quadratic relation is
`(T_s - q)(T_s + 1) = 0`. `CoxeterMatrix.HeckeParameters.laurentUnequal` are the parameters of
the infinite dihedral group with `(a, b) = (q - 1, q)` at the first reflection and `(0, 1)` at
the second.
-/

noncomputable section

open LaurentPolynomial

/-- Distinct powers of the variable of `ℤ[q, q⁻¹]` are distinct. -/
theorem LaurentPolynomial.T_ne_T_of_ne {m n : ℤ} (h : m ≠ n) : (T m : ℤ[T;T⁻¹]) ≠ T n := fun h1 =>
  h (by simpa [degree_T] using congrArg LaurentPolynomial.degree h1)

/-- A nonzero integer is nonzero in `ℤ[q, q⁻¹]`. -/
theorem LaurentPolynomial.C_ne_zero_of_ne {a : ℤ} (ha : a ≠ 0) : (C a : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
  have h1 := degree_C (R := ℤ) ha
  rw [h, degree_zero] at h1
  exact WithBot.bot_ne_zero h1

/-- Nonzero integer multiples of distinct powers of the variable of `ℤ[q, q⁻¹]` are distinct. -/
theorem LaurentPolynomial.C_mul_T_ne_of_ne {a : ℤ} (ha : a ≠ 0) {m n : ℤ} (h : m ≠ n) :
    (C a * T m : ℤ[T;T⁻¹]) ≠ C a * T n := fun h1 => by
  have h2 := congrArg LaurentPolynomial.degree h1
  rw [degree_C_mul_T _ _ ha, degree_C_mul_T _ _ ha] at h2
  exact h (WithBot.coe_injective h2)

/-- The parameters `a_s = q - 1`, `b_s = q` over `ℤ[q, q⁻¹]`, `q = T 1`: the quadratic relation
`(T_s - q)(T_s + 1) = 0`. -/
def CoxeterMatrix.HeckeParameters.laurent {B : Type*} (M : CoxeterMatrix B) :
    M.HeckeParameters ℤ[T;T⁻¹] :=
  ⟨fun _ => T 1 - 1, fun _ => T 1, fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- Unequal parameters of the infinite dihedral group over `ℤ[q, q⁻¹]`: `a = q - 1`, `b = q` at
the first simple reflection and `a = 0`, `b = 1` at the second. -/
def CoxeterMatrix.HeckeParameters.laurentUnequal :
    CoxeterMatrix.infiniteDihedral.HeckeParameters ℤ[T;T⁻¹] :=
  ⟨![T 1 - 1, 0], ![T 1, 1], fun i j h => by
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, rfl⟩
    · simp [CoxeterMatrix.infiniteDihedral, hij] at h⟩

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {R : Type*} [CommRing R] (p : M.HeckeParameters R)

/-- `T_1 = 1` in the standard basis. -/
theorem standardBasis_apply_one : cs.standardBasis p 1 = 1 := by
  rw [standardBasis_apply, ← cs.wordProd_nil, ← cs.iwahoriHeckeWord_eq_standard _ []
    (by rw [IsReduced, wordProd_nil, length_one, List.length_nil])]
  rfl

/-- `T_w T_w' = T_{w w'}` in the standard basis when the lengths add. -/
theorem standardBasis_mul_of_length (w w' : W)
    (h : cs.length (w * w') = cs.length w + cs.length w') :
    cs.standardBasis p w * cs.standardBasis p w' = cs.standardBasis p (w * w') := by
  rw [standardBasis_apply, standardBasis_apply, standardBasis_apply,
    cs.iwahoriHeckeStandard_mul_of_length _ w w' h]

/-- `T_s T_s = a_s T_s + b_s` at a simple reflection `s`, in the standard basis. -/
theorem standardBasis_simple_mul_self (i : B) :
    cs.standardBasis p (cs.simple i) * cs.standardBasis p (cs.simple i) =
      p.a i • cs.standardBasis p (cs.simple i) + p.b i • 1 := by
  rw [standardBasis_apply, iwahoriHeckeStandard_simple]
  exact IwahoriStandardBasis.iwahoriHeckeGenerator_mul_self cs _ i

/-- The coefficients of `T_s T_s` on `T_s` and `1` are `a_s` and `b_s`, in the standard basis. -/
theorem standardBasis_simple_mul_self_coeff (i : B) {a c : R}
    (h : cs.standardBasis p (cs.simple i) * cs.standardBasis p (cs.simple i) =
      a • cs.standardBasis p (cs.simple i) + c • 1) : a = p.a i ∧ c = p.b i := by
  have hi : cs.simple i ≠ 1 := fun h1 => by
    have h2 := cs.length_simple i
    rw [h1, cs.length_one] at h2
    exact absurd h2 (by decide)
  rw [cs.standardBasis_simple_mul_self p i, ← cs.standardBasis_apply_one p] at h
  have h1 := congrArg (fun x => (cs.standardBasis p).repr x (cs.simple i)) h
  have h2 := congrArg (fun x => (cs.standardBasis p).repr x 1) h
  simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hi, Finsupp.single_eq_of_ne hi.symm,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- `T_s T_s = (q - 1) T_s + q` at a simple reflection `s`, in the standard basis over
`ℤ[q, q⁻¹]`. -/
theorem laurent_standardBasis_simple_mul_self (i : B) :
    cs.standardBasis (.laurent M) (cs.simple i) * cs.standardBasis (.laurent M) (cs.simple i) =
      (T 1 - 1 : ℤ[T;T⁻¹]) • cs.standardBasis (.laurent M) (cs.simple i) +
        (T 1 : ℤ[T;T⁻¹]) • 1 :=
  cs.standardBasis_simple_mul_self (.laurent M) i

/-- The coefficients of `T_s T_s` on `T_s` and `1` are `q - 1` and `q`, in the standard basis
over `ℤ[q, q⁻¹]`. -/
theorem laurent_standardBasis_simple_mul_self_coeff (i : B) {a c : ℤ[T;T⁻¹]}
    (h : cs.standardBasis (.laurent M) (cs.simple i) * cs.standardBasis (.laurent M) (cs.simple i) =
      a • cs.standardBasis (.laurent M) (cs.simple i) + c • 1) : a = T 1 - 1 ∧ c = T 1 :=
  cs.standardBasis_simple_mul_self_coeff (.laurent M) i h

/-- `(T_s - q)(T_s + 1) = 0` at a simple reflection `s` with parameters `a_s = q - 1`,
`b_s = q` over `ℤ[q, q⁻¹]`, in the standard basis. -/
theorem standardBasis_simple_quadratic (p : M.HeckeParameters ℤ[T;T⁻¹]) (i : B)
    (ha : p.a i = T 1 - 1) (hb : p.b i = T 1) :
    (cs.standardBasis p (cs.simple i) - algebraMap ℤ[T;T⁻¹] (cs.iwahoriHeckeAlgebra p) (T 1)) *
      (cs.standardBasis p (cs.simple i) + 1) = 0 := by
  have h := cs.standardBasis_simple_mul_self p i
  rw [sub_mul, mul_add, mul_add, mul_one, mul_one, h, ha, hb, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, sub_smul, one_smul]
  abel

end CoxeterSystem
