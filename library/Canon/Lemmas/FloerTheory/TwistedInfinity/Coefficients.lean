/-
Vectors of Laurent polynomials and their coefficients.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Generators
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Vectors of Laurent polynomials

A ring with an isomorphism `Φ : R ≃+* A[T;T⁻¹]` consists of the Laurent polynomials over `A`.

## Main definitions

* `FloerTheory.TwistedInfinity.constants Φ`: the constants.
* `FloerTheory.TwistedInfinity.laurentCoeff Φ n x`: the coefficients of a vector.

## Main results

* `FloerTheory.TwistedInfinity.exists_laurentCoeff`: coefficients can be prescribed.
-/

open Matrix Function LaurentPolynomial Filter

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {A R : Type*} [CommRing A] [CommRing R] (Φ : R ≃+* A[T;T⁻¹]) {G G' : Type*}

/-! ### Vectors of Laurent polynomials -/

/-- The constants of a ring of Laurent polynomials. -/
def constants : A →+* R := Φ.symm.toRingHom.comp C

/-- The coefficients of a vector of Laurent polynomials. -/
def laurentCoeff (n : ℤ) : (G → R) →+ (G → A) where
  toFun x g := (Φ (x g)).coeff n
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

variable {Φ}

/-- The coefficients of a multiple by a constant. -/
theorem coeff_C_mul (a : A) (f : A[T;T⁻¹]) (n : ℤ) : (C a * f).coeff n = a * f.coeff n := by
  rw [← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply, neg_zero, zero_add]

/-- The coefficients of a multiple by the variable. -/
theorem coeff_T_mul (f : A[T;T⁻¹]) (n : ℤ) : (T 1 * f).coeff n = f.coeff (n - 1) := by
  rw [T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_eq_sub]

theorem map_constants (a : A) : Φ (constants Φ a) = C a := Φ.apply_symm_apply _

/-- The coefficients of a multiple of a constant vector. -/
theorem laurentCoeff_smul_constants (f : R) (y : G → A) (n : ℤ) :
    laurentCoeff Φ n (f • constants Φ ∘ y) = (Φ f).coeff n • y := by
  ext g
  change (Φ (f * constants Φ (y g))).coeff n = (Φ f).coeff n * y g
  rw [map_mul, map_constants, mul_comm, coeff_C_mul, mul_comm]

/-- The coefficients of a multiple by a constant. -/
theorem laurentCoeff_constants_smul (a : A) (x : G → R) (n : ℤ) :
    laurentCoeff Φ n (constants Φ a • x) = a • laurentCoeff Φ n x := by
  ext g
  change (Φ (constants Φ a * x g)).coeff n = a * (Φ (x g)).coeff n
  rw [map_mul, map_constants, coeff_C_mul]

/-- The coefficients of a multiple by the variable. -/
theorem laurentCoeff_var_smul (x : G → R) (n : ℤ) :
    laurentCoeff Φ n (Φ.symm (T 1) • x) = laurentCoeff Φ (n - 1) x := by
  ext g
  change (Φ (Φ.symm (T 1) * x g)).coeff n = (Φ (x g)).coeff (n - 1)
  rw [map_mul, Φ.apply_symm_apply, coeff_T_mul]

/-- The coefficients of the value of a constant matrix. -/
theorem laurentCoeff_mulVec [Fintype G] (X : Matrix G' G A) (x : G → R) (n : ℤ) :
    laurentCoeff Φ n (X.map (constants Φ) *ᵥ x) = X *ᵥ laurentCoeff Φ n x := by
  ext g
  change (Φ (∑ i, constants Φ (X g i) * x i)).coeff n = ∑ i, X g i * (Φ (x i)).coeff n
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_constants, coeff_C_mul]

/-- Vectors with the same coefficients are equal. -/
theorem laurentCoeff_ext {x y : G → R} (h : ∀ n, laurentCoeff Φ n x = laurentCoeff Φ n y) :
    x = y := by
  ext g
  exact Φ.injective (LaurentPolynomial.ext fun n => congrFun (h n) g)

/-- Almost all coefficients are zero. -/
theorem eventually_laurentCoeff_eq_zero [Finite G] (x : G → R) :
    ∀ᶠ n in cofinite, laurentCoeff Φ n x = 0 := by
  have h (g : G) : ∀ᶠ n in cofinite, (Φ (x g)).coeff n = 0 :=
    (Φ (x g)).coeff.hasFiniteSupport
  exact (eventually_all.2 h).mono fun n hn => funext hn

/-- Coefficients can be prescribed. -/
theorem exists_laurentCoeff {P : ℤ → (G → A) → Prop} (h : ∀ n, ∃ y, P n y)
    (h₀ : ∀ᶠ n in cofinite, P n 0) : ∃ x : G → R, ∀ n, P n (laurentCoeff Φ n x) := by
  classical
  let y (n : ℤ) : G → A := if P n 0 then 0 else (h n).choose
  have hy (n : ℤ) : P n (y n) := by
    simp only [y]
    split
    · assumption
    · exact (h n).choose_spec
  have hf : (support y).Finite := h₀.subset fun n hn hP => hn (if_pos hP)
  refine ⟨fun g => Φ.symm (.ofCoeff (Finsupp.ofSupportFinite (fun n => y n g)
    (hf.subset fun n hn h => hn (congrFun h g)))), fun n => ?_⟩
  convert hy n
  ext g
  exact congrArg (fun f : A[T;T⁻¹] => f.coeff n) (Φ.apply_symm_apply _)

end FloerTheory.TwistedInfinity
