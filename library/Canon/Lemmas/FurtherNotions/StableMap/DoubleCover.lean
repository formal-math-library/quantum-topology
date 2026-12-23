import Canon.Lemmas.FurtherNotions.StableMap.LineGluing
import Canon.Lemmas.FurtherNotions.StableMap.SquareRoot
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Double covers of the projective line

## Main definitions

* `FurtherNotions.StableMap.doubleCover`: the double cover of the projective line that is branched over
  the zeros of a polynomial.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial LaurentPolynomial
open scoped QuadraticAlgebra

namespace FurtherNotions.StableMap

/-- The reversed polynomial in the inverse coordinate. -/
theorem invert_toLaurent_reflect {R : Type u} [CommRing R] {N : ℕ} {b : R[X]}
    (hb : b.natDegree ≤ N) : invert (toLaurent (b.reflect N)) = toLaurent b * T (-N) := by
  refine Polynomial.induction_with_natDegree_le
    (fun b => invert (toLaurent (b.reflect N)) = toLaurent b * T (-N)) N (by simp)
    (fun n r _ hn => ?_) (fun p q _ _ hp hq => ?_) b hb
  · rw [reflect_C_mul_X_pow, revAt_le hn, toLaurent_C_mul_X_pow, toLaurent_C_mul_X_pow,
      map_mul, invert_C, invert_T, mul_assoc, ← T_add, Nat.cast_sub hn, neg_sub, sub_eq_add_neg]
  · rw [reflect_add, map_add, map_add, map_add, add_mul, hp, hq]

/-- A localization followed by an isomorphism is a localization. -/
theorem isLocalization_away_comp {P Q Q' : Type u} [CommRing P] [CommRing Q] [CommRing Q'] {x : P}
    {f : P →+* Q} (h : letI := f.toAlgebra; IsLocalization.Away x Q) (e : Q ≃+* Q') :
    letI := ((e : Q →+* Q').comp f).toAlgebra; IsLocalization.Away x Q' := by
  let := f.toAlgebra
  let := ((e : Q →+* Q').comp f).toAlgebra
  exact IsLocalization.isLocalization_of_algEquiv _ { e with commutes' := fun _ => rfl }

/-- Laurent polynomials are a localization of the polynomials. -/
theorem isLocalization_toLaurent (R : Type u) [CommRing R] :
    letI := (toLaurent (R := R)).toAlgebra; IsLocalization.Away (X : R[X]) R[T;T⁻¹] := by
  have : algebraPolynomial R = (toLaurent (R := R)).toAlgebra :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [← this]
  infer_instance

variable (k : Type u) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]

variable {m : ℕ} {b : R[X]} (hb : b.natDegree ≤ 2 * m)

/-- The inclusion of the polynomials in the Laurent polynomials, written as the condition on `b`
under which it extends to the algebras with a square root, the factor of the roots being `1`. -/
theorem toLaurentAlg_eq : (toLaurentAlg.restrictScalars k) b = toLaurent b * 1 ^ 2 := by
  simp

include hb in
/-- The inclusion of the polynomials in the inverse coordinate takes the reversed polynomial to `b`
times the square of `T (-m)`, the condition under which it extends to the algebras with a square
root. -/
theorem invert_toLaurentAlg_eq : ((invert.toAlgHom.comp toLaurentAlg).restrictScalars k)
    (b.reflect (2 * m)) = toLaurent b * T (-m) ^ 2 := by
  refine (invert_toLaurent_reflect hb).trans ?_
  rw [T_pow]
  push_cast
  rw [mul_neg]

/-- The double cover of the projective line given by the square root of a polynomial `b` of degree
at most `2 * m`. -/
def doubleCover : LineGluing k where
  A i := SqrtAlgebra R[X] (![b, b.reflect (2 * m)] i)
  L := SqrtAlgebra R[T;T⁻¹] (toLaurent b)
  res
    | 0 => SqrtAlgebra.map _ (toLaurentAlg_eq k)
    | 1 => SqrtAlgebra.map _ (invert_toLaurentAlg_eq k hb)
  coord _ := algebraMap R[X] _ X
  isLocalization
    | 0 => SqrtAlgebra.isLocalization_map _ _ isUnit_one X (isLocalization_toLaurent R)
    | 1 => SqrtAlgebra.isLocalization_map _ _ (isUnit_T _) X
        (isLocalization_away_comp (isLocalization_toLaurent R) invert.toRingEquiv)
  mul_eq_one := by
    refine (congrArg₂ _ (SqrtAlgebra.map_algebraMap _ _ _)
      (SqrtAlgebra.map_algebraMap _ _ _)).trans ((map_mul _ _ _).symm.trans ?_)
    change algebraMap _ _ (toLaurent X * invert (toLaurent X)) = _
    rw [toLaurent_X, invert_T, ← T_add, add_neg_cancel, T_zero, map_one]

/-- The restriction of functions from a chart of a double cover to the overlap is injective. -/
theorem injective_res : ∀ i, Function.Injective ((doubleCover k hb).res i)
  | 0 => SqrtAlgebra.map_injective _ (toLaurentAlg_eq k) toLaurent_injective isUnit_one
  | 1 => SqrtAlgebra.map_injective _ (invert_toLaurentAlg_eq k hb)
      (invert.injective.comp toLaurent_injective) (isUnit_T _)

end FurtherNotions.StableMap
