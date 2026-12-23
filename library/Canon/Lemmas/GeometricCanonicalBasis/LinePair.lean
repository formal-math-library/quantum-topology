import Canon.Lemmas.GeometricCanonicalBasis.LineIdempotent
import Mathlib.AlgebraicGeometry.Scheme

/-!
# Pairs of lines in a plane

A decomposition of a plane into two lines is a pair of orthogonal idempotent matrices of rank one
whose sum is a given idempotent matrix.

## Main definitions

* `IsLinePair`: decompositions of a plane into two lines.
* `IsLinePairScheme`: the scheme of these decompositions.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ι : Type*} [Fintype ι]

/-- The image of the matrix `e` is the sum of the lines `a` and `b`. -/
structure IsLinePair {R : Type*} [CommRing R] (e a b : Matrix ι ι R) : Prop where
  isLine_left : IsLine a
  isLine_right : IsLine b
  mul_eq_zero : a * b = 0
  mul_eq_zero' : b * a = 0
  add_eq : a + b = e

/-- The image of a pair of lines under a homomorphism of rings. -/
theorem IsLinePair.map {R S : Type*} [CommRing R] [CommRing S] {e a b : Matrix ι ι R}
    (h : IsLinePair e a b) (φ : R →+* S) : IsLinePair (e.map φ) (a.map φ) (b.map φ) where
  isLine_left := h.isLine_left.map φ
  isLine_right := h.isLine_right.map φ
  mul_eq_zero := by rw [← Matrix.map_mul, h.mul_eq_zero, Matrix.map_zero _ (map_zero φ)]
  mul_eq_zero' := by rw [← Matrix.map_mul, h.mul_eq_zero', Matrix.map_zero _ (map_zero φ)]
  add_eq := by rw [← Matrix.map_add _ (map_add φ), h.add_eq]

section

variable {R : Type*} [CommRing R] {e a b : Matrix ι ι R}

/-- Exchange of the two lines. -/
theorem IsLinePair.symm (h : IsLinePair e a b) : IsLinePair e b a :=
  ⟨h.isLine_right, h.isLine_left, h.mul_eq_zero', h.mul_eq_zero, (add_comm _ _).trans h.add_eq⟩

/-- The projection to the sum fixes the first line. -/
theorem IsLinePair.mul_left (h : IsLinePair e a b) : e * a = a := by
  rw [← h.add_eq, add_mul, h.isLine_left.mul_self, h.mul_eq_zero', add_zero]

/-- The projection to the first line kills the complement of the sum. -/
theorem IsLinePair.mul_right (h : IsLinePair e a b) : a * e = a := by
  rw [← h.add_eq, mul_add, h.isLine_left.mul_self, h.mul_eq_zero, add_zero]

end

/-- `f` and `f'` are the universal pair of lines with sum `e` on schemes over `S`. -/
structure IsLinePairScheme {S X : Scheme.{u}} (e : Matrix ι ι Γ(S, ⊤)) (q : X ⟶ S)
    (f f' : Matrix ι ι Γ(X, ⊤)) : Prop where
  isLinePair : IsLinePair (e.map q.appTop) f f'
  existsUnique ⦃T : Scheme.{u}⦄ (t : T ⟶ S) {a b : Matrix ι ι Γ(T, ⊤)}
    (h : IsLinePair (e.map t.appTop) a b) :
      ∃! m : T ⟶ X, m ≫ q = t ∧ f.map m.appTop = a ∧ f'.map m.appTop = b

end ComparisonTheorems.GeometricCanonicalBasis
