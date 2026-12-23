/-
The polynomial of Kauffman's skein-template algorithm satisfies the HOMFLY-PT relations.
-/
import Canon.Lemmas.LinkPoly.HomflyTemplate
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.Diagram.SkeinTriples
import Canon.Lemmas.Diagram.PlanarResolve

/-!
# The skein-template polynomial satisfies the HOMFLY-PT relations

The relations `LinkPoly.IsHomflyPT` constrain a function on oriented diagrams only on the planar
codes, so every function that agrees on the planar codes with a function satisfying them satisfies
them too.  With `LinkPoly.Template.sum_leaves_eq_homflyValue` this shows that the sum of the
terms of the leaves of the skein-template walk, for any numbering of the arcs, is invariant under
the Reidemeister moves, is `1` on the round circle and satisfies the skein relation.

## Main statements

* `LinkPoly.IsHomflyPT.of_eq_of_isPlanar`: the relations depend only on the values on planar
  codes.
* `LinkPoly.Template.isHomflyPT_of_eq_sum_leaves`: a function that is given on the planar codes
  by the skein-template walk satisfies the HOMFLY-PT relations with the parameters `a` and `z`.
-/

namespace LinkPoly

open Diagram PD

section Congr

variable {R : Type*} [CommRing R]

/-- The relations of the HOMFLY-PT polynomial constrain a function only on the planar codes: a
function that takes, on every planar code, the value of a function satisfying the relations
satisfies them too. -/
theorem IsHomflyPT.of_eq_of_isPlanar {a : Rˣ} {z : R} {P Q : (Σ D : PD, D.Orientation) → R}
    (hQ : IsHomflyPT a z Q) (h : ∀ X : Σ D : PD, D.Orientation, X.1.IsPlanar → P X = Q X) :
    IsHomflyPT a z P where
  invariant D D' _ _ hm := by
    rw [h D D.1.isPlanar, h D' D'.1.isPlanar]
    exact hQ.invariant D D' Fact.out Fact.out hm
  unknot D h0 h1 := by
    rw [h D (D.1.isPlanar_of_numCrossings_eq_zero h0)]
    exact hQ.unknot D h0 h1
  skein Dp Dm D0 _ ht := by
    rw [h Dp Dp.1.isPlanar, h Dm Dm.1.isPlanar, h D0 D0.1.isPlanar]
    exact hQ.skein Dp Dm D0 Fact.out ht

end Congr

namespace Template

open LaurentPolynomial

/-- **The skein-template polynomial satisfies the HOMFLY-PT relations.**  Let `a` be the unit of
the ring of Laurent polynomials in `z` over the Laurent polynomials in `a` whose value is the
variable `a`, and let `P` be a function on oriented diagrams whose value on every planar code is
the sum of the terms `(-1) ^ t₋ * z ^ t * a ^ w * δ ^ (c - 1)`, with `δ = (a - a⁻¹) * z⁻¹`, of the
leaves of the skein-template walk for some numbering of the arcs, which may depend on the
diagram.  Then `P` is invariant under relabellings and Reidemeister moves, takes the value `1` on
the round circle and satisfies the skein relation `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`. -/
theorem isHomflyPT_of_eq_sum_leaves {a : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (ha : (a : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1))
    {P : (Σ D : PD, D.Orientation) → LaurentPolynomial (LaurentPolynomial ℤ)}
    (h : ∀ X : Σ D : PD, D.Orientation, X.1.IsPlanar → ∃ ord : List X.1.Dart,
      P X = ((leaves X.1 X.2 ord).map fun l =>
        (-1) ^ l.2.1 * T (l.1 : ℤ) * C (T l.2.2.1 : LaurentPolynomial ℤ) *
          (C (T 1 - T (-1) : LaurentPolynomial ℤ) * T (-1)) ^ (l.2.2.2 - 1)).sum) :
    IsHomflyPT a (T 1) P := by
  have h1 : (a : LaurentPolynomial (LaurentPolynomial ℤ)) * C (T (-1)) = 1 := by
    rw [ha, ← map_mul, ← T_add]
    simp
  have hinv : ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) = C (T (-1)) :=
    Units.inv_eq_of_mul_eq_one_right h1
  have hδ : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * (C (T 1 - T (-1)) * T (-1)) =
      (a : LaurentPolynomial (LaurentPolynomial ℤ)) -
        ((a⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
          LaurentPolynomial (LaurentPolynomial ℤ)) := by
    rw [ha, hinv, mul_left_comm, ← T_add, map_sub]
    simp
  refine (Descent.isHomflyPT_homflyValue a (T 1) (C (T 1 - T (-1)) * T (-1)) hδ).of_eq_of_isPlanar
    fun X hX => ?_
  obtain ⟨ord, hord⟩ := h X hX
  rw [hord]
  exact sum_leaves_eq_homflyValue ha X.1 X.2 hX ord

end Template

end LinkPoly
