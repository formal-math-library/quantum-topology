/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LinkPoly.Mutation.Polynomials

/-!
# The Kauffman polynomial on every diagram

The Kauffman polynomial of a link is computed from any of its diagrams and from any function on
diagrams with the properties of Kauffman's invariant of regular isotopy.

## Main result

* `Knot.Link.kauffmanPolynomial_eq_writhe_mul`
-/

open LaurentPolynomial LinkPoly
open scoped Manifold

namespace Knot.Link

/-- **The Kauffman polynomial is `a` to minus the writhe times the invariant of regular isotopy**,
on every diagram of the link. -/
theorem kauffmanPolynomial_eq_writhe_mul {n : ℕ} (hn : n ≠ 0)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {D : Diagram.PD} {o : D.Orientation}
    (h : D.IsDiagramOf o L) {Λ : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹]}
    (hΛ : IsKauffmanLambda kauffmanA (T 1) Λ) :
    L.kauffmanPolynomial = (kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) * Λ D := by
  have hpos : 0 < D.numCrossings + D.loops := by
    by_contra hc
    refine hn (h.numComponents_eq.symm.trans ((Diagram.PD.numComponents_eq_zero_iff _).2 ⟨?_, ?_⟩))
      <;> omega
  have hδ : (T 1 : ℤ[T;T⁻¹][T;T⁻¹]) * ((T (-1) * (kauffmanA.1 + kauffmanA⁻¹.1) - 1) + 1) =
      kauffmanA.1 + kauffmanA⁻¹.1 := by
    rw [sub_add_cancel, ← mul_assoc, ← T_add, add_neg_cancel, T_zero, one_mul]
  rw [kauffmanPolynomial_eq_value hδ hn (isotopic_toSphere_iff.2 (.refl L)) h,
    hΛ.eq_of_isPlanar (isUnit_T 1).isRegular.left (isKauffmanLambda_value _ _ _ hδ) D h.isPlanar
      hpos]

end Knot.Link
