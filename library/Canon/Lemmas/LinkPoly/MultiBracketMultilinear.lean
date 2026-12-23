/-
The multi-bracket as a multilinear map.
-/
import Canon.Lemmas.LinkPoly.MultiBracket
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The multi-bracket as a multilinear map

## Main results

* `LinkPoly.exists_multilinearMap_multiBracket`: the multi-bracket is the multilinear map whose
  values on monomials are the Kauffman brackets of the cables.
-/

open Diagram LaurentPolynomial Polynomial

namespace LinkPoly

/-- **The multi-bracket of a diagram is the one multilinear map whose value on a family of monomials
`z ^ (k i)` is the Kauffman bracket of the cable with `k i` parallel copies of the component `i`.**
-/
theorem exists_multilinearMap_multiBracket (D : PD) :
    ∃ F : MultilinearMap ℤ[T;T⁻¹] (fun _ : D.Component => Polynomial ℤ[T;T⁻¹]) ℤ[T;T⁻¹],
      (∀ p, F p = multiBracket D p) ∧ ∀ G : MultilinearMap ℤ[T;T⁻¹]
        (fun _ : D.Component => Polynomial ℤ[T;T⁻¹]) ℤ[T;T⁻¹],
        G = F ↔ ∀ k : D.Component → ℕ,
          G (fun i => (X : Polynomial ℤ[T;T⁻¹]) ^ k i) = kauffmanBracket (D.cable k) := by
  classical
  refine ⟨⟨multiBracket D, fun p j a b => ?_, fun p j c a => ?_⟩, fun _ => rfl, fun G => ?_⟩
  · unfold multiBracket
    convert multiBracketAt_update_add _ D p j a b
  · unfold multiBracket
    rw [smul_eq_mul]
    convert multiBracketAt_update_smul _ D p j c a
  · refine ⟨fun h k => h ▸ multiBracketAt_monomial _ D k, fun h => MultilinearMap.ext fun p => ?_⟩
    have hp : p = fun i => ∑ k ∈ (p i).support, (p i).coeff k • (X : Polynomial ℤ[T;T⁻¹]) ^ k :=
      funext fun i => (p i).as_sum_support_C_mul_X_pow.trans
        (Finset.sum_congr rfl fun k _ => (Polynomial.smul_eq_C_mul _).symm)
    conv_lhs => rw [hp, MultilinearMap.map_sum_finset]
    exact Finset.sum_congr rfl fun m _ => by
      rw [MultilinearMap.map_smul_univ, h, smul_eq_mul]; rfl

end LinkPoly
