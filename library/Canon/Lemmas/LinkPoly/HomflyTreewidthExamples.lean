import Canon.Complexity.Encoding
import Canon.LinkPoly.HomflyPolynomial
import Canon.Lemmas.Complexity.Words
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Homfly.LaurentList
import Mathlib.Tactic

/-!
# A chain of three crossings, and two words of polynomials

For the tests of the problem of computing the HOMFLY-PT polynomial parameterised by treewidth:

* `LinkPoly.HomflyExample.chain`: a diagram of the unknot with three crossings in a row, a
  circle twisted three times.  Consecutive crossings are joined by two arcs, and an arc at each
  end returns to its crossing, so the graph of the diagram is a path with doubled edges and a
  loop at each end.
* the HOMFLY-PT polynomial of the round circle and of the chain is `1`;
* the words that write the polynomials `1` and `δ = (a - a⁻¹) z⁻¹`.
-/

namespace LinkPoly

namespace HomflyExample

open Diagram Computability LaurentPolynomial

/-- The arcs of the chain of three crossings.  At each crossing the darts `0`, `1`, `2`, `3` point
to the upper right, the upper left, the lower left and the lower right.  Two arcs join each
crossing to the next one on its right, one arc joins the two left darts of the first crossing and
one arc the two right darts of the last crossing. -/
def chainEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (1, 1)
  | (0, 1) => (0, 2)
  | (0, 2) => (0, 1)
  | (0, 3) => (1, 2)
  | (1, 0) => (2, 1)
  | (1, 1) => (0, 0)
  | (1, 2) => (0, 3)
  | (1, 3) => (2, 2)
  | (2, 0) => (2, 3)
  | (2, 1) => (1, 0)
  | (2, 2) => (1, 3)
  | (2, 3) => (2, 0)

/-- The chain of three crossings is drawn in the plane. -/
instance isPlanarPairing_chainEdge : Fact (IsPlanarPairing chainEdge) := ⟨by decide⟩

/-- A diagram of the unknot with three crossings in a row: a circle twisted three times. -/
def chain : PD :=
  ⟨3, chainEdge, by decide, by decide, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- An orientation of the chain of three crossings, by the list of the darts at which the strand
leaves the crossings. -/
def chainO : chain.Orientation :=
  ⟨fun d : Fin 3 × ZMod 4 => decide (d ∈ [(0, 0), (0, 1), (1, 2), (1, 3), (2, 0), (2, 1)]),
    by decide, by decide, fun i => i.elim0⟩

/-- The round circle has the HOMFLY-PT polynomial `1`. -/
theorem homflyPT_loops_one : homflyPT (loops 1) (loopsO 1) = 1 := by
  have h : skeinTemplateLeaves (loops 1) (loopsO 1) [] = [(0, 0, 0, 1)] := by decide
  rw [homflyPT, skeinTemplateSum, h]
  exact LaurentList.sum_terms_eq (m := [(0, 0, 1)]) (-1) 1 (-1) (-1) (fun c => c - 1) (by simp)
    (by decide) (by simp [LaurentList.interp, LaurentList.mono_eq])

/-- The chain of three crossings, a diagram of the unknot, has the HOMFLY-PT polynomial `1`: the
terms `a²` and `-z a δ` of the two leaves of its decision tree add up to `1`. -/
theorem homflyPT_chain : homflyPT chain chainO = 1 := by
  have h : skeinTemplateLeaves chain chainO [] = [(0, 0, 2, 1), (1, 1, 1, 2)] := by decide
  rw [homflyPT, skeinTemplateSum, h]
  exact LaurentList.sum_terms_eq (m := [(0, 0, 1)]) (-1) 1 (-1) (-1) (fun c => c - 1) (by simp)
    (by decide) (by simp [LaurentList.interp, LaurentList.mono_eq])

/-- The monomial list of a polynomial that is written as a sum of terms `dⱼ z^(mⱼ)` with
strictly increasing exponents `mⱼ`, each `dⱼ` a non-empty sum of terms `c a^i` with strictly
increasing exponents `i` and non-zero coefficients `c`: the triples `mⱼ, i, c` in the order in
which they are given. -/
theorem monomialList_sum_terms (L : List (ℤ × List (ℤ × ℤ)))
    (hr : (L.map Prod.fst).Pairwise (· < ·))
    (hs : ∀ q ∈ L, (q.2.map Prod.fst).Pairwise (· < ·))
    (hc : ∀ q ∈ L, ∀ m ∈ q.2, m.2 ≠ 0) (hne : ∀ q ∈ L, q.2 ≠ []) :
    Complexity.monomialList
        (L.map fun q => C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum =
      L.flatMap fun q => q.2.flatMap fun m => [q.1, m.1, m.2] := by
  have h := AddMonoidAlgebra.flatMap_sort_support_sum_map_single (R := ℤ) (· ≤ ·) (· ≤ ·)
    (fun j i c => [j, i, c]) L (hr.imp le_of_lt) (hr.imp ne_of_lt)
    (fun q hq => (hs q hq).imp le_of_lt) (fun q hq => (hs q hq).imp ne_of_lt) hc hne
  have e1 : ∀ c i : ℤ, (C c * T i : LaurentPolynomial ℤ) = AddMonoidAlgebra.single i c :=
    fun c i => (single_eq_C_mul_T c i).symm
  have e2 : ∀ (d : LaurentPolynomial ℤ) (j : ℤ),
      (C d * T j : LaurentPolynomial (LaurentPolynomial ℤ)) = AddMonoidAlgebra.single j d :=
    fun d j => (single_eq_C_mul_T d j).symm
  simp only [e1, e2]
  exact h

/-- The constant polynomial `1` is written `00,00,01,`. -/
theorem monomialCode_one :
    Complexity.monomialCode 1 = [Γ'.bit false, Γ'.bit false, Γ'.comma, Γ'.bit false,
      Γ'.bit false, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  have h := monomialList_sum_terms [(0, [(0, 1)])] (by decide) (by decide) (by decide)
    (by decide)
  have e : (1 : LaurentPolynomial (LaurentPolynomial ℤ)) =
      ([((0 : ℤ), [((0 : ℤ), (1 : ℤ))])].map fun q =>
        C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum := by
    simp
  rw [Complexity.monomialCode, e, h]
  decide

/-- The polynomial `δ = (a - a⁻¹) z⁻¹` is written `11,11,11,11,01,01,`: the monomial `-a⁻¹ z⁻¹`
and then the monomial `a z⁻¹`. -/
theorem monomialCode_delta :
    Complexity.monomialCode (C (T 1 - T (-1)) * T (-1)) =
      [Γ'.bit true, Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit true, Γ'.bit true, Γ'.comma, Γ'.bit true, Γ'.bit true, Γ'.comma,
       Γ'.bit false, Γ'.bit true, Γ'.comma, Γ'.bit false, Γ'.bit true, Γ'.comma] := by
  have h := monomialList_sum_terms [(-1, [(-1, -1), (1, 1)])] (by decide) (by decide)
    (by decide) (by decide)
  have e : (C (T 1 - T (-1)) * T (-1) : LaurentPolynomial (LaurentPolynomial ℤ)) =
      ([((-1 : ℤ), [((-1 : ℤ), (-1 : ℤ)), (1, 1)])].map fun q =>
        C (q.2.map fun m => C m.2 * T m.1).sum * T q.1).sum := by
    simp [sub_eq_neg_add]
  rw [Complexity.monomialCode, e, h]
  decide

end HomflyExample

end LinkPoly
