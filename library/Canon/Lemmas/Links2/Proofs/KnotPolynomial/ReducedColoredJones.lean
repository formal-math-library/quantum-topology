import Canon.Bridge.Proofs.KnotPolynomial.ColoredJones
import Canon.Lemmas.LinkPoly.ChebyshevCable
import Canon.Lemmas.LinkPoly.ColoredJonesRatio
import Canon.Lemmas.Links2.Proofs.KnotPolynomial.ColoredJones
import Canon.LinkPoly.ReducedColoredJones
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# The reduced coloured Jones polynomials of a diagram

The proofs divide the coloured Jones polynomial of an oriented code by its value on the round
circle. Officially the reduced polynomial `LinkPoly.reducedColoredJones` of colour `n + 1` of a
knot is a sum over the uniform cables of a diagram with the coefficients of the Chebyshev
polynomial `S_n`. For knots the two are equal. For links the polynomial of the proofs is, up to the
sign `(-1) ^ ((n - 1) * (k + 1))`, the official quotient `LinkPoly.coloredJonesRatio`.

## Main results

* `reducedColoredJones_eq`: planar codes of knots.
* `coloredJonesRatio_eq`: planar codes of links with `k` components.
* `reducedColoredJones_neg`: negative colours.
-/

namespace Published2.Links.KnotPolynomial

open _root_.Diagram PD LaurentPolynomial

/-- For a code with one component the official sum over the uniform cables is the official quotient
of the coloured Jones polynomial by that of the round circle. -/
theorem reducedColoredJones_eq_coloredJonesRatio (P : PD) (o : P.Orientation)
    (hP : Fintype.card P.Component = 1) (n : ℕ) :
    LinkPoly.reducedColoredJones P o n = LinkPoly.coloredJonesRatio P o (n + 1) := by
  have hA : LinkPoly.toRatFunc ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = RatFunc.X := by
    rw [IsUnit.unit_spec, LinkPoly.toRatFunc_T, zpow_one]
  have hw : LinkPoly.toRatFunc ((((-1 : ℤ[T;T⁻¹]ˣ) ^ (n + 1 - 1) *
      (isUnit_T (R := ℤ) 1).unit⁻¹ ^ ((n + 1) ^ 2 - 1)) ^ P.writhe o : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      ((-1) ^ n * RatFunc.X ^ (n ^ 2 + 2 * n)) ^ (-P.writhe o) := by
    have h1 : ∀ u : ℤ[T;T⁻¹]ˣ, ∀ z : ℤ, LinkPoly.toRatFunc ((u ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
        LinkPoly.toRatFunc (u : ℤ[T;T⁻¹]) ^ z := fun u z => by
      have := congrArg Units.val (map_zpow (Units.map LinkPoly.toRatFunc.toMonoidHom) u z)
      rwa [Units.val_zpow_eq_zpow_val] at this
    have h2 : (n + 1) ^ 2 - 1 = n ^ 2 + 2 * n := by
      rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, Nat.add_sub_cancel]
    have h3 : ((-1 : ℤ[T;T⁻¹]ˣ) ^ n)⁻¹ = (-1) ^ n := by rw [← inv_pow, inv_neg_one]
    rw [h2, Nat.add_sub_cancel, ← h3, inv_pow, ← mul_inv, inv_zpow', h1, Units.val_mul,
      map_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow, map_pow, hA]
    simp
  have h0 : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
  have key := LinkPoly.quantumFactor_mul_toRatFunc_eval_chebyshevS n
  rw [LinkPoly.eval_chebyshevS_loopValue, map_mul] at key
  have hS := (LinkPoly.qDegree_toRatFunc_sum_range_T (n + 1) n.succ_pos).1
  rw [h0] at hS
  have hε : LinkPoly.toRatFunc ((-1) ^ n) * LinkPoly.toRatFunc ((-1) ^ n) = 1 := by
    rw [← map_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, map_one]
  have hM : LinkPoly.multiBracketAt (isUnit_T (R := ℤ) 1).unit P
      (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)) =
      LinkPoly.multiBracket P fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (n : ℤ) := rfl
  unfold LinkPoly.reducedColoredJones LinkPoly.chebyshevBracket LinkPoly.unitBracket
  rw [LinkPoly.sum_range_coeff_chebyshevS_mul_toRatFunc_div P hP n, LinkPoly.coloredJonesRatio,
    LinkPoly.coloredJones, LinkPoly.coloredJonesAt_eq_multiBracketAt, h0, map_mul, map_mul, hP,
    LinkPoly.coloredJones_roundCircle, h0, hw, hM, mul_one, Nat.add_sub_cancel, eq_div_iff hS]
  generalize LinkPoly.toRatFunc (LinkPoly.multiBracket P _) = M
  generalize LinkPoly.toRatFunc ((-1) ^ n) = ε at key hε ⊢
  generalize LinkPoly.toRatFunc (∑ _ ∈ _, _) = S at key hS ⊢
  generalize ((-1) ^ n * RatFunc.X ^ (n ^ 2 + 2 * n) : RatFunc ℚ) ^ (-P.writhe o) = W
  linear_combination W * M * (ε * key) - W * M * ((-1) ^ ((n : ℤ) - 1) *
    ((RatFunc.X ^ 4 - RatFunc.X ^ (-4 : ℤ)) /
      (RatFunc.X ^ (2 * n + 2) - RatFunc.X ^ (-(2 * (n : ℤ) + 2)))) *
    (S / (-RatFunc.X ^ 2 - RatFunc.X ^ (-2 : ℤ)))) * hε

variable (D : Canon.LinkDiagram)

/-- **Reduced coloured Jones polynomials of links.** For a planar code with `k` components and a
natural colour `n` the official quotient of the coloured Jones polynomial of the labelled code read
from it by that of the round circle is `(-1) ^ ((n - 1) * (k + 1))` times the reduced polynomial of
the proofs. -/
theorem coloredJonesRatio_eq (h : D.IsPlanar) (n : ℕ) :
    LinkPoly.coloredJonesRatio (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) n =
      ((((n : ℤ) - 1) * (D.numComponents + 1)).negOnePow : ℤ) * D.reducedColoredJones n := by
  rw [LinkPoly.coloredJonesRatio, coloredJones_eq, Canon.LinkDiagram.reducedColoredJones,
    LinkPoly.intLaurentToRatFunc_eq_toRatFunc, LinkPoly.bracketQInt_eq_coloredJones_roundCircle,
    map_mul, mul_div_assoc]
  congr 1
  exact (congrArg LinkPoly.toRatFunc (eq_intCast C _)).trans (map_intCast _ _)

/-- **Reduced coloured Jones polynomials of knots.** For a planar code of a knot the reduced
polynomial of the proofs of colour `n + 1` is the official one of the labelled code read from
it. -/
theorem reducedColoredJones_eq (h : D.IsPlanar) (hD : D.IsKnotDiagram) (n : ℕ) :
    D.reducedColoredJones (n + 1 : ℕ) =
      LinkPoly.reducedColoredJones (ofUnoriented D.toUnorientedDiagram h)
        (ofLinkOrientation D h) n := by
  rw [reducedColoredJones_eq_coloredJonesRatio _ _ ((card_component_ofUnoriented D h).trans hD),
    coloredJonesRatio_eq, show D.numComponents = 1 from hD,
    Int.negOnePow_even _ ⟨((n + 1 : ℕ) : ℤ) - 1, by push_cast; ring⟩]
  simp

/-- The opposite colour gives `(-1) ^ (k + 1)` times the reduced polynomial of the proofs, `k` the
number of components; the colour `0` gives `0`. -/
theorem reducedColoredJones_neg (z : ℤ) :
    D.reducedColoredJones (-z) = (-1) ^ (D.numComponents + 1) * D.reducedColoredJones z := by
  rw [Canon.LinkDiagram.reducedColoredJones, coloredJones_neg, Canon.bracketQInt, Canon.qInt_neg,
    Canon.LinkDiagram.reducedColoredJones, Canon.bracketQInt, map_neg, div_neg, map_mul, pow_succ,
    mul_neg_one, neg_mul, mul_div_assoc]
  congr 2
  simp

end Published2.Links.KnotPolynomial
