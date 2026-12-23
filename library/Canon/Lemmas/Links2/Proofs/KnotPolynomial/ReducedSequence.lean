import Canon.Bridge.Proofs.KnotPolynomial.CodeCables
import Canon.Lemmas.LinkPoly.ChebyshevCable
import Canon.Lemmas.Links2.Proofs.Diagram.OrientedCode
import Canon.Lemmas.Links2.Proofs.KnotPolynomial.ReducedColoredJones
import Canon.LinkPoly.ReducedColoredJones
import Canon.Other.Proofs.KnotPolynomial.ReducedColoredJonesSequence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedConnected
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesDegree

/-!
# Reduced coloured Jones polynomials of knot diagrams

Officially the reduced coloured Jones polynomial of a knot diagram, `LinkPoly.reducedColoredJones`,
is computed from the brackets of the cables of the diagram and is a rational function of the bracket
variable `A`. The proofs divide the coloured Jones polynomial by that of the unknot, and speak of
the sequence `J` of Laurent polynomials in `q` which become these quotients at `q = A ^ 4`
(`Canon.LinkDiagram.IsReducedColoredJonesSequence`). For knots these are the same polynomials.

## Main results

* `Published2.Links.KnotPolynomial.reducedColoredJones_toLinkDiagram`: the two reduced polynomials
  are equal in every colour.
* `Published2.Links.KnotPolynomial.isReducedColoredJonesSequence_toLinkDiagram_iff`,
  `Published2.Links.KnotPolynomial.isReducedColoredJonesSequence_iff`: `J` is the reduced coloured
  Jones sequence of a knot diagram exactly when `J (n + 1)` at `q = A ^ 4` is the official
  polynomial of colour `n + 1` for all `n`, and `J 0 = 1`, `J (-n) = J n`.
-/

namespace Published2.Links.KnotPolynomial

open _root_.Diagram LaurentPolynomial Polynomial LinkPoly

variable (P : PD) (o : P.Orientation)

/-- **Reduced coloured Jones polynomials.** For a knot code the reduced coloured Jones polynomial of
colour `n + 1` computed from the cables of the code is that of its translation. -/
theorem reducedColoredJones_toLinkDiagram (hP : Fintype.card P.Component = 1) (n : ℕ) :
    LinkPoly.reducedColoredJones P o n = (P.toLinkDiagram o).reducedColoredJones (n + 1 : ℕ) := by
  rw [reducedColoredJones_eq_coloredJonesRatio P o hP]
  exact (cableBracketsAgree_toLinkDiagram P o).coloredJonesRatio_eq_of_knot
    (P.writhe_toLinkDiagram o).symm hP (n + 1)

/-- Reading a Laurent polynomial in `q` as one in `A` with `q = A ^ 4`, and then as a rational
function, is taking its value at `A ^ 4`. -/
theorem toRatFunc_qToBracketVariable (f : ℤ[T;T⁻¹]) :
    toRatFunc (Canon.LinkDiagram.qToBracketVariable f) = eval₂ (Int.castRingHom (RatFunc ℚ))
      (Units.mk0 (RatFunc.X ^ 4) (pow_ne_zero 4 RatFunc.X_ne_zero)) f := by
  have hT : ∀ k, Canon.LinkDiagram.qToBracketVariable (T k) = T (4 * k) := fun k => by
    rw [Canon.LinkDiagram.qToBracketVariable, AddMonoidAlgebra.mapDomainAlgHom_apply,
      LaurentPolynomial.T, AddMonoidAlgebra.mapDomain_single]
    rfl
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    simp only [map_mul, hT, toRatFunc_T, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
    congr 1
    · simp
    · simp [zpow_mul]

/-- **The reduced coloured Jones sequence** of a translated knot code: a symmetric function `J` of
the integers with `J 0 = 1` is the reduced coloured Jones sequence exactly when for every `n` the
Laurent polynomial `J (n + 1)` in `q`, at `q = A ^ 4`, is the reduced coloured Jones polynomial of
colour `n + 1` of the code. -/
theorem isReducedColoredJonesSequence_toLinkDiagram_iff (hP : Fintype.card P.Component = 1)
    (J : ℤ → ℤ[T;T⁻¹]) :
    (P.toLinkDiagram o).IsReducedColoredJonesSequence J ↔
      (∀ n, J (-n) = J n) ∧ J 0 = 1 ∧ ∀ n : ℕ, LinkPoly.reducedColoredJones P o n =
        eval₂ (Int.castRingHom (RatFunc ℚ))
          (Units.mk0 (RatFunc.X ^ 4) (pow_ne_zero 4 RatFunc.X_ne_zero)) (J (n + 1)) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have key : ∀ n : ℕ, (P.toLinkDiagram o).coloredJones (n + 1 : ℕ) =
      Canon.bracketQInt (n + 1 : ℕ) * Canon.LinkDiagram.qToBracketVariable (J (n + 1)) ↔
      LinkPoly.reducedColoredJones P o n = eval₂ (Int.castRingHom (RatFunc ℚ))
          (Units.mk0 (RatFunc.X ^ 4) (pow_ne_zero 4 RatFunc.X_ne_zero)) (J (n + 1)) := fun n => by
    rw [reducedColoredJones_toLinkDiagram P o hP, ← toRatFunc_qToBracketVariable,
      Canon.LinkDiagram.reducedColoredJones, intLaurentToRatFunc_eq_toRatFunc, div_eq_iff,
      ← map_mul, toRatFunc_inj, mul_comm]
    exact toRatFunc_ne_zero (Canon.bracketQInt_ne_zero (Nat.le_add_left 1 n))
  exact ⟨fun h n => (key n).1 (h (n + 1) (Nat.le_add_left 1 n)), fun h N hN => by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact (key n).2 (h n)⟩

/-- **The reduced coloured Jones sequence** of any planar knot diagram, in terms of the official
reduced coloured Jones polynomials of the code read from the diagram. -/
theorem isReducedColoredJonesSequence_iff {D : Canon.LinkDiagram} (h : D.IsPlanar)
    (hK : D.IsKnotDiagram) (J : ℤ → ℤ[T;T⁻¹]) :
    D.IsReducedColoredJonesSequence J ↔ (∀ n, J (-n) = J n) ∧ J 0 = 1 ∧
      ∀ n : ℕ, LinkPoly.reducedColoredJones (PD.ofUnoriented D.toUnorientedDiagram h)
          (PD.ofLinkOrientation D h) n =
        eval₂ (Int.castRingHom (RatFunc ℚ))
          (Units.mk0 (RatFunc.X ^ 4) (pow_ne_zero 4 RatFunc.X_ne_zero)) (J (n + 1)) := by
  have hP : Fintype.card (PD.ofUnoriented D.toUnorientedDiagram h).Component = 1 := by
    rw [Fintype.card_congr (PD.componentEquiv _ (PD.ofLinkOrientation D h)),
      Published3.Links.toLinkDiagram_ofUnoriented _ h, Canon.LinkDiagram.card_component]
    exact hK
  rw [← isReducedColoredJonesSequence_toLinkDiagram_iff _ _ hP,
    Published3.Links.toLinkDiagram_ofUnoriented _ h]

end Published2.Links.KnotPolynomial
