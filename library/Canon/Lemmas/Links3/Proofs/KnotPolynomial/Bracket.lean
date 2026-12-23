import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Diagram.TuraevGenus.Bracket
import Canon.LinkPoly.Jones
import Canon.LinkPoly.NormalisedBracket
import Canon.LinkPoly.UnnormalizedJones
import Canon.Lemmas.LinkPoly.Iso
import Canon.Other.Proofs.KnotPolynomial.KhovanovBracket
import Canon.Other.Proofs.Lemmas.KnotPolynomial.StateSum

/-!
# The state sums of the two codes of link diagrams

A planar code `D : Canon.UnorientedDiagram` is read as the official code `PD.ofUnoriented D h`.
Sets of crossings go to states with as many circles, so the state sums of the two codes agree: the
Kauffman bracket in its two normalisations, the bracket in the variable `q` and, with the signs of
the crossings, the Jones polynomial.

The polynomials of `Canon.UnorientedDiagram` are defined for every code, planar or not; the
official ones are their restrictions to the planar codes.

## Main results

* `Published3.Links.Bracket.kauffmanBracket_ofUnoriented`, `kauffmanBracket_toUnoriented`: the
  Kauffman brackets agree.
* `Published3.Links.Bracket.qBracket_ofUnoriented`: the brackets in the variable `q` agree;
  `kauffmanBracket_ofUnoriented_eq_khovanovBracket` gives the change of variable.
* `Published3.Links.Bracket.unitCircleBracket_ofUnoriented`, `jones_ofLinkOrientation`: so do the
  bracket with value one on a circle and the Jones polynomial.
* `Published3.Links.Bracket.normalisedKauffmanBracket_eq_circleValue_mul`: the official normalised
  bracket is `δ` times the Jones polynomial in the variable `A`, except for the empty diagram,
  where both are one.
-/

noncomputable section

open LaurentPolynomial

namespace Published3.Links.Bracket

open Diagram Diagram.PD

section Unoriented

variable (D : Canon.UnorientedDiagram) (h : D.IsPlanar)

/-- A sum over the states of the official code, of a function of the numbers of the two kinds of
smoothings and of the number of circles, is the sum over the sets of crossings. -/
theorem sum_state_ofUnoriented {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → ℕ → M) :
    ∑ s : (ofUnoriented D h).State, f (Finset.univ.filter fun c => s c = false).card
        (Finset.univ.filter fun c => s c = true).card ((ofUnoriented D h).numCircles s) =
      ∑ B : Finset (Fin D.numCrossings), f (D.numCrossings - B.card) B.card (D.stateCircles B) := by
  let e : (Fin D.numCrossings → Bool) ≃ Finset (Fin D.numCrossings) :=
    { toFun := trueSet
      invFun := fun B c => decide (c ∈ B)
      left_inv := fun s => funext fun c => by simp [trueSet]
      right_inv := trueSet_decide_mem }
  refine Fintype.sum_equiv e _ _ fun s => ?_
  have hf : (Finset.univ.filter fun c : Fin D.numCrossings => s c = false).card =
      D.numCrossings - (trueSet s).card := by
    have hc : (Finset.univ.filter fun c : Fin D.numCrossings => s c = false) = (trueSet s)ᶜ := by
      ext c
      simp [trueSet]
    rw [hc, Finset.card_compl, Fintype.card_fin]
  exact congr (congrArg (fun a => f a (trueSet s).card) hf) (numCircles_ofUnoriented D h s)

/-- **The Kauffman brackets agree**: the official bracket of the official code read from a planar
code is the bracket of the planar code. -/
theorem kauffmanBracket_ofUnoriented :
    LinkPoly.kauffmanBracket (ofUnoriented D h) = D.kauffmanBracket := by
  refine (sum_state_ofUnoriented D h fun a b c => ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) ^ a *
    (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ b *
    (-((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) ^ 2 -
      (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) ^ c).trans ?_
  refine Finset.sum_congr rfl fun B _ => ?_
  have hB : B.card ≤ D.numCrossings := by simpa using B.card_le_univ
  rw [LinkPoly.unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec, T_pow, T_pow, T_pow, T_pow, ← T_add,
    Canon.circleValue]
  push_cast [hB]
  ring_nf

/-- **The Kauffman brackets agree**: the bracket of an official code is the bracket of the planar
code read from it, with the over strands on the odd slots. -/
theorem kauffmanBracket_toUnoriented (P : PD) :
    P.toUnoriented.kauffmanBracket = LinkPoly.kauffmanBracket P :=
  (kauffmanBracket_ofUnoriented P.toUnoriented P.isPlanar_toUnoriented).symm.trans
    (LinkPoly.kauffmanBracket_eq_of_iso P.iso_ofUnoriented_toUnoriented)

/-- **The Kauffman brackets with value one on a circle agree.** -/
theorem unitCircleBracket_ofUnoriented :
    LinkPoly.unitCircleBracket (ofUnoriented D h) = D.reducedKauffmanBracket := by
  refine (sum_state_ofUnoriented D h fun a b c =>
    T ((a : ℤ) - (b : ℤ)) * (-T 2 - T (-2)) ^ (c - 1)).trans ?_
  refine Finset.sum_congr rfl fun B _ => ?_
  have hB : B.card ≤ D.numCrossings := by simpa using B.card_le_univ
  rw [Canon.circleValue]
  push_cast [hB]
  ring_nf

/-- **The brackets in the variable `q` agree.** -/
theorem qBracket_ofUnoriented : LinkPoly.qBracket (ofUnoriented D h) = D.khovanovBracket := by
  refine (sum_state_ofUnoriented D h fun _ b c => (-((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹])) ^ b *
    (((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) +
      (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ c).trans ?_
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [LinkPoly.unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec, neg_pow, T_pow, mul_one]

/-- **The bracket in the variable `q` and the official Kauffman bracket**: substitute `-A ^ (-2)`
for `q` and multiply by `A ^ n`, where `n` is the number of crossings. -/
theorem kauffmanBracket_ofUnoriented_eq_khovanovBracket :
    LinkPoly.kauffmanBracket (ofUnoriented D h) = T D.numCrossings *
      eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) (-2)).unit) D.khovanovBracket := by
  have hu : ((-(isUnit_T (R := ℤ) (-2)).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T (-2) := rfl
  have hi : (((-(isUnit_T (R := ℤ) (-2)).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = -T 2 :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hu, neg_mul_neg, ← T_add]; rfl)
  have h1 : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) (-2)).unit) (T 1) =
      -T (-2) := by
    rw [eval₂_T, zpow_one, hu]
  have h2 : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) (-2)).unit) (T (-1)) =
      -T 2 := by
    rw [eval₂_T, zpow_neg_one, hi]
  rw [kauffmanBracket_ofUnoriented, Canon.UnorientedDiagram.khovanovBracket, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  have hT : (T (B.card : ℤ) : ℤ[T;T⁻¹]) = T 1 ^ B.card := by rw [T_pow, mul_one]
  rw [map_mul, map_mul, map_pow, map_pow, map_add, map_neg, map_one, hT, map_pow, h1, h2, ← mul_pow,
    neg_mul_neg, one_mul, T_pow, ← mul_assoc, ← T_add, Canon.circleValue]
  ring_nf

end Unoriented

section Oriented

/-- **The Jones polynomials agree**: the official Jones polynomial of the oriented official code
read from a planar oriented code is the Jones polynomial of the latter. -/
theorem jones_ofLinkOrientation (D : Canon.LinkDiagram) (h : D.IsPlanar) :
    LinkPoly.jones (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h) =
      D.jonesPolynomial := by
  have hn : D.numPositive + D.numNegative = D.numCrossings := by
    simpa [Canon.LinkDiagram.numPositive, Canon.LinkDiagram.numNegative, Bool.not_eq_true] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun c => D.isPositive c = true)
  have hs : (-1 : ℤ[T;T⁻¹]) ^ D.numCrossings = C ((D.writhe.negOnePow : ℤˣ) : ℤ) := by
    have hw : D.writhe.negOnePow = (D.numCrossings : ℤ).negOnePow :=
      Int.negOnePow_eq_iff _ _ |>.2 ⟨-D.numNegative, by rw [D.writhe_eq_sub, ← hn]; push_cast; ring⟩
    rw [hw, Int.negOnePow_def, zpow_natCast]
    simp
  rw [LinkPoly.jones, LinkPoly.jonesAt, card_sign_eq_one_ofLinkOrientation,
    card_sign_eq_neg_one_ofLinkOrientation]
  refine (congrArg (_ * ·) (sum_state_ofUnoriented D.toUnorientedDiagram h fun _ b c =>
    ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) ^ b * (-((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) -
      (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ^ (c - 1))).trans ?_
  rw [Canon.LinkDiagram.jonesPolynomial, ← hs, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [LinkPoly.unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec, T_pow, T_pow, T_pow, ← mul_assoc,
    mul_assoc (_ * _) (T _) (T _), mul_assoc (_ ^ _), ← T_add, ← T_add, ← mul_assoc]
  push_cast
  ring_nf
  rfl

/-- The Jones polynomial in the variable `A` is the official Jones polynomial with `A ^ (-2)`
substituted for `t ^ (1 / 2)`. -/
theorem jonesToBracketVariable_jones (D : Canon.LinkDiagram) (h : D.IsPlanar) :
    Canon.jonesToBracketVariable
        (LinkPoly.jones (ofUnoriented D.toUnorientedDiagram h) (ofLinkOrientation D h)) =
      D.jonesPolynomialA := by
  rw [jones_ofLinkOrientation, D.jonesToBracketVariable_jonesPolynomial]

/-- The power of `-A ^ 3` in the official normalised bracket, as a sign and a power of `A`. -/
theorem neg_unit_T_three_zpow (w : ℤ) :
    (((-(isUnit_T (R := ℤ) 3).unit) ^ (-w) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      C (((-3 * w).negOnePow : ℤˣ) : ℤ) * T (-3 * w) := by
  have h1 : -(isUnit_T (R := ℤ) 3).unit =
      Units.map (C : ℤ →+* ℤ[T;T⁻¹]).toMonoidHom (-1) * (isUnit_T (R := ℤ) 3).unit := by
    ext1
    simp
  rw [h1, mul_zpow, Units.val_mul, LinkPoly.val_unit_T_zpow, ← map_zpow,
    (Int.negOnePow_eq_iff _ _).2 (⟨-w, by ring⟩ : Even (-3 * w - -w)), neg_mul, mul_neg]
  rfl

/-- **The normalised brackets agree up to the value of a circle**: for a non-empty planar diagram
the official normalised bracket is `δ = -A ^ 2 - A ^ (-2)` times the Jones polynomial in the
variable `A`, which is one on a circle. -/
theorem normalisedKauffmanBracket_eq_circleValue_mul (D : Canon.LinkDiagram) (h : D.IsPlanar)
    (hD : D.numCrossings ≠ 0 ∨ D.numFreeCircles ≠ 0) :
    LinkPoly.normalisedKauffmanBracket (ofUnoriented D.toUnorientedDiagram h)
      (ofLinkOrientation D h) = Canon.circleValue * D.jonesPolynomialA := by
  have hw : (ofUnoriented D.toUnorientedDiagram h).writhe (ofLinkOrientation D h) = D.writhe :=
    Finset.sum_congr rfl fun c _ => sign_ofLinkOrientation D h c
  rw [LinkPoly.normalisedKauffmanBracket, hw, kauffmanBracket_ofUnoriented, neg_unit_T_three_zpow,
    ← Canon.UnorientedDiagram.circleValue_mul_reducedKauffmanBracket hD,
    Canon.LinkDiagram.jonesPolynomialA]
  ring

/-- The same for an oriented official code `(P, o)` and the planar oriented code read from it. -/
theorem normalisedKauffmanBracket_eq_circleValue_mul_toLinkDiagram (P : PD) (o : P.Orientation)
    (hP : P.numCrossings ≠ 0 ∨ P.loops ≠ 0) :
    LinkPoly.normalisedKauffmanBracket P o =
      Canon.circleValue * (P.toLinkDiagram o).jonesPolynomialA := by
  rw [LinkPoly.normalisedKauffmanBracket, ← P.kauffmanBracket_toLinkDiagram o,
    ← P.writhe_toLinkDiagram o, neg_unit_T_three_zpow,
    ← Canon.UnorientedDiagram.circleValue_mul_reducedKauffmanBracket
      (D := (P.toLinkDiagram o).toUnorientedDiagram) hP, Canon.LinkDiagram.jonesPolynomialA]
  ring

/-- **The normalised brackets agree on the empty diagram**, where no circle is left out. -/
theorem normalisedKauffmanBracket_eq_of_isEmpty (D : Canon.LinkDiagram) (h : D.IsPlanar)
    (hD : D.numCrossings = 0) (hD' : D.numFreeCircles = 0) :
    LinkPoly.normalisedKauffmanBracket (ofUnoriented D.toUnorientedDiagram h)
      (ofLinkOrientation D h) = D.jonesPolynomialA := by
  have hw : (ofUnoriented D.toUnorientedDiagram h).writhe (ofLinkOrientation D h) = D.writhe :=
    Finset.sum_congr rfl fun c _ => sign_ofLinkOrientation D h c
  have hc : ∀ B, D.stateCircles B = 0 := fun B => by
    have : IsEmpty (Fin D.numCrossings × Fin 4) := by rw [hD]; infer_instance
    simp [Canon.UnorientedDiagram.stateCircles, hD', Canon.numClassesUnder]
  rw [LinkPoly.normalisedKauffmanBracket, hw, kauffmanBracket_ofUnoriented, neg_unit_T_three_zpow,
    Canon.LinkDiagram.jonesPolynomialA, Canon.UnorientedDiagram.reducedKauffmanBracket,
    Canon.UnorientedDiagram.kauffmanBracket]
  simp only [hc]

end Oriented

end Published3.Links.Bracket
