import Canon.Lemmas.Diagram.CutCablePlanar
import Canon.Lemmas.LinkPoly.CableJonesWenzl
import Canon.Lemmas.LinkPoly.CableKnot
import Canon.Lemmas.LinkPoly.StateSumBridge
import Canon.Lemmas.Tangle.KauffmanSum
import Canon.Lemmas.Tangle.PlanarResolve

/-!
# The cut cables of a knot diagram in the Temperley–Lieb algebras

For a planar oriented knot diagram `D` and a dart `d₀` at which the strand leaves its crossing,
the brackets of the cut cables `D.cableCutOpen o d₀ k` in the Temperley–Lieb algebras form a family
through which cups and caps pass (`Diagram.PD.compose_cupAt_kauffmanSumAt_cutCable`,
`Diagram.PD.compose_capAt_kauffmanSumAt_cutCable`), with Markov traces the Kauffman
brackets of the cables of `D` (`Diagram.PD.markovTrace_kauffmanSumAt_cutCable`).  Hence the
Kauffman multi-bracket of `D` with the Chebyshev polynomial `S N` is the coefficient of the identity
diagram in the bracket of the cut cable with `N` strands, times the value of `S N` at the loop
value (`LinkPoly.multiBracket_chebyshevS_eq_eps_mul_eval`).

Families through which cups and caps pass can be multiplied
(`TemperleyLiebB.compose_cupAt_compose`, `TemperleyLiebB.compose_compose_capAt`), and the
coefficient of the identity diagram is multiplicative (`TemperleyLiebB.eps_compose`).
-/

universe u

namespace TemperleyLiebB

section Families

variable {R : Type u} [CommRing R] (δ : R) (W Θ : ∀ n : ℕ, Diagram n n →₀ R)

/-- If cups pass through two families of combinations of diagrams, they pass through the family
of their composites. -/
theorem compose_cupAt_compose
    (hW : ∀ (n j : ℕ) (hj : j ≤ n),
      compose δ (Finsupp.single (Diagram.cupAt j hj) 1) (W (n + 2)) =
        compose δ (W n) (Finsupp.single (Diagram.cupAt j hj) 1))
    (hΘ : ∀ (n j : ℕ) (hj : j ≤ n),
      compose δ (Finsupp.single (Diagram.cupAt j hj) 1) (Θ (n + 2)) =
        compose δ (Θ n) (Finsupp.single (Diagram.cupAt j hj) 1))
    (n j : ℕ) (hj : j ≤ n) :
    compose δ (Finsupp.single (Diagram.cupAt j hj) 1) (compose δ (W (n + 2)) (Θ (n + 2))) =
      compose δ (compose δ (W n) (Θ n)) (Finsupp.single (Diagram.cupAt j hj) 1) := by
  rw [← compose_assoc, hW, compose_assoc, hΘ, compose_assoc]

/-- If caps pass through two families of combinations of diagrams, they pass through the family
of their composites. -/
theorem compose_compose_capAt
    (hW : ∀ (n j : ℕ) (hj : j ≤ n),
      compose δ (W (n + 2)) (Finsupp.single (Diagram.capAt j hj) 1) =
        compose δ (Finsupp.single (Diagram.capAt j hj) 1) (W n))
    (hΘ : ∀ (n j : ℕ) (hj : j ≤ n),
      compose δ (Θ (n + 2)) (Finsupp.single (Diagram.capAt j hj) 1) =
        compose δ (Finsupp.single (Diagram.capAt j hj) 1) (Θ n))
    (n j : ℕ) (hj : j ≤ n) :
    compose δ (compose δ (W (n + 2)) (Θ (n + 2))) (Finsupp.single (Diagram.capAt j hj) 1) =
      compose δ (Finsupp.single (Diagram.capAt j hj) 1) (compose δ (W n) (Θ n)) := by
  rw [compose_assoc, hΘ, ← compose_assoc, hW, compose_assoc]

/-- The coefficient of the identity diagram in a composite is the product of the coefficients
of the identity diagram in the factors. -/
theorem eps_compose {n : ℕ} (x y : Diagram n n →₀ R) :
    TL.eps R δ n (compose δ x y) = TL.eps R δ n x * TL.eps R δ n y :=
  (TL.eps_mul (k := R) (δ := δ) (n := n) y x).trans (mul_comm _ _)

end Families

end TemperleyLiebB

namespace LinkPoly

open LaurentPolynomial

/-- The loop value `-A ^ 2 - A ^ (-2)` of the Kauffman bracket at the variable `A = T` of the
Laurent polynomials. -/
theorem neg_unit_T_sq_sub_inv_sq :
    (-(((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2 -
      ((((isUnit_T (R := ℤ) 1).unit)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) ^ 2) = StateSum.loopValue := by
  rw [unit_T_inv, IsUnit.unit_spec, IsUnit.unit_spec, T_pow, T_pow]
  rfl

end LinkPoly

namespace Diagram

namespace PD

open LaurentPolynomial TemperleyLiebB LinkPoly Sum

variable {D : PD}

/-- The bracket of the cut cable of a planar diagram, closed up by a crossingless pairing of its
end points, is the state sum of the cut cable closed up by the pairing. -/
theorem pairSum_kauffmanSumAt_cutCable (hD : D.IsPlanar) (o : D.Orientation) (d₀ : D.Dart)
    (ho : o.out d₀ = true) (k : ℕ) (κ : TemperleyLiebB.Diagram k k) :
    pairSum StateSum.loopValue κ.1
        ((D.cableCutOpen o d₀ k).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit) =
      (D.cableCutOpen o d₀ k).closedSumAt (isUnit_T (R := ℤ) 1).unit κ.1 := by
  have h := TangleB.RawPD.pairSum_kauffmanSumAt (isUnit_T (R := ℤ) 1).unit (D.cableCutOpen o d₀ k)
    (hD.cableCutOpen o d₀ ho k).isDiagram_partner κ.2.1 κ.2.2.1
  rwa [neg_unit_T_sq_sub_inv_sq] at h

/-- **The Markov trace of the cut cable.**  The Markov trace of the bracket of the cut cable of
a planar diagram `D` with `k` strands, in the Temperley–Lieb algebra, is the Kauffman bracket of
the cable of `D` with `k` strands. -/
theorem markovTrace_kauffmanSumAt_cutCable (hD : D.IsPlanar) (o : D.Orientation)
    (d₀ : D.Dart) (ho : o.out d₀ = true) (k : ℕ) :
    markovTrace ℤ[T;T⁻¹] StateSum.loopValue k
        ((D.cableCutOpen o d₀ k).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit) =
      kauffmanBracket (D.cable fun _ => k) := by
  have h := TangleB.RawPD.markovTrace_kauffmanSumAt (isUnit_T (R := ℤ) 1).unit
    (D.cableCutOpen o d₀ k)
    (hD.cableCutOpen o d₀ ho k).isDiagram_partner
  rw [neg_unit_T_sq_sub_inv_sq] at h
  exact h.trans (D.closedSumAt_cutCable_swap o d₀ _ k)

/-- **Cups pass through the cut cables of a knot.**  For a planar oriented diagram `D` with one
component and a dart `d₀` at which the strand leaves its crossing, the bracket of the cut cable
with `n + 2` strands above the cup at a place `j` is the cup above the bracket of the cut cable
with `n` strands. -/
theorem compose_cupAt_kauffmanSumAt_cutCable (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (o : D.Orientation) (d₀ : D.Dart) (ho : o.out d₀ = true) (n j : ℕ) (hj : j ≤ n) :
    compose StateSum.loopValue (Finsupp.single (TemperleyLiebB.Diagram.cupAt j hj) 1)
        ((D.cableCutOpen o d₀ (n + 2)).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit) =
      compose StateSum.loopValue ((D.cableCutOpen o d₀ n).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit)
        (Finsupp.single (TemperleyLiebB.Diagram.cupAt j hj) 1) := by
  have h0 : 0 < D.numCrossings := Nat.pos_of_ne_zero fun h => by
    have := d₀.1.isLt
    omega
  refine compose_cupAt_eq_of_pairSum hj _ _ fun κ₂ κ₀ hcap hsp => ?_
  rw [pairSum_kauffmanSumAt_cutCable hD o d₀ ho,
    pairSum_kauffmanSumAt_cutCable hD o d₀ ho, ← neg_unit_T_sq_sub_inv_sq]
  exact D.closedSumAt_cutCable_cap o d₀ _ (D.loops_eq_zero_of_numComponents_eq_one h1 h0)
    (fun d d' h => D.sameCycle_baseStrandPerm o h1 d d' h) hj κ₂.2.1 κ₂.2.2.1 κ₀.2.1 κ₀.2.2.1
    hcap hsp

/-- **Caps pass through the cut cables of a knot.**  For a planar oriented diagram `D` with one
component and a dart `d₀` at which the strand leaves its crossing, the cap at a place `j` above
the bracket of the cut cable with `n + 2` strands is the bracket of the cut cable with `n`
strands above the cap. -/
theorem compose_capAt_kauffmanSumAt_cutCable (hD : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (o : D.Orientation) (d₀ : D.Dart) (ho : o.out d₀ = true) (n j : ℕ) (hj : j ≤ n) :
    compose StateSum.loopValue
        ((D.cableCutOpen o d₀ (n + 2)).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit)
        (Finsupp.single (TemperleyLiebB.Diagram.capAt j hj) 1) =
      compose StateSum.loopValue (Finsupp.single (TemperleyLiebB.Diagram.capAt j hj) 1)
        ((D.cableCutOpen o d₀ n).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit) := by
  have h0 : 0 < D.numCrossings := Nat.pos_of_ne_zero fun h => by
    have := d₀.1.isLt
    omega
  refine compose_capAt_eq_of_pairSum hj _ _ fun κ₂ κ₀ hcap hsp => ?_
  rw [pairSum_kauffmanSumAt_cutCable hD o d₀ ho,
    pairSum_kauffmanSumAt_cutCable hD o d₀ ho, ← neg_unit_T_sq_sub_inv_sq]
  exact D.closedSumAt_cutCable_cap_top o d₀ _ (D.loops_eq_zero_of_numComponents_eq_one h1 h0)
    (fun d d' h => D.sameCycle_baseStrandPerm o h1 d d' h) hj κ₂.2.1 κ₂.2.2.1 κ₀.2.1 κ₀.2.2.1
    hcap hsp

end PD

end Diagram

namespace LinkPoly

open Diagram LaurentPolynomial Polynomial TemperleyLiebB

/-- **The multi-bracket of a knot with a Chebyshev polynomial, by its cut cable.**  For a planar
oriented diagram `D` with one component and a dart `d₀` at which the strand leaves its crossing,
the Kauffman multi-bracket of `D` with the Chebyshev polynomial `S N` is the coefficient of the
identity diagram in the bracket of the cut cable with `N` strands, an element of the
Temperley–Lieb algebra on `N` strands, times the value of `S N` at the loop value
`-A ^ 2 - A ^ (-2)`. -/
theorem multiBracket_chebyshevS_eq_eps_mul_eval {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (o : D.Orientation) (d₀ : D.Dart) (ho : o.out d₀ = true) (N : ℕ) :
    multiBracket D (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      TL.eps ℤ[T;T⁻¹] StateSum.loopValue N
          ((D.cableCutOpen o d₀ N).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit) *
        (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue :=
  multiBracket_chebyshevS_of_slides D (by rw [D.card_component, h1])
    (fun n => (D.cableCutOpen o d₀ n).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit)
    (fun n => D.markovTrace_kauffmanSumAt_cutCable hD o d₀ ho n)
    (fun n j hj => D.compose_cupAt_kauffmanSumAt_cutCable hD h1 o d₀ ho n j hj)
    (fun n j hj => D.compose_capAt_kauffmanSumAt_cutCable hD h1 o d₀ ho n j hj) N

end LinkPoly
