import Canon.Lemmas.Checks.Diagram.OverArcColouring
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.QuandleStateSumCount
import Canon.Published2.SymmetricQuandle.DoubleColouring

/-!
# Colourings of oriented link diagrams and their weights

The proof that the state sum of a quandle cocycle is an invariant of links colours the darts of a
diagram by the elements of the quandle with a sign, which tells the orientation, and counts the
colourings of each weight.  These numbers are the coefficients of the official state sum, and the
colours with signs are those of the official colourings by the symmetric double of the quandle.

## Main results

* `Published2.Links.QuandleColouring.cocycleCount_eq_card`: the proofs count the official colourings
  of each weight, for all quandles.
* `Published2.Links.QuandleColouring.cocycleCount_eq_coeff`: for a finite quandle these numbers are
  the coefficients of the official state sum.
* `Published2.Links.QuandleColouring.dart_colouringEquivDouble`,
  `Published2.Links.QuandleColouring.loop_colouringEquivDouble`: to a colouring of an oriented
  diagram both descriptions give the same colours with the same signs.
-/

open Quandles Quandle Diagram

namespace Published2.Links.QuandleColouring

variable {X : Type*} [Quandle X] {G : Type*} [CommGroup G]

/-- The weight of a crossing in a colouring, read off the colours with signs. -/
private theorem weight_eq (φ : X → X → G) {D : PD} {o : D.Orientation} (C : D.QuandleColouring o X)
    (c : D.Crossing) : C.weight φ c = D.cocycleWeight φ o C.dart c := by
  obtain ⟨⟨c, i⟩, rfl, hd, ho⟩ := Checks.Quandle.exists_isOver_out o c
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, (sub_add_cancel i 1).symm⟩
  have hk : D.isOver (c, k) = false := by simpa [hd] using D.isOver_rot c k
  have hr : D.rightUnderDart o c = (c, k) :=
    (Checks.Quandle.rightUnderDart_eq o hd ho).trans
      (Prod.ext rfl ((by decide : ∀ k : ZMod 4, k + 1 + 1 + 2 = k) k))
  rw [D.cocycleWeight_eq o C.dart c (fun i => (D.quandleColouringEquiv o C).1.2.2 (c, i)) k,
    PD.QuandleColouring.weight, hr, D.sign_eq_ite o c k, hd, ho]
  change φ (C.dart (c, k)) (C.dart (c, k + 1)) ^ _ = _
  simp only [Signed.crossingWeight, hk, Bool.false_eq_true, if_false, Signed.weight,
    PD.signedColour, ho]
  cases o.out (c, k) <;> simp

/-- For every quandle, every function `φ` of two colours, every oriented diagram and every element
`g`, the number in the proofs is the number of the official colourings for which the product of the
weights of the crossings is `g`. -/
theorem cocycleCount_eq_card (φ : X → X → G) (D : PD) (o : D.Orientation) (g : G) :
    D.cocycleCount φ o g = Nat.card {C : D.QuandleColouring o X // ∏ c, C.weight φ c = g} := by
  rw [← PD.card_colourings_eq_cocycleCount]
  refine (Nat.card_congr ((D.quandleColouringEquiv o).subtypeEquiv fun C => ?_)).symm
  rw [Finset.prod_congr rfl fun c _ => weight_eq φ C c]
  rfl

/-- **The numbers of colourings of each weight are the coefficients of the state sum**, for every
finite quandle, every function `φ` of two colours and every oriented diagram. -/
theorem cocycleCount_eq_coeff [Finite X] (φ : X → X → G) (D : PD) (o : D.Orientation) (g : G) :
    (D.cocycleCount φ o g : ℤ) = (D.quandleStateSum φ o).coeff g := by
  classical
  let := Fintype.ofFinite (D.QuandleColouring o X)
  rw [cocycleCount_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype, PD.quandleStateSum]
  simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]

/-- To a colouring of an oriented diagram corresponds, officially, a colouring of the unoriented
diagram by the symmetric double. At every dart it has the colour and the sign that the bijection of
the proofs gives to the same colouring. -/
theorem dart_colouringEquivDouble {D : PD} {o : D.Orientation} (C : D.QuandleColouring o X)
    (d : D.Dart) : (SymmetricQuandle.colouringEquivDouble D X ⟨o, C⟩).dart d =
      let s := D.signedColour o (D.quandleColouringEquiv o C).1.1 d
      ⟨s.colour, if s.positive then 1 else -1⟩ := rfl

/-- On the components without crossings the official colouring by the symmetric double has the
colours that the bijection of the proofs gives, with the signs of the orientation. -/
theorem loop_colouringEquivDouble {D : PD} {o : D.Orientation} (C : D.QuandleColouring o X)
    (i : Fin D.loops) : (SymmetricQuandle.colouringEquivDouble D X ⟨o, C⟩).loop i =
      ⟨(D.quandleColouringEquiv o C).2 i, if o.loopDir i then 1 else -1⟩ := rfl

end Published2.Links.QuandleColouring
