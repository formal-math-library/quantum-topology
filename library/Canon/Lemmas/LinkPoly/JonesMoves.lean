/-
The Jones state sum is invariant under the oriented Reidemeister moves.
-/
import Canon.Diagram.ReidemeisterEquivalence
import Canon.Lemmas.LinkPoly.JonesTransfer
import Canon.Lemmas.LinkPoly.Curl
import Canon.Lemmas.LinkPoly.Bigon
import Canon.Lemmas.LinkPoly.BracketTriangle
import Canon.Lemmas.Diagram.MoveWrithe

/-!
# The Jones state sum and the oriented Reidemeister moves

The Jones state sum of an oriented diagram, at a unit `x` of a commutative ring (`x` stands for
`t ^ (1 / 2)`), is unchanged by relabellings and by the oriented Reidemeister moves, hence it
takes the same value on two oriented diagrams that are related by such moves.  The sum is written
out rather than named, so that the statements can be used for any definition that unfolds to it.

The proof follows Kauffman: the bracket is multiplied by `-A ^ 3` or `-A ^ (-3)` by a curl and is
unchanged by the second and third moves, while the writhe changes by the sign of the curl and is
unchanged by the other moves; the factor `(-A ^ 3) ^ (-w)` compensates.

## Main results

* `LinkPoly.jonesSum_eq_of_isoCarrying`: relabellings that carry the orientation;
* `LinkPoly.jonesSum_eq_of_isOrientedMove`: one oriented Reidemeister move of any form;
* `LinkPoly.jonesSum_eq_of_orientedReidemeisterEquivalent`: sequences of relabellings and moves;
* `LinkPoly.jonesSum_of_crossingless`, `LinkPoly.jonesSum_of_crossingless_of_loops_eq_one`: the
  value on a diagram without crossings, which is `1` for a single simple closed curve;
* `LinkPoly.jonesSum_eq_of_out_eq_not`: reversing every component.
-/

namespace LinkPoly

open Diagram LaurentPolynomial

variable {R : Type*} [CommRing R] {X Y : Σ D : PD, D.Orientation}

/-- The Jones state sum at a unit of a commutative ring is unchanged by a relabelling which
carries the directions of the darts; the sum is written out. -/
theorem jonesSum_eq_of_isoCarrying (x : Rˣ) (h : PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out) :
    (-1) ^ X.1.numCrossings * (x : R) ^ (Finset.univ.filter fun c => X.1.sign X.2 c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => X.1.sign X.2 c = -1).card) *
        ∑ s : X.1.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (X.1.numCircles s - 1) =
      (-1) ^ Y.1.numCrossings * (x : R) ^ (Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card) *
        ∑ s : Y.1.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (Y.1.numCircles s - 1) := by
  have hn : (-1 : R) ^ X.1.numCrossings = (-1) ^ Y.1.numCrossings := by
    rw [h.iso.numCrossings_eq]
  rw [h.card_filter_sign 1, h.card_filter_sign (-1), hn]
  congr 1
  exact h.iso.sum_state_eq fun _ b c => (x : R) ^ b * (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (c - 1)

/-- **Invariance of the Jones state sum under one oriented Reidemeister move.**  If the oriented
diagram `Y` is obtained from the oriented diagram `X` by a Reidemeister move of any oriented
form, the Jones state sums of `X` and `Y` at a unit of a commutative ring agree; the sum is
written out. -/
theorem jonesSum_eq_of_isOrientedMove (x : Rˣ)
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (h : PD.IsOrientedMove τ X Y) :
    (-1) ^ X.1.numCrossings * (x : R) ^ (Finset.univ.filter fun c => X.1.sign X.2 c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => X.1.sign X.2 c = -1).card) *
        ∑ s : X.1.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (X.1.numCircles s - 1) =
      (-1) ^ Y.1.numCrossings * (x : R) ^ (Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card) *
        ∑ s : Y.1.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (Y.1.numCircles s - 1) := by
  obtain ⟨hX, hY⟩ := h.pos
  refine (jonesSum_eq_of_jonesSum_laurent_eq x X.2 Y.2 ?_).symm
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · have hw := h.writhe_curl
    have hc := h.addsCurl
    cases hb : (ccw != firstOver)
    · rw [hb] at hw hc
      exact jonesSum_eq_of_kauffmanBracket_eq_neg_T_neg_three_mul X.2 Y.2 hX hY hw
        (kauffmanBracket_of_addsCurl_false hc)
    · rw [hb] at hw hc
      exact jonesSum_eq_of_kauffmanBracket_eq_neg_T_three_mul X.2 Y.2 hX hY hw
        (kauffmanBracket_of_addsCurl_true hc)
  · exact jonesSum_eq_of_kauffmanBracket_eq X.2 Y.2 hX hY h.writhe_bigon
      (kauffmanBracket_of_addsBigon h.addsBigon)
  · exact jonesSum_eq_of_kauffmanBracket_eq X.2 Y.2 hX hY
      (PD.writhe_eq_of_isOrientedMove_triangle h)
      (kauffmanBracket_eq_of_flipsTriangle h.flipsTriangle).symm

/-- **Invariance of the Jones state sum under oriented Reidemeister moves.**  If two oriented
diagrams are related by a finite sequence of relabellings and oriented Reidemeister moves (of
forms in any set `S`), their Jones state sums at a unit of a commutative ring agree; the sum is
written out.  No hypothesis of planarity is needed, and the empty diagram is allowed. -/
theorem jonesSum_eq_of_orientedReidemeisterEquivalent (x : Rˣ)
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)}
    (h : PD.OrientedReidemeisterEquivalent S X Y) :
    (-1) ^ X.1.numCrossings * (x : R) ^ (Finset.univ.filter fun c => X.1.sign X.2 c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => X.1.sign X.2 c = -1).card) *
        ∑ s : X.1.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (X.1.numCircles s - 1) =
      (-1) ^ Y.1.numCrossings * (x : R) ^ (Finset.univ.filter fun c => Y.1.sign Y.2 c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => Y.1.sign Y.2 c = -1).card) *
        ∑ s : Y.1.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (Y.1.numCircles s - 1) := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    refine ih.trans ?_
    rcases hstep with hiso | ⟨τ, -, ⟨hm, -⟩ | ⟨hm, -⟩⟩
    · exact jonesSum_eq_of_isoCarrying x hiso
    · exact jonesSum_eq_of_isOrientedMove x hm
    · exact (jonesSum_eq_of_isOrientedMove x hm).symm

/-- **The Jones state sum of an unlink diagram.**  For an oriented diagram without crossings,
made of `k` disjoint simple closed curves, the Jones state sum at a unit `x` of a commutative
ring is `(-x - x⁻¹) ^ (k - 1)`; the sum is written out. -/
theorem jonesSum_of_crossingless (x : Rˣ) (D : PD) (o : D.Orientation)
    (h0 : D.numCrossings = 0) :
    (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1) =
      (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.loops - 1) := by
  have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.2; omega⟩
  have hn : (-1 : R) ^ D.numCrossings = 1 := by rw [h0, pow_zero]
  have hcard : ∀ p : D.Crossing → Prop, ∀ [DecidablePred p],
      (Finset.univ.filter p).card = 0 := by
    intro p _
    rw [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
  rw [hn, hcard, hcard, Fintype.sum_unique, hcard, D.numCircles_eq_loops_of_crossingless h0]
  simp

/-- **The Jones state sum of the unknot diagram.**  For an oriented diagram without crossings
that is a single simple closed curve, the Jones state sum at every unit of a commutative ring is
`1`; the sum is written out. -/
theorem jonesSum_of_crossingless_of_loops_eq_one (x : Rˣ) (D : PD) (o : D.Orientation)
    (h0 : D.numCrossings = 0) (h1 : D.loops = 1) :
    (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1) = 1 := by
  rw [jonesSum_of_crossingless x D o h0, h1, Nat.sub_self, pow_zero]

/-- **Reversing all components.**  The Jones state sum of an oriented diagram does not change
when the direction of every strand is reversed; the sum is written out. -/
theorem jonesSum_eq_of_out_eq_not (x : Rˣ) (D : PD) (o o' : D.Orientation)
    (h : ∀ d, o'.out d = !o.out d) :
    (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o' c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o' c = -1).card) *
        ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1) =
      (-1) ^ D.numCrossings * (x : R) ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        ((x⁻¹ : Rˣ) : R) ^ (2 * (Finset.univ.filter fun c => D.sign o c = -1).card) *
        ∑ s : D.State, (x : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(x : R) - ((x⁻¹ : Rˣ) : R)) ^ (D.numCircles s - 1) := by
  have hs : D.sign o' = D.sign o := funext fun c => D.sign_eq_of_out_eq_not h c
  rw [hs]

end LinkPoly
