/-
The curve on which the Rogers dilogarithm of the proofs is defined is the official cover.
-/
import Canon.Lemmas.ExtendedBloch.Sheets
import Canon.RingTheory.KTheory.ExtendedBloch

/-!
# The curve `exp a + exp b = 1`

The proofs about the Rogers dilogarithm work with the curve `exp a + exp b = 1` as a subset of
`ℂ × ℂ`.  The official `ExtendedBloch.Cover` is the space of the points of this curve.

## Main results

* `Published2.Links.ExtendedBloch.range_val_cover`: the points of the official cover are exactly
  the points of the curve.
* `Published2.Links.ExtendedBloch.curveHomeomorph`: the curve, as a subspace of `ℂ × ℂ`, is
  homeomorphic to the official cover by the identity of pairs.
-/

namespace Published2.Links.ExtendedBloch

/-- A pair of complex numbers is a point of the official cover of `ℂ ∖ {0, 1}` exactly when it is on
the curve `exp a + exp b = 1` of the proofs. -/
theorem range_val_cover :
    Set.range (Subtype.val : ExtendedBloch.Cover → ℂ × ℂ) = RogersSheets.curve :=
  Subtype.range_val

/-- The curve `exp a + exp b = 1` of the proofs, with the topology of `ℂ × ℂ`, is the official cover
of `ℂ ∖ {0, 1}`: the homeomorphism that keeps every pair `(a, b)`. -/
noncomputable def curveHomeomorph : RogersSheets.curve ≃ₜ ExtendedBloch.Cover :=
  Homeomorph.refl _

/-- The homeomorphism keeps every pair `(a, b)`. -/
theorem coe_curveHomeomorph (w : RogersSheets.curve) : (curveHomeomorph w : ℂ × ℂ) = w :=
  rfl

end Published2.Links.ExtendedBloch
