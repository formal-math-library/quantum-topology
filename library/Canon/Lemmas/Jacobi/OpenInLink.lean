import Canon.Lemmas.Jacobi.Wheeling.SiteEmb

/-!
# Open diagrams among the diagrams of links with two components

An open Jacobi diagram, with all its legs given one of two colours, is a diagram of the space
`B(x, y)` of open diagrams for links with two closed components. This file defines the linear map
that this gives and shows that it commutes with the diagrammatic differential operators at the
chosen colour, while the operators at the other colour kill its image.

## Main definitions

* `Jacobi.TangleSpace.linkOfOpen k i`: the open diagrams as diagrams of `B(x, y)` with all legs
  of the colour `i`.
-/

noncomputable section

namespace Jacobi

open Function

/-- The partial inverse of the map that places one colour at the colour `i` of two: the colour
`i` goes back to the one colour, the other colour to nothing. -/
def colourInv (i : Fin 2) : Fin 2 → Option Unit :=
  fun j => if j = i then some () else none

/-- `colourInv i` is a partial inverse of the constant map to the colour `i`. -/
theorem isPartialInv_colourInv (i : Fin 2) :
    IsPartialInv (fun _ : Unit => i) (colourInv i) := by
  intro a b
  unfold colourInv
  constructor
  · intro h
    by_contra hb
    rw [if_neg fun hbi => hb hbi.symm] at h
    cases h
  · intro h
    rw [if_pos h.symm]

namespace TangleSpace

open TangleDiagram

/-- The kinds of two colours with link relations arise from two plain colours. -/
theorem link_of_plain (t : Fin 2) :
    (![SiteKind.circledAsterisk, SiteKind.circledAsterisk] : Fin 2 → SiteKind) t =
        (![SiteKind.asterisk, SiteKind.asterisk] : Fin 2 → SiteKind) t ∨
      ((![SiteKind.asterisk, SiteKind.asterisk] : Fin 2 → SiteKind) t = SiteKind.asterisk ∧
        (![SiteKind.circledAsterisk, SiteKind.circledAsterisk] : Fin 2 → SiteKind) t =
          SiteKind.circledAsterisk) := by
  revert t
  decide

/-- Each of two colours with link relations is a colour with link relations. -/
theorem link_apply (i : Fin 2) :
    (![SiteKind.circledAsterisk, SiteKind.circledAsterisk] : Fin 2 → SiteKind) i =
      SiteKind.circledAsterisk := by
  revert i
  decide

/-- Each of two plain colours is a plain colour. -/
theorem plain_apply (i : Fin 2) :
    (![SiteKind.asterisk, SiteKind.asterisk] : Fin 2 → SiteKind) i = SiteKind.asterisk := by
  revert i
  decide

variable (k : Type*) [CommRing k]

/-- The open diagrams as diagrams for links with two closed components, with all legs of the
colour `i`: the class of an open diagram goes to the class of the same diagram, its legs placed
at the colour `i`, in the space with link relations at both colours. -/
def linkOfOpen (i : Fin 2) :
    OpenSpace k →ₗ[k] TangleSpace k ![SiteKind.circledAsterisk, SiteKind.circledAsterisk] :=
  toLinked ![SiteKind.asterisk, SiteKind.asterisk]
      ![SiteKind.circledAsterisk, SiteKind.circledAsterisk] link_of_plain ∘ₗ
    embedSites k (fun _ : Unit => SiteKind.asterisk) ![SiteKind.asterisk, SiteKind.asterisk]
      (isPartialInv_colourInv i) fun _ => plain_apply i

/-- The class of an open diagram goes to the class of the diagram with its legs at the colour
`i`. -/
theorem linkOfOpen_of (i : Fin 2) (D : TangleDiagram Unit) :
    linkOfOpen k i (of k _ D) =
      of k ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
        (D.embedSites (isPartialInv_colourInv i)) := by
  rw [linkOfOpen, LinearMap.comp_apply, embedSites_of, toLinked_of]

variable [Invertible (2 : k)]

/-- On the open diagrams with all legs of the colour `i`, the diagrammatic differential operators
at the colour `i` are the operators of the space of open diagrams. -/
theorem diffOp_linkOfOpen (i : Fin 2)
    (hi : (![SiteKind.circledAsterisk, SiteKind.circledAsterisk] : Fin 2 → SiteKind) i =
        SiteKind.asterisk ∨
      (![SiteKind.circledAsterisk, SiteKind.circledAsterisk] : Fin 2 → SiteKind) i =
        SiteKind.circledAsterisk) (c b : OpenSpace k) :
    diffOp k i hi c (linkOfOpen k i b) = linkOfOpen k i (diffOp k () (Or.inl rfl) c b) := by
  rw [linkOfOpen, LinearMap.comp_apply, LinearMap.comp_apply,
    embedSites_diffOp k (fun _ : Unit => SiteKind.asterisk) ![SiteKind.asterisk, SiteKind.asterisk]
      (isPartialInv_colourInv i) (fun _ => plain_apply i) () (Or.inl rfl)
      (Or.inl (plain_apply i)) c b,
    toLinked_diffOp _ _ link_of_plain i (Or.inl (plain_apply i)) hi]

/-- The diagrammatic differential operator of an open diagram with a leg, at the colour other
than `i`, kills the open diagrams with all legs of the colour `i`: there is no leg to glue
to. -/
theorem diffOp_linkOfOpen_of_ne {i j : Fin 2} (hji : j ≠ i)
    (hj : (![SiteKind.circledAsterisk, SiteKind.circledAsterisk] : Fin 2 → SiteKind) j =
        SiteKind.asterisk ∨
      (![SiteKind.circledAsterisk, SiteKind.circledAsterisk] : Fin 2 → SiteKind) j =
        SiteKind.circledAsterisk) (C : TangleDiagram Unit) [Nonempty C.L] (b : OpenSpace k) :
    diffOp k j hj (of k _ C) (linkOfOpen k i b) = 0 := by
  induction b using induction_on with
  | h0 => simp
  | hof D =>
    rw [linkOfOpen_of, diffOp_of_of]
    refine TangleDiagram.diffOp_eq_zero_of_numLegs_lt C _ k _ j ?_
    have h0 : (D.embedSites (isPartialInv_colourInv i)).numLegs j = 0 := by
      rw [TangleDiagram.numLegs,
        embedSites_legs_of_eq_none D (isPartialInv_colourInv i) (if_neg hji)]
      rfl
    rw [h0]
    exact Fintype.card_pos
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | hsmul a x hx => rw [map_smul, map_smul, hx, smul_zero]

end TangleSpace

end Jacobi

end
