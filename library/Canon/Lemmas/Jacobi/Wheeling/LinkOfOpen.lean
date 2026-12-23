import Canon.Lemmas.Jacobi.OpenInLink
import Canon.Lemmas.Jacobi.Wheeling.ModulePlumbing
import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues

/-!
# The wheeling map on the diagrams of one colour among the diagrams of links

For links with two closed components `x` and `y`, the open diagrams with all legs of the colour
`x` lie in the space `B(x, y)`, and the diagrams on a circle lie in the space `C(x | y)`, as the
diagrams on the circle `x` without legs of the colour `y`. The wheeling map and the
symmetrization map at `x` restrict to the maps of one colour on them, and the second inclusion
is injective.

## Main definitions

* `Jacobi.TangleSpace.circleOfClosed k`: the diagrams on a circle as diagrams of `C(x | y)`.

## Main statements

* `Jacobi.TangleSpace.circleOfClosed_injective`: this map is injective.
* `Jacobi.TangleSpace.wheelingMap_of_of_numLegs_le_one`: the wheeling map at a colour fixes the
  diagrams with at most one leg of that colour.
* `Jacobi.TangleSpace.wheelingMap_linkOfOpen`: the wheeling map at `x` on the open diagrams
  with all legs of the colour `x`.
* `Jacobi.TangleSpace.symmetrizationAt_linkOfOpen`: the symmetrization map at `x` on them.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

section closed

variable (k : Type*) [CommRing k]

/-- The diagrams on a circle as diagrams for links with two closed components in which the
first component is the circle and the second is a colour with link relations: the class of a
diagram goes to the class of the same diagram, with no legs of that colour. -/
def circleOfClosed :
    ClosedSpace k →ₗ[k] TangleSpace k ![SiteKind.circle, SiteKind.circledAsterisk] :=
  embedSites k (fun _ : Unit => SiteKind.circle) ![SiteKind.circle, SiteKind.circledAsterisk]
    (isPartialInv_colourInv 0) fun _ => rfl

/-- The class of a diagram on a circle goes to the class of the diagram with its legs on the
first component. -/
theorem circleOfClosed_of (D : TangleDiagram Unit) :
    circleOfClosed k (of k _ D) =
      of k ![SiteKind.circle, SiteKind.circledAsterisk]
        (D.embedSites (isPartialInv_colourInv 0)) :=
  embedSites_of ..

/-- The diagrams on a circle are not identified among the diagrams for links with two
components: a diagram without legs of the second colour is read back on the circle. -/
theorem circleOfClosed_injective : Function.Injective (circleOfClosed k) :=
  embedSites_injective ..

end closed

variable {k : Type*} [Field k] [CharZero k]

/-- The wheeling map at a colour fixes the class of a diagram with at most one leg of that
colour: the wheels element starts with the empty diagram and has no term of degree one. -/
theorem wheelingMap_of_of_numLegs_le_one {S : Type} {κ : S → SiteKind} (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) (D : TangleDiagram S)
    (hD : D.numLegs s ≤ 1) : wheelingMap k s hs (of k κ D) = of k κ D := by
  rw [wheelingMap_of]
  have h : D.numLegs s = 0 ∨ D.numLegs s = 1 := by omega
  rcases h with h | h
  · rw [h, Finset.sum_range_one, component_zero_wheelsElement, diffOp_one_eq_id,
      LinearMap.id_apply]
  · rw [h, Finset.sum_range_succ, Finset.sum_range_one, component_zero_wheelsElement,
      component_one_wheelsElement, diffOp_one_eq_id, LinearMap.id_apply, map_zero,
      LinearMap.zero_apply, add_zero]

/-- On the open diagrams with all legs of the first colour, the wheeling map at that colour is
the wheeling map of the space of open diagrams. -/
theorem wheelingMap_linkOfOpen (b : OpenSpace k) :
    wheelingMap k (0 : Fin 2) (Or.inr rfl) (linkOfOpen k 0 b)
      = linkOfOpen k 0 (wheelingMap k () (Or.inl rfl) b) := by
  rw [linkOfOpen, LinearMap.comp_apply, LinearMap.comp_apply,
    embedSites_wheelingMap (fun _ : Unit => SiteKind.asterisk)
      ![SiteKind.asterisk, SiteKind.asterisk] (isPartialInv_colourInv 0)
      (fun _ => plain_apply 0) () (Or.inl rfl) (Or.inl rfl) b,
    toLinked_wheelingMap _ _ link_of_plain (0 : Fin 2) (Or.inl rfl) (Or.inr rfl)]

/-- On the open diagrams with all legs of the first colour, the symmetrization map that places
the legs of that colour on a circle is the symmetrization map from open diagrams to diagrams on
a circle. -/
theorem symmetrizationAt_linkOfOpen (b : OpenSpace k) :
    symmetrizationAt k (0 : Fin 2) ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
        ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
        (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩) (linkOfOpen k 0 b)
      = circleOfClosed k
          (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
            (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) b) := by
  induction b using induction_on with
  | h0 => simp only [map_zero]
  | hof D =>
    have h1 : symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (of k _ D) =
        ((D.numLegs ()).factorial : k)⁻¹ •
          ((D.legs ()).permutations.map fun l =>
            of k (fun _ : Unit => SiteKind.circle) (D.setLegs () l)).sum :=
      lift_of _ _ _ _ _ _ D
    have h2 : symmetrizationAt k (0 : Fin 2)
        ![SiteKind.circledAsterisk, SiteKind.circledAsterisk]
        ![SiteKind.circle, SiteKind.circledAsterisk] (Or.inr ⟨Or.inr rfl, rfl⟩)
        (Fin.forall_fin_two.mpr ⟨fun h => absurd rfl h, fun _ => rfl⟩)
        (of k _ (D.embedSites (isPartialInv_colourInv 0))) =
        (((D.embedSites (isPartialInv_colourInv 0)).numLegs 0).factorial : k)⁻¹ •
          (((D.embedSites (isPartialInv_colourInv 0)).legs 0).permutations.map fun l =>
            of k ![SiteKind.circle, SiteKind.circledAsterisk]
              ((D.embedSites (isPartialInv_colourInv 0)).setLegs 0 l)).sum :=
      lift_of _ _ _ _ _ _ (D.embedSites (isPartialInv_colourInv 0))
    rw [linkOfOpen_of, h1, h2, map_smul, map_list_sum, List.map_map]
    have hn : (D.embedSites (isPartialInv_colourInv 0)).numLegs 0 = D.numLegs () :=
      TangleDiagram.embedSites_numLegs_apply D (isPartialInv_colourInv 0) ()
    have hl : (D.embedSites (isPartialInv_colourInv 0)).legs 0 = D.legs () :=
      TangleDiagram.embedSites_legs_apply D (isPartialInv_colourInv 0) ()
    rw [hn, hl]
    congr 2
    refine List.map_congr_left fun l _ => ?_
    change _ = circleOfClosed k (of k _ (D.setLegs () l))
    rw [circleOfClosed_of]
    exact (of_iso (TangleDiagram.iso_embedSites_setLegs _ D (isPartialInv_colourInv 0) () l)).symm
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul a x hx => simp only [map_smul, hx]

end TangleSpace

end Jacobi

end
