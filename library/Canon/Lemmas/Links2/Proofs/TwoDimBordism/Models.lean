/-
The elementary surfaces of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Circles
import Canon.Lemmas.Links2.Proofs.Bordism.Components
import Canon.Lemmas.Links2.TwoDimBordism.ConnectedSurface
import Canon.Other.Proofs.Lemmas.TQFT.Surface.ModelInduction
import Canon.Other.Proofs.Lemmas.TQFT.Surface.PantsEuler
import Canon.Published2.TwoDimBordism.Generator

/-!
# The elementary surfaces

The proofs build the surfaces of the bordism category of dimension two from the pair of pants and
the disc, each read in both directions. These four bordisms have the official ends, and their
classes are the official ones, because a connected bordism of genus zero is determined by its ends.

## Main results

* `mk_official_pantsMul`, `mk_official_pantsComul`, `mk_official_discTo`, `mk_official_discFrom`:
  each of the four surfaces represents the official class.
* `isGenerator_iff`: the official generators are exactly the classes of the four surfaces.
-/

open BordismB CategoryTheory Set
open BordismB.ClosedOrientedManifold (ofOther)
open Published2.Links.Bordism (official ofOther_circle)

noncomputable section

namespace Published2.Links.TwoDimBordism

/-- The empty one-manifold of the proofs is the official one. -/
theorem ofOther_empty :
    ofOther (Canon.ClosedOrientedManifold.empty 1) = ClosedOrientedManifold.empty 1 :=
  rfl

/-- The disjoint union of two circles of the proofs is the official one. -/
theorem ofOther_twoCircles :
    ofOther (Canon.TQFT.circle.disjointUnion Canon.TQFT.circle) = circle.sum circle := by
  have h : (ofOther (Canon.TQFT.circle.disjointUnion Canon.TQFT.circle)).orientation =
      (ofOther Canon.TQFT.circle).orientation.sum (ofOther Canon.TQFT.circle).orientation :=
    Manifold.Orientation.otherEquiv.injective
      (ClosedOrientedManifold.toOther_sum_orientation (ofOther Canon.TQFT.circle)
        (ofOther Canon.TQFT.circle)).symm
  rw [← ofOther_circle]
  exact congrArg
    (fun o => { carrier := Circle ⊕ Circle, orientation := o : ClosedOrientedManifold 1 }) h

/-- A connected bordism of the proofs with the Euler characteristic of a surface of genus zero
represents every connected official class of genus zero with the same ends. -/
theorem mk_official_eq {X Y : Canon.ClosedOrientedManifold 1} (K : Canon.Bordism X Y)
    [ConnectedSpace K.carrier] {M N : ClosedOrientedManifold 1} (hX : ofOther X = M)
    (hY : ofOther Y = N) {f : M ⟶ N} (h₁ : Hom.compCount f = 1) (h₂ : Hom.genusSum f = 0)
    (hχ : Canon.HasEulerChar K.carrier (2 - (Fintype.card (ConnectedComponents M.carrier) +
      Fintype.card (ConnectedComponents N.carrier) : ℕ))) :
    eqToHom hX.symm ≫ (Hom.mk (official K) : ofOther X ⟶ ofOther Y) ≫ eqToHom hY = f := by
  have : ConnectedSpace (official K).carrier := ‹ConnectedSpace K.carrier›
  subst hX hY
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine (Published2.TwoDimBordism.mk_eq_iff_of_counts h₁ h₂ _).2 ⟨this, fun c => ?_⟩
  have h := (isOfType_carrier_of_connectedSpace (official K) c).hasEulerChar
  have h' := h.unique hχ
  omega

/-- The disjoint union of two circles has two components. -/
theorem card_twoCircles : Fintype.card (ConnectedComponents (circle.sum circle).carrier) = 2 :=
  (card_circles_tensorObj circle circle).trans (by rw [card_circles_circle])

/-- The pair of pants from two circles to one is the official one. -/
theorem mk_official_pantsMul : eqToHom ofOther_twoCircles.symm ≫
    (Hom.mk (official Canon.TQFT.pantsMul) : ofOther _ ⟶ ofOther _) ≫
      eqToHom ofOther_circle = Hom.mk pants := by
  have : ConnectedSpace Canon.TQFT.pantsMul.carrier :=
    Canon.Manifold.PantsDomain.connectedSpace_surface
  refine mk_official_eq Canon.TQFT.pantsMul ofOther_twoCircles
    ofOther_circle compCount_mk_pants genusSum_mk_pants ?_
  rw [card_twoCircles, card_circles_circle]
  exact Canon.TQFT.hasEulerChar_pantsMul

/-- The pair of pants from one circle to two is the official one. -/
theorem mk_official_pantsComul : eqToHom ofOther_circle.symm ≫
    (Hom.mk (official Canon.TQFT.pantsComul) : ofOther _ ⟶ ofOther _) ≫
      eqToHom ofOther_twoCircles = Hom.mk copants := by
  have : ConnectedSpace Canon.TQFT.pantsComul.carrier :=
    Canon.Manifold.PantsDomain.connectedSpace_surface
  refine mk_official_eq Canon.TQFT.pantsComul ofOther_circle
    ofOther_twoCircles compCount_mk_copants genusSum_mk_copants ?_
  rw [card_twoCircles, card_circles_circle]
  exact Canon.TQFT.hasEulerChar_pantsComul

/-- The disc as a bordism from the circle to the empty manifold is the official one. -/
theorem mk_official_discTo : eqToHom ofOther_circle.symm ≫
    (Hom.mk (official Canon.TQFT.discTo) : ofOther _ ⟶ ofOther _) ≫
      eqToHom ofOther_empty = Hom.mk cap := by
  have : ConnectedSpace Canon.TQFT.discTo.carrier := Canon.UnknotTube.connectedSpace_collaredDisc
  refine mk_official_eq Canon.TQFT.discTo ofOther_circle
    ofOther_empty compCount_mk_cap genusSum_mk_cap ?_
  have h : Fintype.card (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) = 0 :=
    card_circles_unit
  rw [card_circles_circle, h]
  exact Canon.TQFT.hasEulerChar_disc

/-- The disc as a bordism from the empty manifold to the circle is the official one. -/
theorem mk_official_discFrom : eqToHom ofOther_empty.symm ≫
    (Hom.mk (official Canon.TQFT.discFrom) : ofOther _ ⟶ ofOther _) ≫
      eqToHom ofOther_circle = Hom.mk disc := by
  have : ConnectedSpace Canon.TQFT.discFrom.carrier := Canon.UnknotTube.connectedSpace_collaredDisc
  refine mk_official_eq Canon.TQFT.discFrom ofOther_empty
    ofOther_circle compCount_mk_disc genusSum_mk_disc ?_
  have h : Fintype.card (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) = 0 :=
    card_circles_unit
  rw [card_circles_circle, h]
  exact Canon.TQFT.hasEulerChar_disc

/-- The official generators of the bordism category of dimension two are the classes of the four
elementary surfaces of the proofs, whose ends are the official ones. -/
theorem isGenerator_iff {M N : ClosedOrientedManifold 1} (f : M ⟶ N) :
    Published2.TwoDimBordism.IsGenerator f ↔
      ∃ (X Y : Canon.ClosedOrientedManifold 1) (K : Canon.Bordism X Y),
        Canon.TQFT.IsModelBordism K ∧ ∃ (hX : ofOther X = M) (hY : ofOther Y = N),
          eqToHom hX.symm ≫ (Hom.mk (official K) : ofOther X ⟶ ofOther Y) ≫ eqToHom hY = f := by
  constructor
  · rintro (_ | _ | _ | _)
    · exact ⟨_, _, _, .pantsMul, ofOther_twoCircles, ofOther_circle,
        mk_official_pantsMul⟩
    · exact ⟨_, _, _, .discFrom, ofOther_empty, ofOther_circle,
        mk_official_discFrom⟩
    · exact ⟨_, _, _, .pantsComul, ofOther_circle, ofOther_twoCircles,
        mk_official_pantsComul⟩
    · exact ⟨_, _, _, .discTo, ofOther_circle, ofOther_empty,
        mk_official_discTo⟩
  · rintro ⟨X, Y, K, hK, hX, hY, rfl⟩
    cases hK
    · obtain rfl : circle.sum circle = M := ofOther_twoCircles.symm.trans hX
      obtain rfl : circle = N := ofOther_circle.symm.trans hY
      exact mk_official_pantsMul ▸ .pants
    · obtain rfl : circle.sum circle = N := ofOther_twoCircles.symm.trans hY
      obtain rfl : circle = M := ofOther_circle.symm.trans hX
      exact mk_official_pantsComul ▸ .copants
    · obtain rfl : ClosedOrientedManifold.empty 1 = N := hY
      obtain rfl : circle = M := ofOther_circle.symm.trans hX
      exact mk_official_discTo ▸ .cap
    · obtain rfl : ClosedOrientedManifold.empty 1 = M := hX
      obtain rfl : circle = N := ofOther_circle.symm.trans hY
      exact mk_official_discFrom ▸ .disc

end Published2.Links.TwoDimBordism

end
