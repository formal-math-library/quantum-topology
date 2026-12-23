/-
Pairs of handlebodies seen from the other side of their common boundary.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodySurgeries

/-!
# Turned pairs of handlebodies

From the other side the common boundary of two handlebodies has the opposite orientation, and the
two handlebodies are exchanged.  The conjugate of a `Spin^c` structure has the opposite Chern class,
and so have the closed surfaces that meet the boundary in a given winding.  So the label of the pair
stays the same.  Surgeries on either handlebody become surgeries on the other one.

## Main definitions

* `FurtherProofs.FloerNaturality.BasedSurface.reverse`: the surface with the opposite orientation;
* `FurtherProofs.FloerNaturality.BasedSurface.Diffeo.reverse`: its diffeomorphisms;
* `FurtherProofs.FloerNaturality.BodyPair.turn`: the pair from the other side.

## Main results

* `FurtherProofs.FloerNaturality.BodyPair.turn_move`: turned pairs and diffeomorphisms.
* `FurtherProofs.FloerNaturality.BodyPair.IsUpperSurgery.turn`,
  `FurtherProofs.FloerNaturality.BodyPair.IsLowerSurgery.turn`: turned surgeries.
-/

noncomputable section

open Set Canon Bruschlinsky
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

namespace BasedSurface

/-- The surface with the opposite orientation. -/
abbrev reverse (F : BasedSurface) : BasedSurface where
  surface := F.surface.reverse
  connectedSpace := F.connectedSpace
  point := F.point

variable {F F' : BasedSurface}

/-- A diffeomorphism between the surfaces with the opposite orientations. -/
def Diffeo.reverse (g : Diffeo F F') : Diffeo F.reverse F'.reverse where
  toDiffeomorph := g.toDiffeomorph
  isOrientationPreserving := isOrientationPreserving_neg_neg_iff.2 g.isOrientationPreserving
  map_point := g.map_point

end BasedSurface

open BasedSurface

variable {F F' : BasedSurface} {V X X' : Body F} {n : ℕ}
  {a b : Fin n → SimpleClosedCurve (𝓡 2) F}

/-- Complete systems do not depend on the orientation. -/
theorem Body.IsCompleteSystem.reverse (h : V.IsCompleteSystem a) :
    Body.IsCompleteSystem (F := F.reverse) V a :=
  ⟨h.pos, h.isOfType, h.isOfSystem⟩

/-- Exchanges of circles do not depend on the orientation. -/
theorem IsExchangeSystem.reverse (h : IsExchangeSystem V X X' a b) :
    IsExchangeSystem (F := F.reverse) V X X' a b :=
  ⟨h.left.reverse, h.right.reverse, h.disjoint, h.exchange⟩

/-- Surgeries of handlebodies do not depend on the orientation of the boundary. -/
theorem IsSurgery.reverse (h : IsSurgery V X X') : IsSurgery (F := F.reverse) V X X' :=
  ⟨let ⟨g, b, b', h⟩ := h.exists_system; ⟨g, b, b', h.reverse⟩, h.exists_relation⟩

namespace BodyPair

/-- **The pair from the other side** of the common boundary. -/
def turn (P : BodyPair F) : BodyPair F.reverse where
  lower := P.upper
  upper := P.lower
  label := P.label
  exists_lower := let ⟨g, b, h⟩ := P.exists_upper; ⟨g, b, h.reverse⟩
  exists_upper := let ⟨g, a, h⟩ := P.exists_lower; ⟨g, a, h.reverse⟩
  exists_label := by
    obtain ⟨κ, hκ⟩ := P.exists_label
    refine ⟨κ, hκ.trans ?_⟩
    rw [chernLabel, inf_comm]
    rfl

/-- Pairs from the other side and diffeomorphisms. -/
theorem turn_move (g : Diffeo F F') (P : BodyPair F) : (P.move g).turn = P.turn.move g.reverse :=
  rfl

variable {P Q : BodyPair F}

/-- A surgery of the second handlebody from the other side. -/
theorem IsUpperSurgery.turn (h : P.IsUpperSurgery Q) : P.turn.IsLowerSurgery Q.turn :=
  ⟨h.lower_eq, h.left, h.right, h.isSurgery.reverse⟩

/-- A surgery of the first handlebody from the other side. -/
theorem IsLowerSurgery.turn (h : P.IsLowerSurgery Q) : P.turn.IsUpperSurgery Q.turn :=
  ⟨h.upper_eq, h.left, h.right, h.isSurgery.reverse⟩

end BodyPair

end FurtherProofs.FloerNaturality

end
