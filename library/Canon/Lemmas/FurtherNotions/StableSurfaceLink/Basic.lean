/-
Stable equivalence of links in thickened surfaces, with connected surfaces all the way.
-/
import Canon.Virtual.StableDiffeomorphism
import Canon.Lemmas.Virtual.StablePairs

/-!
# Stable equivalence through connected surfaces

Boden and Chrisman define the stable equivalence of links in thickened surfaces for connected
surfaces: every surface of a chain of moves is connected.  The relations of the library allow
disconnected surfaces on the way.  This file has the relations in which every surface is
connected.

* `ConnectedStablyDiffeomorphic`: the moves are isotopies, oriented diffeomorphisms of the
  thickened surfaces and destabilisations, with their inverses.
* `ConnectedStablyEquivalent`: the diffeomorphisms are those of product form.
* `connectedSpace_of_isVerticalDestabilisation`: a surface which a destabilisation leaves
  connected was connected before it.
* `connectedStablyDiffeomorphic_iff_of_n_eq_one`: for knots disconnected surfaces give nothing new.
-/

open scoped Manifold ContDiff
open Virtual

namespace FurtherNotions.StableSurfaceLink

/-- Stable equivalence of oriented links in connected thickened surfaces: a finite chain of
isotopies, oriented diffeomorphisms of the thickened surfaces, destabilisations and their
inverses, in which every surface is connected. -/
def ConnectedStablyDiffeomorphic : SurfaceLink → SurfaceLink → Prop :=
  Relation.EqvGen fun P Q => ConnectedSpace P.S ∧ ConnectedSpace Q.S ∧
    (P.IsIsotopic Q ∨ P.IsOrientedDiffeomorphic Q ∨ P.IsVerticalDestabilisation Q)

/-- The same relation with moves of product form only, which keep the lower boundary surface
below. -/
def ConnectedStablyEquivalent : SurfaceLink → SurfaceLink → Prop :=
  Relation.EqvGen fun P Q => ConnectedSpace P.S ∧ ConnectedSpace Q.S ∧
    (P.IsIsotopic Q ∨ P.IsProductIsomorphic Q ∨ P.IsVerticalDestabilisation Q)

variable {P Q : SurfaceLink}

/-- A chain through connected surfaces is a chain. -/
theorem ConnectedStablyDiffeomorphic.orientedStablyDiffeomorphic
    (h : ConnectedStablyDiffeomorphic P Q) : P.OrientedStablyDiffeomorphic Q :=
  h.mono fun _ _ h => h.2.2

/-- A chain of moves of product form through connected surfaces is a chain of such moves. -/
theorem ConnectedStablyEquivalent.orientedStablyEquivalent
    (h : ConnectedStablyEquivalent P Q) : P.OrientedStablyEquivalent Q :=
  h.mono fun _ _ h => h.2.2

/-- A surface which a destabilisation leaves connected was connected before it: cutting along a
curve and capping never joins two components. -/
theorem connectedSpace_of_isVerticalDestabilisation (h : P.IsVerticalDestabilisation Q)
    [ConnectedSpace Q.S] : ConnectedSpace P.S := by
  obtain ⟨c, g, hn, ⟨hsrc, ⟨D₁, D₂, ⟨d, -, -, -, hd⟩, -, -, htgt⟩, -⟩, hc, -⟩ := h
  have hD : (D₁ ∪ D₂).Nonempty :=
    ⟨d 0, Or.inl (hd ▸ ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)⟩
  have : Nonempty P.S := ⟨c 0 0⟩
  have hP : PreconnectedSpace P.S := by
    by_contra hP
    exact not_preconnectedSpace_of_cut g.toOpenPartialHomeomorph
      (isPreconnected_carrier_of_one c) hsrc hD
      (htgt ▸ disjoint_compl_left) hP inferInstance
  exact ⟨inferInstance⟩

/-- A link diffeomorphic to one in a connected thickened surface lies in a connected one. -/
theorem connectedSpace_of_isOrientedDiffeomorphic (h : P.IsOrientedDiffeomorphic Q)
    [ConnectedSpace Q.S] : ConnectedSpace P.S := by
  obtain ⟨Φ, -, -, -⟩ := h
  exact (Prod.fst_surjective.comp Φ.symm.surjective).connectedSpace
    (continuous_fst.comp Φ.symm.continuous)

/-- The surface of a knot is connected, as each of its components meets the knot. -/
theorem connectedSpace_of_n_eq_one (h : P.n = 1) : ConnectedSpace P.S := by
  have key : ∀ {n : ℕ} (L : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) n), n = 1 →
      IsPreconnected L.carrier := by
    rintro _ L rfl
    exact isPreconnected_carrier_of_one L
  have := P.preconnectedSpace_of_isPreconnected_carrier (key P.link h)
  have : Nonempty P.S := ⟨(P.link ⟨0, h ▸ Nat.one_pos⟩ 0).1⟩
  exact ⟨inferInstance⟩

/-- A move keeps the number of components. -/
theorem n_eq_of_move
    (h : P.IsIsotopic Q ∨ P.IsOrientedDiffeomorphic Q ∨ P.IsVerticalDestabilisation Q) :
    P.n = Q.n := by
  rcases h with ⟨L, -, -, -, rfl⟩ | ⟨-, σ, -⟩ | ⟨-, -, hn, -⟩
  · rfl
  · simpa using Fintype.card_congr σ
  · exact hn

/-- **Knots.** Every chain of moves between knots passes through connected surfaces, so the
relation which allows disconnected surfaces is the one in which every surface is connected. -/
theorem connectedStablyDiffeomorphic_iff_of_n_eq_one (h : P.n = 1) :
    ConnectedStablyDiffeomorphic P Q ↔ P.OrientedStablyDiffeomorphic Q := by
  refine ⟨fun h => h.orientedStablyDiffeomorphic, fun hPQ => ?_⟩
  have key : P.n = Q.n ∧ (P.n = 1 → ConnectedStablyDiffeomorphic P Q) := by
    clear h
    induction hPQ with
    | rel A B hs =>
      exact ⟨n_eq_of_move hs, fun hA => .rel _ _ ⟨connectedSpace_of_n_eq_one hA,
        connectedSpace_of_n_eq_one (n_eq_of_move hs ▸ hA), hs⟩⟩
    | refl A => exact ⟨rfl, fun _ => .refl _⟩
    | symm A B _ ih => exact ⟨ih.1.symm, fun hB => .symm _ _ (ih.2 (ih.1.trans hB))⟩
    | trans A B C _ _ ih₁ ih₂ =>
      exact ⟨ih₁.1.trans ih₂.1, fun hA => .trans _ _ _ (ih₁.2 hA) (ih₂.2 (ih₁.1 ▸ hA))⟩
  exact key.2 h

end FurtherNotions.StableSurfaceLink
