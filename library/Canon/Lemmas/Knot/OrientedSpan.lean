/-
Two-sided spanning surfaces of links in Euclidean three-space.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.Surface.TypeCompact

/-!
# Two-sided spanning surfaces

A Seifert surface of a knot is asked to be a surface of some genus, that is, to be homeomorphic
to a standard model (`Knot.IsSeifertSurface`).  The surfaces produced by geometric constructions
such as level sets or cutting and pasting come without such a homeomorphism: what one sees is
that they are compact, connected, smooth with boundary the knot, and two-sided.  This file names
that condition, so that the constructions and the recognition of the topological type can be
stated separately.

## Main definitions

* `Knot.IsOrientedSpan L F ν`: the set `F` is a compact connected smooth surface in `ℝ³` whose
  boundary is the link `L`, and `ν` is a continuous field of unit normals along `F`.

## Main statements

* `Knot.IsOrientedSpan.carrier_subset`: the link lies in the surface.
* `Knot.IsOrientedSpan.of_isSeifertSurface`: a Seifert surface with a continuous unit normal
  field is a two-sided spanning surface.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The set `F` is a *two-sided spanning surface* of the link `L` of `ℝ³`, with unit normal field
`ν`: `F` is compact and connected; near each of its points off the link it is a smooth surface
without boundary and near each point of the link a smooth surface whose boundary curve is the
link; and `ν` is continuous on `F`, of length one there, and orthogonal at every point of `F` to
the velocity of every curve that starts at that point and stays in `F`.  Nothing is asked of `ν`
off `F`, and no homeomorphism with a model surface is asked. -/
structure IsOrientedSpan (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The surface is compact. -/
  isCompact : IsCompact F
  /-- The surface is connected. -/
  isConnected : IsConnected F
  /-- Off the link the surface is smooth without boundary. -/
  isSurfaceAt : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p
  /-- Along the link the surface is smooth with boundary curve the link. -/
  isSurfaceWithEdgeAt : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p
  /-- The normal field is continuous along the surface. -/
  continuousOn : ContinuousOn ν F
  /-- The normal field has length one along the surface. -/
  norm_eq_one : ∀ p ∈ F, ‖ν p‖ = 1
  /-- The normal field is orthogonal to the velocity of every curve in the surface. -/
  inner_eq_zero : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
    (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0

/-- The link lies in each of its two-sided spanning surfaces. -/
theorem IsOrientedSpan.carrier_subset (h : IsOrientedSpan L F ν) : L.carrier ⊆ F :=
  fun p hp => (h.isSurfaceWithEdgeAt p hp).mem hp

/-- A two-sided spanning surface is a closed set. -/
theorem IsOrientedSpan.isClosed (h : IsOrientedSpan L F ν) : IsClosed F :=
  h.isCompact.isClosed

/-- The opposite normal field is a normal field of the same two-sided spanning surface. -/
theorem IsOrientedSpan.neg (h : IsOrientedSpan L F ν) : IsOrientedSpan L F fun p => -ν p where
  isCompact := h.isCompact
  isConnected := h.isConnected
  isSurfaceAt := h.isSurfaceAt
  isSurfaceWithEdgeAt := h.isSurfaceWithEdgeAt
  continuousOn := h.continuousOn.neg
  norm_eq_one := fun p hp => by rw [norm_neg, h.norm_eq_one p hp]
  inner_eq_zero := fun γ w hγ hw => by rw [inner_neg_left, h.inner_eq_zero γ w hγ hw, neg_zero]

/-- A Seifert surface of a knot together with a continuous field of unit normals along it is a
two-sided spanning surface of the knot. -/
theorem IsOrientedSpan.of_isSeifertSurface {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSeifertSurface K F) (hc : ContinuousOn ν F) (h1 : ∀ p ∈ F, ‖ν p‖ = 1)
    (h0 : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0) :
    IsOrientedSpan K F ν where
  isCompact := h.isCompact
  isConnected := h.isConnected
  isSurfaceAt := h.2.1
  isSurfaceWithEdgeAt := h.2.2
  continuousOn := hc
  norm_eq_one := h1
  inner_eq_zero := h0

end Knot
