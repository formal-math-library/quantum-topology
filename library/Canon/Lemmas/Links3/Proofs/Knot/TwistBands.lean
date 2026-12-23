import Canon.Bridge.Proofs.Knot.TwistSeifertMatrix
import Canon.Lemmas.Surface.FirstHomology
import Canon.StandardForms.AlexanderBreadth

/-!
# The two plumbed bands and their twisted edge

The explicit surface `Knot.TwistModel.surface` of the computation of the Seifert matrix of the twist
knots is a connected Seifert surface of genus one of its edge.  The edge
`Knot.TwistModel.twistedEdge n` of the bands, after `n` full twists of one band and one negative
full twist of the other, is the official double twist knot `J(-2, 2n)`.

## Main results

* `Published3.Links.TwistBands.isConnectedSeifertSurface_surface`: the surface.
* `Published3.Links.TwistBands.isDoubleTwist_twistedEdge`: the twisted edge.
-/

open scoped Manifold

namespace Published3.Links.TwistBands

open Knot.TwistModel (surface edgeKnot twistedKnot twistedEdge)

/-- **The two plumbed bands** are a connected Seifert surface of genus one of their edge. -/
theorem isConnectedSeifertSurface_surface :
    StandardForms.AlexanderBreadth.IsConnectedSeifertSurface edgeKnot surface 1 := by
  refine ⟨⟨_, Knot.TwistModel.isOrientedSurface⟩, ?_⟩
  obtain ⟨g, hg⟩ := Knot.TwistModel.isOrientedSurface.1
  obtain ⟨x₀, -, b, -⟩ := Knot.TwistModel.exists_basis_surface
  obtain ⟨e⟩ := Surface.IsOfType.nonempty_addEquiv_abelianization (m := 0) hg x₀
  have h := e.toIntLinearEquiv.finrank_eq
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, Module.finrank_fin_fun] at h
  obtain rfl : g = 1 := by omega
  exact hg

/-- **The twisted edge** of the bands, as a knot of the 3-sphere, is the official double twist knot
`J(-2, 2n)`. -/
theorem isDoubleTwist_twistedEdge (n : ℤ) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, (∀ i t, K i t = twistedEdge n t) ∧
      Knot.IsDoubleTwist (-2) (2 * n) K.toSphere := by
  refine ⟨twistedKnot n, fun _ _ => rfl, ?_⟩
  obtain ⟨P, o, slot, hiso, hopp, hpartner, hover, hsign, hinj, hsurj, hedge, hloops, hcr⟩ :=
    Knot.exists_slots_doubleTwistDiagram n
  obtain ⟨L, hL, D, hD, hDL⟩ := (Knot.TwistModel.isDiagramOf_twistedKnot hopp hpartner hover hsign
    hinj hsurj hedge hloops hcr).toSphere
  obtain ⟨o', hD'⟩ := Diagram.PD.Presents.of_iso hD hiso.symm
  exact ⟨o', L, hL, D, hD', hDL⟩

end Published3.Links.TwistBands
