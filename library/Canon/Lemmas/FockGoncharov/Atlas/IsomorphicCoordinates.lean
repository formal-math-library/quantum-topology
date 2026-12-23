/-
Coordinates are constant on isomorphism classes of framed local systems.
-/
import Canon.Lemmas.FockGoncharov.Atlas.Reconstruction

/-!
# Coordinates of isomorphic framed local systems

The flags at the corners of every triangle move with a change of trivialisation, and the vertex
and edge functions do not see it.

## Main results

* `FockGoncharov.HasCoordinates.of_isIsomorphic`: the domain of a chart is closed under
  isomorphism, and the coordinates are constant on each class.
-/

open Surface Filter Topology
open scoped MatrixGroups

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E} {σ : E → F × Fin 3}
  {L L' : FramedLocalSystem K m P}

/-- **Isomorphic systems have the same coordinates**: a system isomorphic to one with coordinates
`x` is generic and has the coordinates `x`. -/
theorem HasCoordinates.of_isIsomorphic (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
    {x : ChartIndex F E m → K} (h : HasCoordinates T σ L x) (hL : L.IsIsomorphic L') :
    HasCoordinates T σ L' x := by
  obtain ⟨η, hη⟩ := hL
  refine ⟨fun f => ?_, fun e => ?_⟩
  · obtain ⟨G, hG, hgen, hx⟩ := h.1 f
    exact ⟨fun i => η (T.faceMap f triangleCentre) • G i, fun i => (hG i).map hη,
      isGenericTriple_smul hgen _, fun a => (hx a).trans (vertexCoordinate_smul _ G _).symm⟩
  · obtain ⟨hs, g, l, hgl, hne, H, h0, h1, h2, h3, hx⟩ := h.2 e
    have hp : T.faceMap g (triangleMid l) = T.faceMap (σ e).1 (triangleMid (σ e).2) :=
      (T.sideMid_eq (Ne.symm hne) ((hσ e).trans hgl.symm)).symm
    refine ⟨hs, g, l, hgl, hne,
      fun i => η (T.faceMap (σ e).1 (triangleMid (σ e).2)) • H i,
      h0.map hη, ?_, h2.map hη, h3.map hη, fun a => (hx a).trans (edgeCoordinate_smul _ H _).symm⟩
    have e1 := h1.map hη
    rw [hp] at e1
    exact e1

end FockGoncharov
