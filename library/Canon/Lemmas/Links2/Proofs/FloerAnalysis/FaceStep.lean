/-
The face permutation of a dart map of the Floer proofs and the official face-tracing permutations.
-/
import Canon.Lemmas.FloerAnalysis.NICE.DartMap
import Canon.Skein.Teichmuller.Fock.RibbonGraph
import Canon.Surface.EmbeddedSphereGraph

/-!
# The face permutation of a dart map

Two transverse families of circles on a surface form a graph with four darts at every vertex, and
the proofs record it as a `FloerAnalysis.DartMap`.  Its permutation `next` runs through the corners
of a region.  It is the official face-tracing permutation: that of the embedded graph when the
surface is the sphere, and that of the ribbon graph with the same darts on every surface.

## Main statements

* `Published2.Links.DartMap.next_eq_faceStep`, `Published2.Links.DartMap.next_ofSphereGraph`:
  graphs in the sphere.
* `Published2.Links.DartMap.next_eq_facePerm`: ribbon graphs.
-/

namespace Published2.Links.DartMap

open _root_.FloerAnalysis (DartMap)

/-- The face permutation of a dart map is the step to the other end of the edge followed by the
inverse rotation, as there are four darts at every vertex. -/
theorem next_eq_symm_mul {H : Type*} (M : DartMap H) : M.next = M.rot.symm * M.flip := by
  ext h
  exact (M.rot.symm_apply_eq.2 (M.rot_four (M.flip h)).symm).symm

section Sphere

variable {V D : Type*} (G : Surface.EmbeddedSphereGraph V D)

/-- **Graphs in the sphere.**  If a dart map has the darts of a graph embedded in the sphere, with
the same rotation and the same edges, its face permutation is the official face-tracing permutation
of the graph. -/
theorem next_eq_faceStep {M : DartMap D} (hr : M.rot = G.rotation) (hf : M.flip = G.flip) :
    M.next = G.faceStep := by
  rw [next_eq_symm_mul, hr, hf]
  rfl

/-- A graph embedded in the sphere with four darts at every vertex and with a colouring of its edges
that alternates around every vertex, as a dart map. -/
def ofSphereGraph (h4 : ∀ d, G.rotation (G.rotation (G.rotation (G.rotation d))) = d)
    (h2 : ∀ d, G.rotation (G.rotation d) ≠ d) (c : D → Bool)
    (hc : ∀ d, c (G.rotation d) = !c d) (hc' : ∀ d, c (G.flip d) = c d) : DartMap D where
  rot := G.rotation
  flip := G.flip
  colour := c
  rot_four := h4
  rot_rot_ne := h2
  flip_flip := G.flip_flip
  flip_ne := G.flip_ne
  colour_rot := hc
  colour_flip := hc'

/-- The face permutation of the dart map of a graph in the sphere is the official face-tracing
permutation of the graph. -/
theorem next_ofSphereGraph (h4 : ∀ d, G.rotation (G.rotation (G.rotation (G.rotation d))) = d)
    (h2 : ∀ d, G.rotation (G.rotation d) ≠ d) (c : D → Bool)
    (hc : ∀ d, c (G.rotation d) = !c d) (hc' : ∀ d, c (G.flip d) = c d) :
    (ofSphereGraph G h4 h2 c hc hc').next = G.faceStep :=
  next_eq_faceStep G rfl rfl

end Sphere

section RibbonGraph

variable {H : Type} [Fintype H] [DecidableEq H] (M : DartMap H)

/-- The ribbon graph of a finite dart map: the same darts with the same rotation and edges. -/
def toRibbonGraph : CombinatorialMap where
  H := H
  rot := M.rot
  opp := M.flip
  opp_opp := M.flip_flip
  opp_ne := M.flip_ne

/-- **Ribbon graphs.**  The face permutation of a finite dart map, on any surface, is the official
face permutation of its ribbon graph. -/
theorem next_eq_facePerm : M.next = (toRibbonGraph M).facePerm :=
  next_eq_symm_mul M

end RibbonGraph

end Published2.Links.DartMap
