/-
The bundles of the deformations and the automorphisms of curves that are put together along a graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Basic
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundle

/-!
# The deformations of curves that are put together along a graph

The curves that are put together along a graph are given by the curves at its vertices.  A torus
turns the spheres of the edges.  It moves a deformation of such a curve if this smooths a node at
which an edge ends.  It moves an infinitesimal automorphism of the curve if this moves an end of an
edge that is neither a node nor a marked point.

## Main definitions

* `GromovWitten.CurveGraph.endWeight`: the weights of the tangent lines at the ends of edges.
* `GromovWitten.CurveGraph.nodeWeight`: the weights with which the nodes at the ends are smoothed.
* `GromovWitten.CurveGraph.defBundle`: the bundle of the deformations that the torus moves.
* `GromovWitten.CurveGraph.autBundle`: that of the infinitesimal automorphisms that it moves.
-/

noncomputable section

namespace GromovWitten.CurveGraph

open FixedMaps (TorusBundle)

variable {V E : Type} [DecidableEq V] {n : ℕ}

/-- The weight of the torus on the tangent line at the end of an edge.  The torus turns the sphere
of the edge `k` with the weight `c k` at its first end, the point `0`. -/
def endWeight (c : E → ℂ) (s : E × Bool) : ℂ :=
  if s.2 then -c s.1 else c s.1

variable (Γ : CurveGraph V E n)

/-- The ends of edges that are attached to a curve. -/
abbrev CurveEnd : Type :=
  {s : E × Bool // ¬ Γ.IsPoint (Γ.slotVertex (.inl s))}

/-- The ends of edges that are neither nodes nor marked points. -/
abbrev FreeEnd : Type :=
  {s : E × Bool // Γ.IsPoint (Γ.slotVertex (.inl s)) ∧
    (Γ.slots (Γ.slotVertex (.inl s))).length = 1}

/-- The marked point of the curve of a vertex to which the end of an edge is attached. -/
def endMark {Γ : CurveGraph V E n} (s : Γ.CurveEnd) : Fin (Γ.numPoints (Γ.slotVertex (.inl s.1))) :=
  ⟨Γ.place (.inl s.1), place_lt s.2⟩

/-- It has the number of the end among the ends and marked points there. -/
theorem getElem?_endMark {Γ : CurveGraph V E n} (s : Γ.CurveEnd) :
    (Γ.slots (Γ.slotVertex (.inl s.1)))[(endMark s : ℕ)]? = some (.inl s.1) :=
  Γ.getElem?_place _

variable [Fintype E]

/-- The ends of edges at a vertex. -/
def edgeEnds (v : V) : Finset (E × Bool) :=
  {s | Γ.slotVertex (.inl s) = v}

@[simp]
theorem mem_edgeEnds {Γ : CurveGraph V E n} {v : V} {s : E × Bool} :
    s ∈ Γ.edgeEnds v ↔ Γ.ends s.1 s.2 = v :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

/-- The points at which two edges meet. -/
abbrev DoublePoint : Type :=
  {v : V // Γ.IsPoint v ∧ (Γ.edgeEnds v).card = 2}

/-- The weight with which the torus smooths the node at the end of an edge that is attached to a
curve, or at a point where two edges meet: the sum of the weights of the two tangent lines. -/
def nodeWeight (c : E → ℂ) : Γ.CurveEnd ⊕ Γ.DoublePoint → ℂ :=
  Sum.elim (fun s => endWeight c s.1) fun v => ∑ s ∈ Γ.edgeEnds v.1, endWeight c s

/-- The **bundle of the infinitesimal automorphisms of the curves that the torus moves**: the
tangent lines at the ends of edges that are neither nodes nor marked points. -/
def autBundle (c : E → ℂ) : TorusBundle Γ.genus Γ.numPoints :=
  .pi fun s : Γ.FreeEnd => .line (Γ.slotVertex (.inl s.1)) (endWeight c s.1)

variable [Fintype V]

/-- The **bundle of the deformations of the curves that the torus moves**.  A node of an edge with
the curve of a vertex is smoothed in the tensor product of the tangent line of the curve with that
of the sphere, which is constant, and a node of two edges in a constant line. -/
def defBundle (c : E → ℂ) : TorusBundle Γ.genus Γ.numPoints :=
  .sum (.pi fun s : Γ.CurveEnd => .single _ (tangentBundle (endMark s)) (Γ.nodeWeight c (.inl s)))
    (.pi fun v : Γ.DoublePoint => .line v.1 (Γ.nodeWeight c (.inr v)))

end GromovWitten.CurveGraph
