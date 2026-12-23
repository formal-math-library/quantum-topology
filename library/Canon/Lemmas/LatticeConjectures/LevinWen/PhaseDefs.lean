/-
The phases of the gauge transformations in a pointed Levin–Wen model.
-/
import Canon.FusionTheory.LevinWen
import Canon.Lemmas.LatticeConjectures.LevinWen.VertexPhase

/-!
# The phases of gauge transformations

In a pointed theory with associativity scalar `ω` the three corner moves at a vertex multiply a
basis state by scalars. Their product is the phase of the vertex, and the product over the roots
of a branching, conjugated at the fusion vertices, is the phase of a gauge transformation.

## Main definitions

* `LatticeConjectures.orientSign`: inversion at the fusion vertices.
* `LatticeConjectures.gaugePhase`: the phase of a gauge transformation at a labelling.
-/

namespace LatticeConjectures

open LevinWen (vertexPhase)

variable {D V E F : Type*} [Finite D] [DecidableEq D] {G A : Type*} [Group G] [CommGroup A]

/-- A value at a root, inverted at the root of a fusion vertex, where the root leaves its vertex. -/
def orientSign (Γ : CombinatorialMapB D V E F) (dir : E → D) (r : D) (x : A) : A :=
  if dir (Γ.edge r) = r then x⁻¹ else x

/-- The phase of the gauge transformation by `g` at the labelling `l`: the product over the roots
of the vertex phases, read along the branching. -/
def gaugePhase [Fintype D] (Γ : CombinatorialMapB D V E F) (dir : E → D) (ω : G → G → G → A)
    (g : F → G) (l : D → G) : A :=
  ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir), orientSign Γ dir r
    (vertexPhase ω (g (Γ.face (dir (Γ.edge r)))) (g (Γ.face (Γ.rot r)))
      (g (Γ.face (Γ.flip (dir (Γ.edge r))))) (l (dir (Γ.edge (Γ.firstLeg dir r))))
      (l (dir (Γ.edge (Γ.secondLeg dir r)))))

end LatticeConjectures
