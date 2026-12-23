/-
Taut foliations of graph manifolds whose groups are left-orderable.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeGroup
import Canon.Lemmas.FurtherProofs.GraphManifold.HeightFoliation
import Canon.Lemmas.FurtherProofs.GraphManifold.OrderAction
import Canon.Lemmas.FurtherProofs.GraphManifold.TreeFoliation

/-!
# From left orders to taut foliations

A left order of the group of a closed graph manifold gives an action of the group on the line for
which the fibres of all pieces move one point.  The pieces have taut foliations with this action as
holonomy, which are glued along the tori.

## Main results

* `GraphManifold.ClosedCode.Realises.exists_codimensionFoliation`: the foliation.
-/

open Group Topology.Pseudogroup

universe u

namespace FurtherProofs.GraphManifold

/-- **Left-orderable graph manifolds have taut foliations.**  Let the closed manifold `Y` be made of
the pieces of a reduced tree, and let its group be non-trivial and left-orderable, with finite
abelianisation.  Then `Y` has a taut foliation of codimension one that is co-orientable. -/
theorem ClosedCode.Realises.exists_codimensionFoliation {c : ClosedCode} {Y : Type u}
    [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] (h : c.Realises Y)
    (hc : c.IsReduced) (x : Y) [Finite (Abelianization (FundamentalGroup Y x))]
    [Nontrivial (FundamentalGroup Y x)] (hx : LeftOrderable (FundamentalGroup Y x)) :
    ∃ F : CodimensionFoliation 3 1 Y, IsCoorientable F ∧ IsTopologicallyTaut F := by
  obtain ⟨ρ, t, h₁, h₂⟩ := (h.isGroup x).exists_acts hc hx
  obtain ⟨H, hH⟩ := h.exists_isTautFoliation h₁ h₂
  exact hH.exists_codimensionFoliation

end FurtherProofs.GraphManifold
