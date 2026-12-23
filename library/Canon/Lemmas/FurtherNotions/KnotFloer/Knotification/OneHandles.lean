/-
The manifold of the knot of a link is reached by surgeries on framed zero-spheres.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.Compact
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Surgeries

/-!
# One-handles from a link to its knot

Two components of a link are joined through a one-handle, so surgeries on framed zero-spheres lead
from a closed connected manifold with a link to the manifold with the knot of the link.

## Main results

* `FurtherNotions.KnotFloer.IsKnotification.exists_reflTransGen_isOneHandleSurgery`.
-/

open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

open FurtherProofs.RibbonDiagrams

/-- **One-handles** lead from the manifold with a link to that with its knot. -/
theorem IsKnotification.exists_reflTransGen_isOneHandleSurgery {X Y : Type} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] {l : ℕ} {o : Manifold.Orientation (𝓡 3) X} {L : Knot.Link (𝓡 3) X l}
    {o' : Manifold.Orientation (𝓡 3) Y} {K' : Knot.Link (𝓡 3) Y 1} (h : IsKnotification o' K' o L) :
    ∀ [CompactSpace X] [ConnectedSpace X], ∃ (_ : CompactSpace Y), Relation.ReflTransGen
      IsOneHandleSurgery (⟨X, o⟩ : BordismB.ClosedOrientedManifold 3) ⟨Y, o'⟩ := by
  induction h with
  | knot => exact ⟨‹_›, .refl⟩
  | join h _ ih =>
    intro _ _
    obtain ⟨_, hc⟩ := h.compactSpace_connectedSpace
    obtain ⟨hY, hs⟩ := ih
    obtain ⟨S, i, B, -, h₁, h₂, h₃, h₄, h₅, -⟩ := h
    exact ⟨hY, .head ⟨hc, S, i, B, h₁, h₂, h₃, h₄, h₅⟩ hs⟩

end FurtherNotions.KnotFloer
