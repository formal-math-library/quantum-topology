/-
Curves at a fork next to the rim of a planar handlebody.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkDisc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.JoinedPairs
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimPush

/-!
# Curves at a fork

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsVertical`: curves which follow the collar near the rim.
* `FurtherTheorems.GraphLikeBasis.IsForkState`: curves which are a state off a fork disc and join the
  three bundles of strands apart in it.
* `FurtherTheorems.GraphLikeBasis.IsDrawnOver`: curves with a drawing in the collar over an arc.
-/

open scoped Manifold ContDiff
open BordismB Set Skein Skein.StripGraph TemperleyLiebB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] {S E : ExtendedSurface}

/-- The curves `C` follow the lines of the collar near the rim, down to the depth `ε`. -/
def IsVertical (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ) (ε : ℝ) (C : Set F) :
    Prop :=
  ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, (shadow H κ r y ∈ C ↔ shadow H κ 0 y ∈ C)

/-- The curves `C'` are the curves `C` with the **drawing** `Y`, of depth at most `d`, in the collar
over the arc `ξ`.  Off the arc they follow the lines of the collar there. -/
structure IsDrawnOver (H : ExtendedBordismB E S) (κ : H.toBordismB.carrier → F × ℝ)
    (ξ : ℝ → S.surface.carrier) (d : ℝ) (Y : Set (ℝ × ℝ)) (C C' : Set F) : Prop where
  /-- Below the collar nothing changes. -/
  off : ∀ x, (∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 d, shadow H κ r y ≠ x) → (x ∈ C' ↔ x ∈ C)
  /-- The curves in the collar. -/
  mem_iff : ∀ y ∈ levelZero H κ, ∀ r ∈ Icc 0 d, (shadow H κ r y ∈ C' ↔
    (∃ z ∈ Y, z.2 = r ∧ ξ z.1 = y) ∨ shadow H κ 0 y ∈ C ∧ y ∉ ξ '' Icc (-1) 1)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE : ℕ}

/-- The curves `C` are a **state off the fork disc** `B` of the half-edges `h₁`, `h₂`, `h₃`: off the
fork they are as in a state with the diagrams `D`, and in the disc they join the three bundles of
strands, at the end of `h₃` and on the rim, apart. -/
structure IsForkState (G : StripGraph F nV nE) (h₁ h₂ h₃ : Fin nE × Bool) (B : Set F)
    (σ : Fin nE → ℕ) (D : ∀ e, Diagram (σ e) (σ e)) (C : Set F) : Prop where
  /-- The curves run in the graph or in the disc. -/
  subset : C ⊆ G.pointSurface ∪ B
  /-- They cross the ends of the strips, but for the inner ends at the fork, in the ends of
  strands. -/
  gate : ∀ h, h ≠ h₁ → h ≠ h₂ → C ∩ stripEnd G h = range (G.endPoint σ h.1 h.2)
  /-- In the other strips they are paired as the diagrams say. -/
  strip : ∀ e, e ≠ h₁.1 → e ≠ h₂.1 → ∀ x ∈ C ∩ edgeStrip G e, ∃ a,
    connectedComponentIn (C ∩ edgeStrip G e) x ∩ range (G.diagramPoint σ e) =
      {G.diagramPoint σ e a, G.diagramPoint σ e ((D e).1 a)}
  /-- In the discs of the other vertices they join ends of different half-edges. -/
  disc : ∀ v, (G.halfEdges v).card ≠ 1 → v ≠ G.ends h₃.1 h₃.2 → ∀ x ∈ C ∩ G.disc v,
    ∃ h ∈ G.halfEdges v, ∃ h' ∈ G.halfEdges v, h ≠ h' ∧ ∃ k k',
      connectedComponentIn (C ∩ G.disc v) x ∩ G.vertexPoints σ v =
        {G.endPoint σ h.1 h.2 k, G.endPoint σ h'.1 h'.2 k'}
  /-- In the fork disc they join the three bundles apart. -/
  join : JoinsApart (C ∩ B) ![range (G.endPoint σ h₃.1 h₃.2), range (G.endPoint σ h₁.1 !h₁.2),
    range (G.endPoint σ h₂.1 !h₂.2)]

end FurtherTheorems.GraphLikeBasis
