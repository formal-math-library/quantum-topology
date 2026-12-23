/-
Inner pairs of a capped surface with the outer generators of their diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Capping
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.Pairs
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedGroups
import Canon.Lemmas.Sutured.GeneratorSpinc.FieldIndependence.Basic
import Canon.Sutured.DecomposingSurface

/-!
# Outer generators of inner pairs

A pair of circle families inside the surface of a capped balanced diagram is realised by a
balanced diagram with this surface and these circles.  A generator of the pair is outer for a
decomposing surface when its crossings have an outer structure in every such diagram.  Two inner
pairs are related when they are realised together and then have selected partners on these
generators; this relation is what is traced through the moves.

## Main definitions

* `FarFloer.Sutured.Nodes.IsRealisedBy`: a diagram with the circles of a pair.
* `FarFloer.Sutured.Nodes.pairOuter`: the outer generators of a pair.
* `FarFloer.Sutured.Nodes.OuterRelated`: the relation of inner pairs.

## Main results

* `FarFloer.Sutured.Nodes.OuterRelated.symm`, `FarFloer.Sutured.Nodes.OuterRelated.trans`.
-/

noncomputable section

open Set HeegaardFloer
open Manifold3 (circleSet)
open _root_.Sutured (SuturedManifold BalancedDiagram DecomposingSurface)
open FarFloer.Based (cappedDiagram)
open FarFloer.Based.Isotopy (withCircles)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.Nodes

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {K : Set D.Surface}
  {C : D.Capping K} {hs : 0 < D.size}

/-- The diagram `E` has the surface of `D` and, read on the capping, the circles of the pair. -/
structure IsRealisedBy (p : CirclePair (cappedDiagram C hs)) (E : BalancedDiagram γ) : Prop where
  /-- The surface is that of `D`. -/
  range_inclusion : range E.inclusion = range D.inclusion
  /-- The lower circles. -/
  lower : E.inclusion '' circleSet E.lower = D.inclusion '' (C.map.symm '' circleSet p.1)
  /-- The upper circles. -/
  upper : E.inclusion '' circleSet E.upper = D.inclusion '' (C.map.symm '' circleSet p.2)

/-- The generators of an inner pair whose crossings have outer structures. -/
def pairOuter (S : DecomposingSurface γ) {p : CirclePair (cappedDiagram C hs)}
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) :
    Set (withCircles hp.lower hp.upper hp.crosses).Generator :=
  {z | ∀ E, IsRealisedBy p E → ∀ q : Fin D.size → C.Closed,
    (SymmetricProductSpace.mk q : SymmetricProductSpace C.Closed D.size) = z.1 →
      ∀ s, E.HasClassAt (range (D.inclusion ∘ C.map.symm ∘ q)) s → S.IsOuter s}

/-- Both pairs are inner; one is realised if and only if the other is, and then their outer
generators are selected partners in both directions. -/
def OuterRelated (S : DecomposingSurface γ) (p q : CirclePair (cappedDiagram C hs)) : Prop :=
  ∃ (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q),
    ((∃ E, IsRealisedBy p E) ↔ ∃ E, IsRealisedBy q E) ∧
      ∀ E, IsRealisedBy p E →
        HasSelectedPartners (withCircles hp.lower hp.upper hp.crosses)
            (withCircles hq.lower hq.upper hq.crosses) (pairOuter S hp) (pairOuter S hq) ∧
          HasSelectedPartners (withCircles hq.lower hq.upper hq.crosses)
            (withCircles hp.lower hp.upper hp.crosses) (pairOuter S hq) (pairOuter S hp)

variable {S : DecomposingSurface γ} {p q r : CirclePair (cappedDiagram C hs)}

/-- The relation is symmetric. -/
theorem OuterRelated.symm (h : OuterRelated S p q) : OuterRelated S q p := by
  obtain ⟨hp, hq, hiff, hrel⟩ := h
  refine ⟨hq, hp, hiff.symm, fun E hE => ?_⟩
  obtain ⟨E', hE'⟩ := hiff.2 ⟨E, hE⟩
  exact (hrel E' hE').symm

/-- The relation is transitive. -/
theorem OuterRelated.trans (h : OuterRelated S p q) (h' : OuterRelated S q r) :
    OuterRelated S p r := by
  obtain ⟨hp, hq, hiff, hrel⟩ := h
  obtain ⟨_, hr, hiff', hrel'⟩ := h'
  refine ⟨hp, hr, hiff.trans hiff', fun E hE => ?_⟩
  obtain ⟨h₁, h₂⟩ := hrel E hE
  obtain ⟨E', hE'⟩ := hiff.1 ⟨E, hE⟩
  obtain ⟨h₁', h₂'⟩ := hrel' E' hE'
  exact ⟨h₁.trans h₁', h₂'.trans h₂⟩

end FarFloer.Sutured.Nodes

end
