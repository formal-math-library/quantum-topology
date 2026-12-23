/-
Cofibre sequences of homotopy colimits induced by strict maps of diagrams.
-/
import Canon.Lemmas.HomotopyCoherent.HocolimCofibredMap
import Canon.Lemmas.HomotopyCoherent.HocolimMapInjective
import Canon.Lemmas.Topology.CollapseSuspend

/-!
# Cofibre sequences of homotopy colimits

Let `F`, `G` and `H` be homotopy coherent diagrams of compact Hausdorff pointed spaces on a
finite partially ordered set, and let `φ : F → G` and `ψ : G → H` be strict maps.  Suppose that
at every object the map of `φ` is injective with a cofibred image, and that the map of `ψ` is
surjective, sends exactly the image of the map of `φ` to the base point and is injective
elsewhere: at every object the space of `H` is the quotient of the space of `G` by the space of
`F`.  Then the same holds for the homotopy colimits: the induced maps
`hocolim F → hocolim G → hocolim H` form a cofibre sequence.

## Main results

* `HomotopyCoherentDiagram.Hocolim.isCofibreSequence_map`: the induced maps of the homotopy
  colimits form a cofibre sequence.
-/

universe v u w w' w''

open CategoryTheory Set Topology

namespace HomotopyCoherentDiagram

namespace Hocolim

variable {C : Type u} [Category.{v} C] {X : C → Type w} {X' : C → Type w'} {X'' : C → Type w''}
  [∀ c, TopologicalSpace (X c)] [∀ c, TopologicalSpace (X' c)] [∀ c, TopologicalSpace (X'' c)]
  {pt : ∀ c, X c} {pt' : ∀ c, X' c} {pt'' : ∀ c, X'' c}
  {F : HomotopyCoherentDiagram X pt} {G : HomotopyCoherentDiagram X' pt'}
  {H : HomotopyCoherentDiagram X'' pt''}

/-- **Objectwise cofibre sequences of diagrams induce a cofibre sequence of homotopy
colimits.**  Let `φ : F → G` and `ψ : G → H` be strict maps of homotopy coherent diagrams of
compact Hausdorff spaces on a finite partially ordered set in which the sequences of
non-identity morphisms have bounded length.  If every map of `φ` is injective with a cofibred
image, and every map of `ψ` is surjective, sends exactly the image of the map of `φ` to the
base point and identifies no two points outside this image, then the induced maps of the
homotopy colimits form a cofibre sequence. -/
theorem isCofibreSequence_map [Quiver.IsThin C] (hC : ∀ ⦃x y : C⦄, (x ⟶ y) → (y ⟶ x) → x = y)
    [Finite C] {m : ℕ} (hlen : Burnside.ChainLengthLE C m) [∀ c, CompactSpace (X c)]
    [∀ c, T2Space (X' c)] [∀ c, CompactSpace (X' c)] [∀ c, T2Space (X'' c)]
    [∀ c, CompactSpace (X'' c)] (φ : StrictMap F G) (ψ : StrictMap G H)
    (hφ : ∀ c, Function.Injective (φ.toFun c)) (hcof : ∀ c, Cofibred (range (φ.toFun c)))
    (hs : ∀ c, Function.Surjective (ψ.toFun c))
    (hker : ∀ c a, ψ.toFun c a = pt'' c ↔ a ∈ range (φ.toFun c))
    (hψ : ∀ c a a', ψ.toFun c a = ψ.toFun c a' → ψ.toFun c a ≠ pt'' c → a = a') :
    IsCofibreSequence (map φ) (map ψ) := by
  have hfin := finite_noIdentity_paths hlen
  have hcF : CompactSpace (Hocolim F).right := compactSpace F hlen
  have hcG : CompactSpace (Hocolim G).right := compactSpace G hlen
  have ht2 : T2Space (Hocolim G).right := t2Space G hC
  have hrange : range (map φ) = sub G fun c => {a | ψ.toFun c a = pt'' c} := by
    rw [range_map]
    exact congrArg (sub G) (funext fun c => Set.ext fun a => (hker c a).symm)
  refine ⟨(isClosedEmbedding_map hC φ hφ).isEmbedding, map_pt φ, ?_, ?_, map_pt ψ,
    isClosed_singleton⟩
  · rw [range_map]
    exact cofibred_sub_range φ (uniqueReduced hC G) hcof
  · rw [hrange]
    refine isCollapse_map hC ψ hs fun c a a' h => ?_
    by_cases ha : ψ.toFun c a = pt'' c
    · exact Or.inr ⟨ha, h ▸ ha⟩
    · exact Or.inl (hψ c a a' h ha)

end Hocolim

end HomotopyCoherentDiagram
