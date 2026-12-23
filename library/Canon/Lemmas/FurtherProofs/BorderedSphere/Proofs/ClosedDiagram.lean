/-
The closed diagram of a bordered diagram with a sphere as boundary.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FurtherProofs.BorderedSphere.Proofs.NiceDiagram

/-!
# The closed diagram

The circles of a diagram with sphere boundary form a diagram of a closed three-manifold, with the
puncture as basepoint.

## Main definitions

* `FurtherProofs.BorderedSphere.closedDiagram`: the closed diagram.

## Main results

* `FurtherProofs.BorderedSphere.isAdmissible_closedDiagram`: it is admissible with the diagram.
* `FurtherProofs.BorderedSphere.isNiceDiagram_closedDiagram`: it is nice with the pointed one.
-/

open scoped Manifold ContDiff Topology
open Set Function BorderedFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.BorderedSphere

variable {Z : PointedMatchedCircle 0} (H : AnalyticBorderedDiagram Z)

/-- **The closed diagram** of the circles with the puncture as basepoint. -/
@[reducible] def closedDiagram (hd : 0 < H.genus) : PointedDiagram where
  genus := H.genus
  k := 1
  d := H.genus
  d_add_one := rfl
  d_pos := hd
  Surface := H.Surface
  isOfType :=
    let ⟨e⟩ := H.genus_spec
    (Manifold3.isOfType_frontier_handlebody _).of_homeomorph e.symm
  lower := alphaCircle H
  upper := H.beta
  w _ := H.puncture
  lower_isSmoothEmbedding _ := (H.circle_spec.2.1 _).1
  upper_isSmoothEmbedding j := (H.circle_spec.1 j).1
  lower_disjoint _ _ h := H.circle_spec.2.2.2 ((Fin.cast_injective _).ne h)
  upper_disjoint := H.circle_spec.2.2.1
  transverse _ := H.transverse.1 _
  w_injective _ _ _ := Subsingleton.elim _ _
  w_notMem _ h := h.elim (fun h => (puncture_notMem H).1 (alphaUnion_system H H.beta ▸ h))
    (puncture_notMem H).2
  lower_component := (existsUnique_base H).1
  upper_component := (existsUnique_base H).2

variable {H} (hd : 0 < H.genus)

/-- The closed diagram is admissible with the diagram. -/
theorem isAdmissible_closedDiagram (h : H.IsProvinciallyAdmissible) :
    (closedDiagram H hd).IsAdmissible := by
  have h' := isAdmissible_iff.1 (isAdmissible_of_isProvinciallyAdmissible h)
  rwa [← range_const (ι := Fin 1) (c := H.puncture)] at h'

attribute [local instance] Canon.Floer.Heegaard.PointedHeegaardDiagram.topologicalSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.compactSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.t2Space
  Canon.Floer.Heegaard.PointedHeegaardDiagram.chartedSpace
  Canon.Floer.Heegaard.PointedHeegaardDiagram.isManifold

attribute [local implicit_reducible] surfaceFrame pointed

/-- The closed diagram is nice with the pointed diagram. -/
theorem isNiceDiagram_closedDiagram (hn : (pointed H).IsNice) :
    Manifold3.IsNiceDiagram (univ : Set H.Surface) (closedDiagram H hd).lower
      (closedDiagram H hd).upper (range (closedDiagram H hd).w) := by
  have h := Canon.Floer.Heegaard.CurveSystem.isNiceDiagram_of_isNice (H := (pointed H).curves)
    Topology.IsEmbedding.id (pointed H).isTransverse (pointed H).finite_crossings hn
    (n := H.genus) (α := alphaCircle H) (β := H.beta) (b := range (closedDiagram H hd).w)
    (image_id _).symm (image_id _).symm (image_id _).subset
  rwa [range_id] at h

end FurtherProofs.BorderedSphere

end
