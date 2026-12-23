import Canon.Lemmas.Links3.Proofs.CGP.DepictsMotion
import Canon.Lemmas.Links3.Proofs.CGP.DrawnUnknot
import Canon.Lemmas.Links3.Proofs.CGP.SurgeryDiagram
import Canon.Published3.CGP.UnknotTriple

/-!
# The diagram of the coloured circle without surgery

The proofs on coloured triples present the 3-sphere with a coloured unknot by a minimum and a
maximum, without surgery.  This is a diagram of the official surgery diagram without surgery
components whose graph is the coloured unknot.

## Main result

* `Published3.Links.isDiagramOf_circleDiagram`
-/

open Set Canon Canon.RibbonGraphExamples QuantumGroup UnrolledSl2
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- **The diagram of the coloured circle** is one of the official surgery diagram without surgery
components whose graph is the coloured unknot. -/
theorem isDiagramOf_circleDiagram (X : WeightModuleB r) :
    IsDiagramOf (circleDiagram (CGP.Bridge.toOtherObj X))
      (SurgeryDiagram.ofGraph (RibbonGraph.unknot X)) := by
  obtain ⟨Φ, hΦ⟩ := DrawnUnknot.exists_isCarriedBy_roundCircle (CGP.Bridge.toOtherObj X)
  set S := SurgeryDiagram.ofGraph (RibbonGraph.unknot X)
  let R : (surgeryRest S).Realisation := (DrawnUnknot.realisation X).withoutAnnuli _
  have h1 : (surgeryRest S).graph.ribbons = 1 := by
    show Fintype.card {ρ // ρ ∉ Finset.univ.image S.component} = 1
    refine (Fintype.card_congr (Equiv.subtypeUnivEquiv fun ρ hρ => ?_)).trans (Fintype.card_fin 1)
    obtain ⟨i, -⟩ := Finset.mem_image.1 hρ
    exact i.elim0
  have hR := DrawnUnknot.isCarriedBy_embedded (f := id) contMDiff_id R
    (CGP.weightLabelling (surgeryRest S).colouring) RibbonGraphB.isEmbeddingOn_ofCoords3
    (subset_univ _) (surgeryRest S).not_isFree_empty h1 rfl (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (U := CGP.Bridge.toOtherObj X) fun _ => rfl
  refine ⟨R, Equiv.refl (Fin 0), depicts_of_motion (L' := surgeryLink S) (depicts_circleDiagram _) Φ
    (Equiv.refl (Fin 0)) (fun i => i.elim0) (fun i => i.elim0) ?_ rfl ?_⟩
  · exact EmbeddedRibbonGraph.IsCarriedBy.trans (f := Φ.toFun 1) (g := id)
      (Φ.smooth_at 1).contMDiff contMDiff_id
      (fun y => by rw [differential, mfderiv_id]; exact Function.injective_id) hΦ hR
  · rw [R.image_embedded]
    exact disjoint_surgeryLink S

end Published3.Links

end
