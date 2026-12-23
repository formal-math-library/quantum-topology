import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.SpherePair.Graphs.Drawing
import Canon.Knot.LabelledPairing
import Canon.Lemmas.Links3.Proofs.Manifold3.ScharlemannFace

/-!
# The pairing of the intersection graphs of two sphere levels

Good levels of a gluing of two knot exteriors meet in arcs, which are drawn as a labelled graph on
either level. The proof matches the endpoints of the two graphs, and so they are paired in the
official sense.

## Main results

* `Published3.Links.SpherePairPairing.exists_pairing`: the official pairing of the two graphs, with
  the matching, the labels and the shift of the proof.
-/

open Canon.GordonLuecke Published3.Links.ScharlemannFace

namespace Published3.Links.SpherePairPairing

/-- **The two labelled graphs of a drawing are paired** in the official sense, with the matching of
the endpoints, the labels and the shift of the proof. -/
theorem exists_pairing {S : Canon.SpherePair.Gluing} {L : S.GoodLevels} (D : L.Drawing) :
    ∃ P : Knot.LabelledGraph.Pairing (toKnot D.dualMap) (toKnot D.knotMap),
      P.endpoint = D.paired.dart ∧ P.label = D.paired.label ∧ P.shift = D.paired.shift :=
  ⟨{ endpoint := D.pair
     endpoint_partner := D.flip_pairing
     label := windingLabel _ _
     fst_endpoint := D.pair_fst
     vertexSign_label _ := rfl
     shift := _
     periodic_label := periodic_windingLabel _ _
     exists_nsmul_of_label_eq _ _ := exists_eq_add_of_windingLabel_eq _ _
     label' := windingLabel _ _
     fst_endpoint_symm d := by
       simpa using (D.windingLabel_pair_snd (D.pair.symm d)).symm
     vertexSign_label' _ := rfl
     shift' := _
     periodic_label' := periodic_windingLabel _ _
     exists_nsmul_of_label'_eq _ _ := exists_eq_add_of_windingLabel_eq _ _ }, rfl, rfl, rfl⟩

end Published3.Links.SpherePairPairing
