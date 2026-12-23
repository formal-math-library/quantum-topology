/-
Paired chains have forests of pushes.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.PairedAcyclic
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CoverComposition

/-!
# Forests of pushes of paired chains

Refined `13` times a paired chain has a forest of pushes over all vertices off the curve, each
pushed square sole free at its new vertices, after which the dual arrows have no cycle
(`FloerLinks.Lattice.pairedForests`).
-/

noncomputable section

open Grid.Cubical Relation
open FloerLinks.Detection

namespace FloerLinks.Lattice

open Classical in
/-- **Paired chains have forests of pushes.** -/
theorem pairedForests : PairedForests := by
  intro ι _ lo hi sq a h M
  obtain ⟨P⟩ := h.exists_tonguePlan
  obtain ⟨C⟩ := exists_doorCharts (k := 13) h.injective (by norm_num) h.curve P
  refine ⟨13, rfl, C.pairedForest M le_rfl rfl h, ?_, ?_, ?_⟩
  · exact C.pairedForest_all (M := M) le_rfl rfl h
  · exact fun r hr w hw _ => ⟨r, hr, C.pairedForest_soleFree le_rfl rfl h hr hw⟩
  · exact fun b hb t => DoorCharts.pairedForest_acyclic hb t

end FloerLinks.Lattice
