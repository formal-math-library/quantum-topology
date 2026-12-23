/-
Systems of circles of diagrams with one basepoint.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.ISO.WitnessedSegments

/-!
# Systems of circles with one basepoint

In a diagram with one basepoint the systems of circles of the diagram are the attaching families
at the basepoint.

## Main results

* `FloerTheory.AbsoluteGrading.isAttachingFamily_of_isDiagramFamily`,
  `isDiagramFamily_of_isAttachingFamily`: the two directions.
-/

open Set Manifold3 HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {D : PointedDiagram}

/-- With one basepoint the circles of a diagram family are attaching circles. -/
theorem isAttachingFamily_of_isDiagramFamily (hk : D.k = 1)
    {c : Fin D.d → Circle → D.Surface} (h : Isotopy.IsDiagramFamily D c) (m : Fin D.k) :
    IsAttachingFamily c (D.w m) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  refine ⟨h.isSmoothEmbedding, h.disjoint, isPreconnected_of_forall (D.w m) fun p hp => ?_,
    h.w_notMem m⟩
  obtain ⟨k, hkp, -⟩ := h.component p hp
  exact ⟨_, connectedComponentIn_subset _ _, Subsingleton.elim k m ▸ hkp,
    mem_connectedComponentIn hp, isPreconnected_connectedComponentIn⟩

/-- An attaching family at the only basepoint of a diagram is a family of a diagram. -/
theorem isDiagramFamily_of_isAttachingFamily (hk : D.k = 1)
    {c : Fin D.d → Circle → D.Surface} {m : Fin D.k} (h : IsAttachingFamily c (D.w m)) :
    Isotopy.IsDiagramFamily D c := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  exact ⟨h.1, h.2.1, fun n => by rw [Subsingleton.elim n m]; exact h.2.2.2, fun p hp =>
    ⟨m, h.2.2.1.subset_connectedComponentIn hp subset_rfl h.2.2.2,
      fun _ _ => Subsingleton.elim _ _⟩⟩

end FloerTheory.AbsoluteGrading

end
