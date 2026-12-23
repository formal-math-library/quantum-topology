/-
Lemmas only: vertices over the stages that a flavour admits.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.StageChain

/-!
# Vertices over admitted stages

A stage at the basepoint that a flavour admits for a structure has a vertex of this flavour over it.
For the flavours that ask only for weak admissibility this goes beyond the strongly admissible
stages.

## Main results

* `FurtherProofs.ContactClass.exists_vertex_over`: vertices over admitted stages.
-/

open Set FloerAnalysis FloerAnalysis.MOV HeegaardFloer

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Vertices over admitted stages.** -/
theorem exists_vertex_over {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
    {A : Stage X.toClosed} (hA : A.IsAdmissibleFor X.orientation f s)
    (hw : A.map '' range A.diagram.w = {X.basepoint}) :
    ∃ n : FloerVertex X f s, A.IsOver n.diagram := by
  obtain ⟨D, hD⟩ := exists_isDiagramOverStage A hA.1
  obtain ⟨-, h₁, h₂, h₃, h₄, h₅⟩ := id hD
  have hb : A.map '' range A.diagram.w = {D.inclusion D.basepoint} := by
    refine Subset.antisymm ?_
      (singleton_subset_iff.2 ⟨_, ⟨Fin.cast A.k_eq_one.symm 0, rfl⟩, h₅ _⟩)
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact h₅ m
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths (D := D)
  exact ⟨⟨D, J, singleton_eq_singleton_iff.1 (hb.symm.trans hw), (hD.isAdmissibleFor_iff hA.1).2 hA,
    hJ⟩, h₁, h₂, h₃, h₄, hb⟩

end FurtherProofs.ContactClass

end
