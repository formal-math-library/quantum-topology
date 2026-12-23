/-
A rational homology sphere has as many classes of nowhere zero fields as its first homology.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.HeegaardFloer.Proofs.DiagramExists
import Canon.Lemmas.HeegaardFloer.Proofs.SpinClassCount

/-!
# The number of `Spin^c` structures of a rational homology sphere

A diagram of a rational homology sphere has generators with every label in a group of the order
of the first homology, two generators having one label exactly when they are joined by a class of
discs, and so exactly when they have one structure.  There are no more structures than that.

## Main results

* `FloerTheory.NegativeDefinite.finite_and_natCard_vectorFieldClass`: the number is the order.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- **The number of `Spin^c` structures** of a rational homology sphere is the order of its first
homology. -/
theorem finite_and_natCard_vectorFieldClass {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) :
    Finite (Manifold.VectorFieldClass (𝓡 3) Y) ∧
      Nat.card (Manifold.VectorFieldClass (𝓡 3) Y) = Manifold3.firstHomologyOrder Y := by
  classical
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨D, hg, -⟩ := exists_analyticDiagram_genus_pos o
  obtain ⟨_, _, _, lab, -, -, hfin, hcard, hlab, hodd⟩ :=
    CrossingRing.exists_label_of_isRationalHomologySphere hY D hg
  choose rep hrep using fun η => Set.nonempty_of_ncard_ne_zero (hodd η).pos.ne'
  choose σ hσ using fun x => (SpinClass.existsUnique_mem_spinGenerators D x).exists
  obtain ⟨-, -, w, hw, -⟩ := hσ (rep 0)
  obtain ⟨hfinite, hle⟩ := SpinClass.card_vectorFieldClass_le hY D hg hw
  have hinj : Function.Injective fun η => σ (rep η) := fun η η' h => by
    have hy := hσ (rep η')
    rw [← show σ (rep η) = σ (rep η') from h] at hy
    exact (hrep η).symm.trans
      (((hlab _ _).1 (SpinClass.joined_of_mem_spinGenerators D (hσ (rep η)) hy)).trans (hrep η'))
  exact ⟨hfinite, hle.antisymm (hcard ▸ Nat.card_le_card_of_injective _ hinj)⟩

end FloerTheory.NegativeDefinite

end
