/-
Existence and rank of the hat Floer homology of a closed oriented three-manifold.
-/
import Canon.Lemmas.FloerAnalysis.LSP.NiceCode
import Canon.Lemmas.FloerAnalysis.MOV.DiagramsJoined
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.HeegaardFloer.CellCodeTransport
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.INV.Proofs.NiceReference

/-!
# Hat Floer homology of closed oriented three-manifolds

Every closed connected oriented smooth three-manifold has a nice admissible diagram, hence a
hat Floer homology in the combinatorial sense.  Its dimension is at least the order of the first
homology, since the generators, counted with signs, add up to the determinant of the intersection
matrix of the two families of circles.

## Main results

* `HeegaardFloer.exists_isHatHomology_of_smooth`: existence.
-/

noncomputable section

open Set FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.HeegaardFloer

/-- The circles of a pointed diagram with one basepoint form a Heegaard diagram, whatever they
are numbered by. -/
theorem isHeegaardDiagram_of_isPointed {M : Type*} [TopologicalSpace M] [T2Space M] {g k d : ℕ}
    (hk : k = 1) (hd : g + k - 1 = d) {H₁ H₂ : Set M} {α β : Fin d → Circle → M}
    {w : Fin k → M}
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ (fun i => α (Fin.cast hd i))
      (fun i => β (Fin.cast hd i)) w) :
    Manifold3.IsHeegaardDiagram d H₁ H₂ α β := by
  subst hk hd
  exact h.isHeegaardDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Hat Floer homology exists**: a closed connected oriented smooth three-manifold has a nice
admissible Heegaard diagram, and with it a hat Floer homology. -/
theorem exists_isHatHomology_of_smooth (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V), IsHatHomology M V := by
  obtain ⟨D, hk, -, hA, ⟨H₁, H₂, ι, hD⟩, hn⟩ := INV.exists_isNiceDiagram o
  have hrange : range D.w = {D.w ⟨0, by omega⟩} := by
    ext y
    refine ⟨?_, fun h => h ▸ mem_range_self _⟩
    rintro ⟨i, rfl⟩
    exact congrArg D.w (Fin.ext (by have := i.isLt; omega))
  have hoff : D.w ⟨0, by omega⟩ ∈ (Cells.cellPair D).off :=
    Cells.range_w_subset_off D (mem_range_self _)
  have hnice := Cells.isNice_cellPair hn
  rw [hrange] at hnice
  have hadm := hA
  rw [PointedDiagram.IsAdmissible, hrange] at hadm
  obtain ⟨m, edge, circ, B, hcode, hbs, hadm'⟩ :=
    CodeCells.exists_isCellCode (Cells.cellPair D) hoff hnice hadm
  refine ⟨hatHomology edge circ B, inferInstance, inferInstance, D.d, H₁, H₂,
    fun i => ι ∘ D.lower i, fun i => ι ∘ D.upper i, ι (D.w ⟨0, by omega⟩), m, edge, circ, B,
    isHeegaardDiagram_of_isPointed hk D.genus_add_k_sub_one hD.isPointed, ?_, hbs, hadm',
    ⟨LinearEquiv.refl _ _⟩⟩
  have h := hcode.image hD.complexStructure.isEmbedding
  rw [image_univ, hD.complexStructure.range_eq] at h
  exact h

end FurtherProofs.RationalSurgery.HeegaardFloer

end
