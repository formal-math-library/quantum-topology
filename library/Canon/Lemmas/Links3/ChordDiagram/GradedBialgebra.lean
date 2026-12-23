import Canon.Lemmas.StrandChord.Comul
import Canon.Lemmas.StrandChord.FourTerm
import Canon.RingTheory.Bialgebra.FilteredGraded

/-!
# The grading of the bialgebra of chord diagrams

The bialgebra of chord diagrams on strands is graded by the number of chords.

## Main results

* `StrandChord.ChordAlgebra.nonempty_gradedBialgebra`: the parts of the algebra of chord diagrams by
  number of chords make it a graded bialgebra.
-/

namespace StrandChord.ChordAlgebra

open Diagram TensorProduct Coalgebra

variable (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι]

/-- The bialgebra of chord diagrams is graded by the number of chords. -/
theorem nonempty_gradedBialgebra : Nonempty (GradedBialgebra (degreePart R ι)) := by
  refine ⟨{ (isInternal_degreePart R ι).chooseDecomposition, degreePart.gradedMonoid R ι with
    comul_mem := fun n a ha => ?_
    counit_eq_zero := fun n hn a ha => ?_ }⟩
  · have h : degreePart R ι n ≤
        (Submodule.tensorAntidiagonal (degreePart R ι) n).comap (ChordAlgebra.comul R ι) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨D, rfl, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, comul_of]
      refine Submodule.sum_mem _ fun C hC => ?_
      have hC' := Finset.mem_powerset.1 hC
      refine Submodule.mem_iSup_of_mem ((ofRaw C).degree, (ofRaw (D.chords \ C)).degree)
        (Submodule.mem_iSup_of_mem ?_ (Submodule.apply_mem_map₂ _
          (Submodule.subset_span ⟨_, rfl, rfl⟩) (Submodule.subset_span ⟨_, rfl, rfl⟩)))
      rw [degree_ofRaw (D.isValid_chords.subset hC'),
        degree_ofRaw (D.isValid_chords.subset Finset.sdiff_subset), add_comm]
      exact Finset.card_sdiff_add_card_eq_card hC'
    exact h ha
  · have h : degreePart R ι n ≤ LinearMap.ker (ChordAlgebra.counit R ι).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, counit_of, if_neg]
      exact fun h => hn (hD.symm.trans h)
    exact h ha

end StrandChord.ChordAlgebra
