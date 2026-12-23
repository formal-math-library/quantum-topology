/-
The stated skein algebra is graded by the sums of the states over a union of boundary edges.
-/
import Canon.Lemmas.Skein.EdgeStateSum
import Canon.Published2.StatedSkein.Grading
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# The stated skein algebra as a graded algebra

Let `C` be a union of boundary edges of the surface `S`.  An isotopy of stated tangles keeps the sum
of the states over `C`, and the defining relations of the stated skein algebra are homogeneous, so
the submodules of given state sum are the parts of a grading.

## Main definitions

* `Published2.StatedSkein.gradedAlgebra hC`: the grading.  Its projections are those of Mathlib,
  `GradedAlgebra.proj`.
-/

open scoped Manifold ContDiff

namespace Published2.StatedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (r : Rˣ)

/-- The class of a stated tangle lies in the part of its state sum. -/
theorem mk_mem_stateSumSubmodule (C : Set S) (T : Skein.StatedSurfaceTangle I S) :
    Skein.StatedSkein.mk o R r T ∈ stateSumSubmodule o R r C (Export.endStateSum T C) :=
  Submodule.subset_span ⟨T, rfl, rfl⟩

/-- The stated tangles of all state sums span the stated skein algebra. -/
theorem iSup_stateSumSubmodule (C : Set S) : ⨆ m, stateSumSubmodule o R r C m = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  refine Skein.StatedSkein.induction_on o R r x (fun T => ?_) (zero_mem _)
    (fun _ _ hx hy => add_mem hx hy) fun c _ hx => Submodule.smul_mem _ c hx
  exact Submodule.mem_iSup_of_mem _ (mk_mem_stateSumSubmodule o R r C T)

variable [T2Space S] {C : Set S}

omit [FiniteDimensional ℝ E] in
/-- In a parametrisation the state sum over `C` is the sum of the labels of the ends over `C`. -/
private theorem endStateSum_eq (T : Skein.StatedSurfaceTangle I S) (C : Set S) :
    Export.endStateSum T C = T.stateSum C :=
  T.card_sub_card_eq_stateSum C

/-- The parts of different state sums over a union `C` of boundary edges are independent. -/
theorem iSupIndep_stateSumSubmodule
    (hC : ∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C) :
    iSupIndep (stateSumSubmodule o R r C) := by
  classical
  intro k
  have hk : stateSumSubmodule o R r C k ≤ LinearMap.eqLocus
      (Skein.StatedSkein.stateSumProj o R r C hC k) LinearMap.id := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T, hT, rfl⟩
    exact (Skein.StatedSkein.stateSumProj_mk o R r C hC k T).trans
      (if_pos ((endStateSum_eq T C).symm.trans hT))
  have hm : ∀ m ≠ k, stateSumSubmodule o R r C m ≤
      LinearMap.ker (Skein.StatedSkein.stateSumProj o R r C hC k) := by
    refine fun m hm => Submodule.span_le.2 ?_
    rintro _ ⟨T, hT, rfl⟩
    exact (Skein.StatedSkein.stateSumProj_mk o R r C hC k T).trans
      (if_neg fun h => hm (hT.symm.trans ((endStateSum_eq T C).trans h)))
  exact Submodule.disjoint_def.2 fun x hx hx' => (hk hx).symm.trans (iSup₂_le hm hx')

/-- The grading of the stated skein algebra by the sums of the states over a union `C` of boundary
edges. -/
@[reducible]
noncomputable def gradedAlgebra
    (hC : ∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C) :
    GradedAlgebra (stateSumSubmodule o R r C) :=
  { ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨iSupIndep_stateSumSubmodule o R r hC, iSup_stateSumSubmodule o R r C⟩).chooseDecomposition with
    one_mem := Submodule.subset_span ⟨_, (endStateSum_eq _ C).trans
      (Skein.StatedTangle.stateSum_empty C), rfl⟩
    mul_mem := fun k k' u v hu hv => by
      induction hu, hv using Submodule.span_induction₂ with
      | mem_mem x y hx hy =>
        obtain ⟨T, hT, rfl⟩ := hx
        obtain ⟨T', hT', rfl⟩ := hy
        rw [Skein.StatedSkein.mk_mul_mk]
        refine Submodule.subset_span ⟨T.stack T', ?_, rfl⟩
        rw [Set.mem_ofPred_eq, endStateSum_eq, Skein.StatedTangle.stateSum_stack, ← endStateSum_eq,
          ← endStateSum_eq, hT, hT']
      | zero_left => rw [zero_mul]; exact zero_mem _
      | zero_right => rw [mul_zero]; exact zero_mem _
      | add_left x y z _ _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | add_right x y z _ _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul_left c x y _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
      | smul_right c x y _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h }

end Published2.StatedSkein
