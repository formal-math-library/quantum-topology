/-
The completed skein as the completion of a topological group.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Completion
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.GroupCompletion

/-!
# The completed skein as a completion of topological groups

The subgroups of the elements of order at least `N` in `z` are the neighbourhoods of zero for a
group topology of the skein. Mathlib's completion of this topological group is the inverse limit of
the quotients.

## Main results

* `SkeinCount.exists_hasBasis_orderSubgroup`: the topology.
* `SkeinCount.exists_completion_equiv`: its completion is the completed skein.
-/

noncomputable section

namespace SkeinCount

open Filter Homfly Topology UniformSpace

/-- The elements of order at least `N` form a basis of the neighbourhoods of zero for a uniform
structure of the skein. -/
theorem exists_hasBasis_orderSubgroup (F : Set ℂ) :
    ∃ (_ : UniformSpace (CountSkein F)) (_ : IsUniformAddGroup (CountSkein F)),
      (𝓝 (0 : CountSkein F)).HasBasis (fun _ => True) fun N : ℤ =>
        (orderSubgroup F N : Set (CountSkein F)) := by
  let B : AddGroupFilterBasis (CountSkein F) := addGroupFilterBasisOfComm
    (Set.range fun N : ℤ => (orderSubgroup F N : Set (CountSkein F))) (Set.range_nonempty _)
    (by
      rintro _ _ ⟨M, rfl⟩ ⟨N, rfl⟩
      exact ⟨_, ⟨max M N, rfl⟩, Set.subset_inter (orderSubgroup_antitone F (le_max_left M N))
        (orderSubgroup_antitone F (le_max_right M N))⟩)
    (by rintro _ ⟨N, rfl⟩; exact zero_mem _)
    (by rintro _ ⟨N, rfl⟩; exact ⟨_, ⟨N, rfl⟩, Set.add_subset_iff.2 fun _ h _ h' => add_mem h h'⟩)
    (by rintro _ ⟨N, rfl⟩; exact ⟨_, ⟨N, rfl⟩, fun _ h => neg_mem h⟩)
  let := B.topology
  have := B.isTopologicalAddGroup
  let := IsTopologicalAddGroup.rightUniformSpace (CountSkein F)
  refine ⟨this, isUniformAddGroup_of_addCommGroup, ⟨fun s => ?_⟩⟩
  rw [B.nhds_zero_hasBasis.mem_iff]
  exact ⟨fun ⟨_, ⟨N, hN⟩, h⟩ => ⟨N, trivial, hN.trans_subset h⟩, fun ⟨N, _, h⟩ => ⟨_, ⟨N, rfl⟩, h⟩⟩

variable {F : Set ℂ}

/-- **The completed skein is the completion of the skein** as a topological group. -/
theorem exists_completion_equiv [UniformSpace (CountSkein F)] [IsUniformAddGroup (CountSkein F)]
    (h : (𝓝 (0 : CountSkein F)).HasBasis (fun _ => True) fun N : ℤ =>
      (orderSubgroup F N : Set (CountSkein F))) :
    ∃ e : Completion (CountSkein F) ≃ₜ+ CompletedSkein F,
      ∀ y : CountSkein F, e y = CompletedSkein.of y := by
  have : ∀ N, DiscreteTopology (CountSkein F ⧸ orderSubgroup F N) := fun N =>
    QuotientAddGroup.discreteTopology (AddSubgroup.isOpen_of_mem_nhds _ (h.mem_of_mem trivial))
  let : ∀ N, UniformSpace (CountSkein F ⧸ orderSubgroup F N) := fun N =>
    IsTopologicalAddGroup.rightUniformSpace _
  have : ∀ N, IsUniformAddGroup (CountSkein F ⧸ orderSubgroup F N) := fun N =>
    isUniformAddGroup_of_addCommGroup
  have : ∀ N, CompleteSpace (CountSkein F ⧸ orderSubgroup F N) := fun N =>
    IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
  have happly := continuous_apply (A := fun N => CountSkein F ⧸ orderSubgroup F N)
  have hc : IsClosed (orderLimit F : Set (∀ N, CountSkein F ⧸ orderSubgroup F N)) := by
    have h1 : (orderLimit F : Set (∀ N, CountSkein F ⧸ orderSubgroup F N)) =
        ⋂ (M : ℤ) (N : ℤ) (_ : M ≤ N) (y : CountSkein F),
          {x : ∀ N, CountSkein F ⧸ orderSubgroup F N | x N = y → x M = y} := by
      ext x
      simp only [Set.mem_iInter]
      rfl
    rw [h1]
    refine isClosed_iInter fun M => isClosed_iInter fun N => isClosed_iInter fun _ =>
      isClosed_iInter fun y => isClosed_imp ?_ ?_
    · exact (isOpen_discrete {(y : CountSkein F ⧸ orderSubgroup F N)}).preimage (happly N)
    · exact (isClosed_discrete {(y : CountSkein F ⧸ orderSubgroup F M)}).preimage (happly M)
  have hof : IsInducing (CompletedSkein.of (F := F)) := by
    refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 (le_antisymm ?_ ?_)
    · have hcont : Continuous (CompletedSkein.of (F := F)) :=
        continuous_induced_rng.2 (continuous_pi fun N => QuotientAddGroup.continuous_mk)
      exact (hcont.tendsto' 0 0 (map_zero _)).le_comap
    · exact h.ge_iff.2 fun N _ => ⟨{x | x.1 N = 0}, ((isOpen_discrete {0}).preimage
        ((happly N).comp continuous_subtype_val)).mem_nhds rfl, fun y hy =>
          (QuotientAddGroup.eq_zero_iff y).1 hy⟩
  let pkg : AbstractCompletion (CountSkein F) :=
    { space := CompletedSkein F
      coe := CompletedSkein.of
      uniformStruct := inferInstance
      complete := hc.completeSpace_coe
      separation := inferInstance
      isUniformInducing := AddMonoidHom.isUniformInducing_of_isInducing hof
      dense := fun x => by
        choose y hy using fun n : ℕ => QuotientAddGroup.mk_surjective (x.1 n)
        refine mem_closure_of_tendsto (f := fun n => CompletedSkein.of (y n)) (b := atTop)
          (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun M => tendsto_nhds_of_eventually_eq ?_))
          (.of_forall fun n => Set.mem_range_self _)
        filter_upwards [eventually_ge_atTop M.toNat] with n hn
        exact (x.2 M n (Int.toNat_le.1 hn) (y n) (hy n).symm).symm }
  let e : Completion (CountSkein F) ≃ᵤ CompletedSkein F := Completion.cPkg.compareEquiv pkg
  have he : ∀ y : CountSkein F, e y = CompletedSkein.of y := fun y =>
    AbstractCompletion.compare_coe _ pkg y
  refine ⟨{ e.toEquiv with
    map_add' := fun x x' => ?_
    continuous_toFun := e.continuous
    continuous_invFun := e.symm.continuous }, he⟩
  refine Completion.induction_on₂ x x' (isClosed_eq (e.continuous.comp continuous_add)
    ((e.continuous.comp continuous_fst).add (e.continuous.comp continuous_snd))) fun y y' => ?_
  exact (congrArg e (Completion.coe_add y y').symm).trans
    ((he _).trans (congrArg₂ (· + ·) (he y) (he y')).symm)

end SkeinCount
