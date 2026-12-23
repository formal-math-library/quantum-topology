/-
Disjoint collars of disjoint compact subsets.
-/
import Canon.Lemmas.Links2.LocallyFlat.Bicollar

/-!
# Disjoint collars

* `Published2.SphereSystem.exists_disjoint_nhds`: finitely many disjoint compact subsets of a
  Hausdorff space have disjoint open neighbourhoods.
* `Published2.SphereSystem.exists_disjoint_collars`: the collars of finitely many disjoint compact
  subsets of a Hausdorff space can be made disjoint.
-/

open Set Topology Function

namespace Published2.SphereSystem

variable {ι M : Type*} [Finite ι] [TopologicalSpace M] [T2Space M]

/-- Finitely many disjoint compact subsets of a Hausdorff space have disjoint open
neighbourhoods. -/
theorem exists_disjoint_nhds {K : ι → Set M} (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise (Disjoint on K)) :
    ∃ W : ι → Set M, (∀ i, IsOpen (W i)) ∧ (∀ i, K i ⊆ W i) ∧ Pairwise (Disjoint on W) := by
  have h : ∀ i j, ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ K i ⊆ U ∧ (i ≠ j → K j ⊆ V) ∧
      (i ≠ j → Disjoint U V) := by
    intro i j
    by_cases hij : i = j
    · exact ⟨univ, ∅, isOpen_univ, isOpen_empty, subset_univ _, fun h => (h hij).elim,
        fun h => (h hij).elim⟩
    · obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)
      exact ⟨U, V, hU, hV, hiU, fun _ => hjV, fun _ => hUV⟩
  choose U V hU hV hUK hVK hUV using h
  refine ⟨fun i => (⋂ j, U i j) ∩ ⋂ j : {j // j ≠ i}, V j i, fun i =>
    (isOpen_iInter_of_finite (hU i)).inter (isOpen_iInter_of_finite fun j => hV j i), fun i =>
    subset_inter (subset_iInter (hUK i)) (subset_iInter fun j => hVK j i j.2), fun i j hij => ?_⟩
  exact (hUV i j hij).mono (inter_subset_left.trans (iInter_subset _ j))
    (inter_subset_right.trans (iInter_subset (fun k : {k // k ≠ j} => V k j) ⟨i, hij⟩))

/-- The collars of finitely many disjoint compact subsets of a Hausdorff space can be made disjoint
without changing the subsets. -/
theorem exists_disjoint_collars {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {c : ι → A × ℝ → M} (hc : ∀ i, IsOpenEmbedding (c i))
    (hd : Pairwise (Disjoint on fun i => range fun x => c i (x, 0))) :
    ∃ c' : ι → A × ℝ → M, (∀ i, IsOpenEmbedding (c' i)) ∧ (∀ i x, c' i (x, 0) = c i (x, 0)) ∧
      Pairwise (Disjoint on fun i => range (c' i)) := by
  obtain ⟨W, hW, hcW, hWd⟩ := exists_disjoint_nhds
    (fun i => isCompact_range ((hc i).continuous.comp (Continuous.prodMk_left (0 : ℝ)))) hd
  -- a short part of each collar lies in the neighbourhood of its middle level
  have h : ∀ i, ∃ ε > 0, ∀ x, ∀ t ∈ Metric.ball (0 : ℝ) ε, c i (x, t) ∈ W i := by
    intro i
    obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := A))
      (isCompact_singleton (x := (0 : ℝ))) ((hW i).preimage (hc i).continuous) (by
        rintro ⟨x, t⟩ ⟨-, rfl⟩
        exact hcW i ⟨x, rfl⟩)
    obtain ⟨ε, hε, hεv⟩ := Metric.mem_nhds_iff.1 (hv.mem_nhds (h0v rfl))
    exact ⟨ε, hε, fun x t ht => huv ⟨hu trivial, hεv ht⟩⟩
  choose ε hε hεW using h
  refine ⟨fun i p => c i (p.1, OpenPartialHomeomorph.univBall 0 (ε i) p.2), fun i => (hc i).comp
    (IsOpenEmbedding.id.prodMap (LocallyFlat.isOpenEmbedding_univBall (ε i))), fun i x =>
    congrArg (fun t => c i (x, t)) (OpenPartialHomeomorph.univBall_apply_zero 0 (ε i)),
    fun i j hij => (hWd hij).mono ?_ ?_⟩
  all_goals
    rintro _ ⟨⟨x, t⟩, rfl⟩
    refine hεW _ x _ ?_
    rw [← OpenPartialHomeomorph.univBall_target 0 (hε _)]
    exact (OpenPartialHomeomorph.univBall _ _).map_source (by simp)

end Published2.SphereSystem
