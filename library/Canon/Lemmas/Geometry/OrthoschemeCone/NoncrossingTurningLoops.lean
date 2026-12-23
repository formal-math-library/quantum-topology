/-
Short loops of noncrossing partitions by turning.
-/
import Canon.Lemmas.Combinatorics.NoncrossingSubspace
import Canon.Lemmas.Geometry.OrthoschemeCone.DoubledMeets
import Canon.Lemmas.Geometry.OrthoschemeCone.LinearTurning

/-!
# No short loops of noncrossing partitions by turning

A short loop turns: at some time two elements comparable to all of weight have no intersection or
sum among the subspaces of partitions. When every such pair and every chain share a product set
of two meets, the loop would have two points half a period apart in one such set, so there is
none.

## Main results

* `NoncrossingPartition.not_isShortLoop_of_turning`: the criterion.
-/

open Set Function

namespace NoncrossingPartition

open Geometry Geometry.OrthoschemeCone

variable {m : ℕ} {K : Type*} [Field K]

/-- The embedding into the subspaces over a field is a linear grading. -/
theorem isLinearGrading_blockSubspace :
    IsLinearGrading rank (discrete (m + 1)) (indiscrete (m + 1))
      (blockSubspace (m := m) K) where
  le_iff _ _ := blockSubspace_le_iff _
  rank := finrank_blockSubspace _
  map_bot := Submodule.finrank_eq_zero.1 (by rw [finrank_blockSubspace, rank_discrete])
  map_top := blockSubspace_indiscrete _

/-- **No short loop by turning.** -/
theorem not_isShortLoop_of_turning [Finite K] [Fintype (NoncrossingPartition (m + 1))] {ι : Type*}
    {v w : ι → NoncrossingPartition (m + 1)} {S : ι → Set (NoncrossingPartition (m + 1))}
    (h : ∀ k, IsMeetProduct rank (discrete (m + 1)) (indiscrete (m + 1)) meet (v k) (w k) (S k))
    (hv : ∀ k, HasMeetApartments m rank (discrete (m + 1)) (indiscrete (m + 1)) meet (v k))
    (hw : ∀ k, HasMeetApartments m rank (discrete (m + 1)) (indiscrete (m + 1)) meet (w k))
    (hcheck : ∀ (u u' : NoncrossingPartition (m + 1)) (D : Set (NoncrossingPartition (m + 1))),
      IsChain (· ≤ ·) D → (∀ z ∈ D, discrete (m + 1) < z) →
      (¬ ∃ z z', blockSubspace K z = blockSubspace K u ⊓ blockSubspace K u' ∧
        blockSubspace K z' = blockSubspace K u ⊔ blockSubspace K u') →
      ∃ k, D ⊆ S k ∧ {z | (u ≤ z ∨ z ≤ u) ∧ (u' ≤ z ∨ z ≤ u')} ⊆ S k)
    {hN : ∀ z : NoncrossingPartition (m + 1), rank z ≤ m}
    (hG : Metric.HasGeodesics (Slice m rank (discrete (m + 1)) (indiscrete (m + 1))))
    (hQ : ∀ k, Metric.HasGeodesics (OrthoschemeCone m rank (discrete (m + 1)) (w k)))
    (hQ' : ∀ k, Metric.IsCATZeroSet
      (univ : Set (OrthoschemeCone m rank (discrete (m + 1)) (w k))))
    (θ : ℝ) (ζ : ℝ → Slice m rank (discrete (m + 1)) (indiscrete (m + 1))) :
    ¬ (sliceRadial strictMono_rank hN).IsShortLoop θ ζ := fun hζ => by
  obtain ⟨t, u, u', hadj, hfail⟩ := exists_not_closed_of_isShortLoop (V := Fin m → K)
    (Module.finrank_fin_fun (R := K))
    isLinearGrading_blockSubspace hζ hG
  obtain ⟨k, hD, hF⟩ := hcheck u u' (support (ζ (t + θ)).1.weight) (ζ (t + θ)).1.chain
    (fun z hz => ((ζ (t + θ)).1.mem z hz).1) hfail
  exact not_forall_mem_and_add_of_meets (rank_discrete _) discrete_le le_indiscrete le_meet_iff
    (h k) (hv k) (hw k) hζ hG (hQ k) (hQ' k) t
    ⟨fun z hz => hF (hadj z hz), hD⟩

end NoncrossingPartition
