/-
The cones of noncrossing partitions with one point more, by turning.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingMeets
import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingReduction
import Canon.Lemmas.Geometry.OrthoschemeCone.NoncrossingTurningLoops

/-!
# CAT(0) cones for one point more by turning

If the cones for `m` points are CAT(0) and, among partitions of `m + 1` points, every failing pair
shares with every chain a product set of two adjacent points, the cones for `m + 1` points are
CAT(0).

## Main results

* `NoncrossingPartition.hasGeodesics_and_isCATZeroSet_univ_of_turning`: the step on the points.
-/

open Set

namespace NoncrossingPartition

open Geometry Geometry.OrthoschemeCone

variable {m : ℕ} {K : Type*} [Field K]

/-- **One point more by turning.** A failing pair is one without intersection or sum among the
subspaces of partitions; the product set of adjacent `i`, `j` holds the partitions with `i` alone
or with `j`. -/
theorem hasGeodesics_and_isCATZeroSet_univ_of_turning [Finite K]
    [Fintype (NoncrossingPartition m)] [Fintype (NoncrossingPartition (m + 1))]
    (ih : ∀ a b : NoncrossingPartition m, a < b →
      Metric.HasGeodesics (OrthoschemeCone (m - 1) rank a b) ∧
        Metric.IsCATZeroSet (univ : Set (OrthoschemeCone (m - 1) rank a b)))
    (hcheck : ∀ (u u' : NoncrossingPartition (m + 1)) (D : Set (NoncrossingPartition (m + 1))),
      IsChain (· ≤ ·) D → (∀ z ∈ D, discrete (m + 1) < z) →
      (¬ ∃ z z', blockSubspace K z = blockSubspace K u ⊓ blockSubspace K u' ∧
        blockSubspace K z' = blockSubspace K u ⊔ blockSubspace K u') →
      ∃ i j, Adjacent i j ∧ D ⊆ aloneOrWith i j ∧
        {z | (u ≤ z ∨ z ≤ u) ∧ (u' ≤ z ∨ z ≤ u')} ⊆ aloneOrWith i j)
    {a b : NoncrossingPartition (m + 1)} (hab : a < b) :
    Metric.HasGeodesics (OrthoschemeCone m rank a b) ∧
      Metric.IsCATZeroSet (univ : Set (OrthoschemeCone m rank a b)) :=
  hasGeodesics_and_isCATZeroSet_univ_succ ih (fun hproper hG θ ζ =>
    not_isShortLoop_of_turning (ι := {e : Fin (m + 1) × Fin (m + 1) // Adjacent e.1 e.2})
      (fun k => isMeetProduct_adjacent k.2) (fun k => hasMeetApartments_singleBlock k.2)
      (fun k => hasMeetApartments_separate k.1.1)
      (fun u u' D hD hD' hfail => by
        obtain ⟨i, j, hij, h₁, h₂⟩ := hcheck u u' D hD hD' hfail
        exact ⟨⟨(i, j), hij⟩, h₁, h₂⟩)
      hG (fun k => OrthoschemeCone.hasGeodesics strictMono_rank rank_le_pred) (fun k => by
        have hne : separate k.1.1 ≠ indiscrete (m + 1) := fun e => k.2.1
          ((le_separate_iff.1 e.ge) k.1.2 trivial).symm
        rcases (discrete_le (separate k.1.1)).eq_or_lt with e | e
        · exact e ▸ isCATZeroSet_univ_self _
        · exact (hproper _ _ e (.inr hne)).2) θ ζ) hab

end NoncrossingPartition
