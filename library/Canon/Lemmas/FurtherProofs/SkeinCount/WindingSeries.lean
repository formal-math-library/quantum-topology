/-
The parts of the completed skein of one winding number as series of links.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.CompletedGrading
import Canon.Lemmas.FurtherProofs.SkeinCount.CompletedSeries

/-!
# Series of links with one winding number

## Main result

* `SkeinCount.mem_windingPart_iff`: the part of winding number `k` consists of the series of links
  that wind `k` times around the axis.
-/

noncomputable section

namespace SkeinCount

open Homfly

variable {k : ℤ}

open scoped Classical in
/-- The projection of a term of a series keeps the links that wind `k` times. -/
theorem countProj_seriesTerm (n : ℤ) (c : ClosedLink Annulus.region →₀ LaurentPolynomial ℚ) :
    countProj k (seriesTerm n c) = seriesTerm n (c.filter (HasWinding · k)) := by
  rw [seriesTerm, seriesTerm, Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter,
    Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [map_smul]
  split_ifs with h
  · rw [windingProj_mk _ _ _ h]
  · obtain ⟨l, hl⟩ := exists_hasWinding D
    rw [windingProj_mk_of_ne _ _ _ hl fun e : l = k => h (e ▸ hl), smul_zero]

/-- **The part of winding number `k`** consists of the series of links that wind `k` times around
the axis. -/
theorem mem_windingPart_iff {x : CompletedSkein Annulus.region} : x ∈ windingPart k ↔
    ∃ (M : ℤ) (c : ℕ → ClosedLink Annulus.region →₀ LaurentPolynomial ℚ),
      (∀ n, ∀ D ∈ (c n).support, HasWinding D k) ∧ ∀ N : ℕ, x.1 (M + N) =
        (∑ n ∈ Finset.range N, seriesTerm (M + n) (c n) : CountSkein Annulus.region) := by
  classical
  constructor
  · intro hx
    obtain ⟨M, c, hc⟩ := exists_eq_series x
    refine ⟨M, fun n => (c n).filter (HasWinding · k), fun n D hD => ?_, fun N => ?_⟩
    · rw [Finsupp.support_filter] at hD
      exact (Finset.mem_filter.1 hD).2
    have h1 := completedProj_apply (k := k) (x := x) (hc N)
    rw [completedProj_of_mem hx, if_pos rfl, map_sum] at h1
    simp only [countProj_seriesTerm] at h1
    exact h1
  · rintro ⟨M, c, hc, hx⟩ N
    refine ⟨_, ?_, x.2 N (M + (N - M).toNat) (by omega) _ (hx _)⟩
    exact Submodule.sum_mem _ fun n _ => Submodule.sum_mem _ fun D hD =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hc n D hD, rfl⟩)

end SkeinCount
