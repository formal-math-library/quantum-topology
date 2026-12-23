import Canon.Lemmas.DerivedGeometry.CanonicalSheaf.LocusCharts
import Canon.Lemmas.FurtherNotions.DerivedSchemes.OpenSubscheme

/-!
# Increasing unions of open subschemes

The affine opens of the union of an increasing sequence of open subschemes of an affine scheme are
those of the members, as they are quasi-compact.

## Main definitions and results

* `FurtherNotions.openInclusion`: the inclusion of a smaller open subscheme.
* `FurtherNotions.exists_affineOpenPoint_openInclusion`: the affine opens of an increasing union.
-/

universe u

open CategoryTheory Simplicial SSet Opposite DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k]

/-- The inclusion of a smaller open subscheme. -/
abbrev openInclusion {V U : TopologicalSpace.Opens (PrimeSpectrum k)} (h : V ≤ U) :
    openLocus V ⟶ openLocus U :=
  algebraLocusMap _ _ fun _ hR => hR.trans h

variable {U : ℕ → TopologicalSpace.Opens (PrimeSpectrum k)} (hU : Monotone U)

include hU

/-- The spectrum of an algebra lies over an increasing union of opens when it lies over one of
them. -/
theorem range_comap_algebraMap_subset_iSup_iff {R : CommAlgCat.{u} k} :
    Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆
        (⨆ n, U n : TopologicalSpace.Opens (PrimeSpectrum k)) ↔
      ∃ n, Set.range (PrimeSpectrum.comap (algebraMap k R)) ⊆ U n := by
  refine ⟨fun h => ?_, fun ⟨n, hn⟩ => hn.trans (le_iSup U n)⟩
  rw [TopologicalSpace.Opens.coe_iSup] at h
  exact (isCompact_range (PrimeSpectrum.continuous_comap _)).elim_directed_cover _
    (fun n => (U n).isOpen) h (Monotone.directed_le fun _ _ hmn => hU hmn)

/-- **Affine opens of an increasing union** of open subschemes are those of the members. -/
theorem exists_affineOpenPoint_openInclusion
    (y : (dgPoints (openLocus (⨆ n, U n)) : SSet.{u + 1}) _⦋0⦌)
    (hy : IsAffineOpenPoint (openLocus (⨆ n, U n)) y.1.1) :
    ∃ (n : ℕ) (z : (dgPoints (openLocus (U n)) : SSet.{u + 1}) _⦋0⦌),
      IsAffineOpenPoint (openLocus (U n)) z.1.1 ∧
        (dgPointsMap (openInclusion (le_iSup U n))).app _ z = y := by
  obtain ⟨n, hn⟩ := (range_comap_algebraMap_subset_iSup_iff hU).1
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.1.1.2)
  exact ⟨n, ⟨(⟨y.1.1.1, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hn⟩, y.1.2), y.2⟩,
    isAffineOpenPoint_of_algebraLocusMap (fun _ hR => hR.trans (le_iSup U n)) hy, rfl⟩

end FurtherNotions

end
