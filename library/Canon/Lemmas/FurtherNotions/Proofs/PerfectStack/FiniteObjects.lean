import Canon.Models.FurtherNotions.PerfectStack

/-!
# The three notions of a finite sheaf

Perfect complexes are defined by the geometry of a stack, dualisable sheaves by the tensor product
and compact ones by the colimits of sheaves.  The first two agree on every prestack, and all three
on a perfect stack.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 3.1.

## Main results

* `FurtherNotions.mem_perfectComplexes_iff_isDualisable`: on every prestack.
* `DerivedGeometry.Prestack.IsPerfectQC.tfae_mem_perfectComplexes`: on a perfect stack.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open scoped Cardinal

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **The perfect complexes are the dualisable sheaves**, on every prestack. -/
theorem FurtherNotions.mem_perfectComplexes_iff_isDualisable (x : (QC Y : SSet.{u + 1}) _⦋0⦌) :
    x ∈ (FurtherNotions.perfectComplexes Y).obj _ ↔ IsDualisable (qcProj Y) x :=
  (FurtherNotions.isDualisable_iff_mem_perfectComplexes x).symm

/-- **On a perfect stack the three notions of a finite sheaf agree**: perfect complexes, dualisable
sheaves and compact ones. -/
theorem DerivedGeometry.Prestack.IsPerfectQC.tfae_mem_perfectComplexes (hY : IsPerfectQC Y)
    (x : (QC Y : SSet.{u + 1}) _⦋0⦌) :
    List.TFAE [x ∈ (FurtherNotions.perfectComplexes Y).obj _, IsDualisable (qcProj Y) x,
      SSet.IsCardinalCompact.{u} ℵ₀ x] := by
  tfae_have 1 ↔ 2 := FurtherNotions.mem_perfectComplexes_iff_isDualisable x
  tfae_have 3 ↔ 2 := FurtherNotions.isCardinalCompact_iff_isDualisable hY x
  tfae_finish
