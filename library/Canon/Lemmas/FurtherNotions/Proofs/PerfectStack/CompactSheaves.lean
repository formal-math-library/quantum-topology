import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.IndCriterion
import Canon.Models.FurtherNotions.PerfectStack

/-!
# Perfect stacks have compactly generated sheaves

Over every commutative ring a prestack with affine diagonal is a perfect stack exactly when its
sheaves are compactly generated and the compact ones are the dualisable ones.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Proposition 3.9.

## Main results

* `DerivedGeometry.Prestack.isPerfectQC_iff`: the criterion.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat
open scoped Cardinal

namespace DerivedGeometry.Prestack

open FurtherNotions FurtherTheory.SimplicialModules

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- **A prestack is a perfect stack** exactly when its diagonal is affine and its sheaves are
compactly generated, with the dualisable ones as the compact objects. -/
theorem isPerfectQC_iff : IsPerfectQC Y ↔ HasAffineDiagonal Y.proj ∧
    InfinityCat.IsCompactlyGenerated.{u} (QC Y : SSet.{u + 1}) ∧
      ∀ x : (QC Y : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (qcProj Y) x := by
  have : Quasicategory (QC Y : SSet.{u + 1}) := (isStableCategory_qc Y).quasicategory
  have hP x := (isDualisable_iff_mem_perfectComplexes (Y := Y) x).trans
    (vertex_mem_fullSubcomplex_iff _)
  refine and_congr_right fun _ => (PerfectStack.isCompactlyGenerated_and_forall_iff
    (hasSmallColimits_qc Y) fun x y hy ⟨r⟩ => (vertex_mem_fullSubcomplex_iff _).1
      (mem_perfectComplexes_of_retract r ((vertex_mem_fullSubcomplex_iff _).2 hy))).symm.trans ?_
  exact and_congr_right fun _ => forall_congr' fun x => iff_congr Iff.rfl (hP x).symm

/-- The sheaves on a perfect stack are compactly generated, and the compact ones are the dualisable
ones. -/
theorem IsPerfectQC.compact (h : IsPerfectQC Y) :
    InfinityCat.IsCompactlyGenerated.{u} (QC Y : SSet.{u + 1}) ∧
      ∀ x : (QC Y : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact.{u} ℵ₀ x ↔ IsDualisable (qcProj Y) x :=
  (isPerfectQC_iff.1 h).2

end DerivedGeometry.Prestack
