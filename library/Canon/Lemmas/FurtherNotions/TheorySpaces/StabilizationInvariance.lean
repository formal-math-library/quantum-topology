import Canon.Lemmas.FurtherNotions.Stabilization.Existence
import Canon.Lemmas.FurtherNotions.TheorySpaces.ComparisonRelation
import Canon.Lemmas.FurtherNotions.TheorySpaces.SpanClasses
import Canon.Lemmas.SymmetryType.StabilizationIsomorphism

/-!
# The spaces of theories do not depend on the stabilization

A symmetry type in dimension `n ≥ 3` has one stabilization up to isomorphism. So the spaces of
stable theories and of reflection positive theories of two stabilizations are isomorphic, by
isomorphisms that carry the map (8.18) of the one to that of the other.

## Main statements

* `FurtherNotions.TheorySpaces.postcomp_comparisonInto`: the map (8.18) is natural for isomorphisms of
  stabilizations.
* `FurtherNotions.TheorySpaces.exists_iso_comparison`: the spaces and the map (8.18) of any two
  stabilizations correspond.
-/

open CategoryTheory HigherCat CobordismProgram SymmetryType.Stabilization

noncomputable section

namespace Supplements.TheorySpaces

open FurtherNotions.TheorySpaces

/-- Isomorphic spans have isomorphic spaces of theories. -/
def positivityPullbackIso (A : SequentialSpectrum.{0})
    {D D' : PositivitySpan GSpectrum.signLoopFunctor} (i : D ≅ D') :
    positivityPullback (deltaSpan.obj D') A ≅ positivityPullback (deltaSpan.obj D) A where
  hom := positivityPullback.restrict (deltaSpan.map i.hom) A
  inv := positivityPullback.restrict (deltaSpan.map i.inv) A
  hom_inv_id := by
    rw [← positivityPullback.restrict_comp, ← deltaSpan.map_comp, i.inv_hom_id, deltaSpan.map_id,
      positivityPullback.restrict_id]
  inv_hom_id := by
    rw [← positivityPullback.restrict_comp, ← deltaSpan.map_comp, i.hom_inv_id, deltaSpan.map_id,
      positivityPullback.restrict_id]

end Supplements.TheorySpaces

namespace FurtherNotions.TheorySpaces

open Supplements.TheorySpaces (positivityPullbackIso postcomp_eq_precomp_of_comm
  precomp_comparisonInto)

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T T' : S.Stabilization} (e : T.Isomorphism T') (L : T.ReflectionLift) (L' : T'.ReflectionLift)
  (A J : SequentialSpectrum.{0})

/-- The equivalences `MTH → Ω (MTH[1])` correspond. -/
theorem toLoopShift_stableHom : e.stableHom ≫ toLoopShift T' =
    toLoopShift T ≫ SequentialSpectrum.loopMap (SequentialSpectrum.shiftOneMap e.stableHom) :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ SequentialSpectrum.loopMap _)
    (SequentialSpectrum.loopUnit_naturality e.stableHom))).trans
      (congrArg (fun f => T.madsenTillmann.loopUnit ≫ SequentialSpectrum.loopMap f)
        e.suspensionMap_stableHom_shift)

/-- The positive parts of theories on the stable spans correspond. -/
theorem stablePart_restriction : stablePart L' A ≫ restriction e.stableHom A =
    positivityPullback.restrict (deltaSpan.map (e.stableSpanHom L L')) A ≫ stablePart L A := by
  have h : restriction (toLoopShift T') A ≫ restriction e.stableHom A =
      restriction (SequentialSpectrum.loopMap (SequentialSpectrum.shiftOneMap e.stableHom)) A ≫
        restriction (toLoopShift T) A := by
    rw [← restriction_comp, toLoopShift_stableHom, restriction_comp]
  exact (Category.assoc _ _ _).trans ((congrArg (positivePart A _ ≫ ·) h).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ restriction (toLoopShift T) A)
      (restrict_positivePart A (deltaSpan.map (e.stableSpanHom L L'))).symm).trans
        (Category.assoc _ _ _))))

/-- Restriction from the stable spans to the spans of dimension `n` corresponds. -/
theorem restrict_stageToStableSpan :
    positivityPullback.restrict (deltaSpan.map L'.stageToStableSpan) A ≫
        positivityPullback.restrict (deltaSpan.map (e.spanHom L L' 0)) A =
      positivityPullback.restrict (deltaSpan.map (e.stableSpanHom L L')) A ≫
        positivityPullback.restrict (deltaSpan.map L.stageToStableSpan) A := by
  rw [← positivityPullback.restrict_comp, ← positivityPullback.restrict_comp,
    ← deltaSpan.map_comp, ← deltaSpan.map_comp, e.stageToStableSpan_stableSpanHom]

/-- **The map (8.18) is natural** for isomorphisms of stabilizations. -/
theorem postcomp_comparisonInto :
    HomotopyClass.postcomp _ (positivityPullback.restrict (deltaSpan.map (e.spanHom L L' 0))
        (theoryTarget m J)) (comparisonInto L' J) =
      HomotopyClass.precomp (restriction e.stableHom _) _ (comparisonInto L J) :=
  postcomp_eq_precomp_of_comm (isWeakEquivalence_stablePart L' (theoryTarget m J))
    (precomp_comparisonInto L J) (precomp_comparisonInto L' J) (stablePart_restriction e L L' _)
    (restrict_stageToStableSpan e L L' _)

/-- Two stabilizations of a symmetry type in dimension `n ≥ 3` are isomorphic. -/
theorem nonempty_isomorphism (hm : 2 ≤ m) (T T' : S.Stabilization) : Nonempty (T.Isomorphism T') :=
  have ⟨e, hρ, hi, _⟩ := exists_stabilization_isomorphism (Nat.succ_le_succ hm) T T'
  ⟨e, hρ, hi⟩

/-- **The spaces of theories do not depend on the stabilization**: those of two stabilizations of a
symmetry type in dimension `n ≥ 3` are isomorphic, compatibly with the map (8.18). -/
theorem exists_iso_comparison (hm : 2 ≤ m) (T T' : S.Stabilization) :
    ∃ (a : stableTheories T ≅ stableTheories T')
      (b : reflectionPositiveTheories T ≅ reflectionPositiveTheories T'),
      HomotopyClass.postcomp _ b.hom (comparison T) =
        HomotopyClass.precomp a.hom _ (comparison T') := by
  obtain ⟨e⟩ := nonempty_isomorphism hm T' T
  let A := theoryTarget m andersonDual
  let b : theoriesInto T.reflectionLift andersonDual ≅
      theoriesInto T'.reflectionLift andersonDual :=
    positivityPullbackIso A (e.spanIso T'.reflectionLift T.reflectionLift 0)
  exact ⟨⟨restriction e.stableIso.hom A, restriction e.stableIso.inv A,
      (restriction_comp _ _ A).symm.trans ((congrArg (restriction · A) e.stableIso.inv_hom_id).trans
        (restriction_id _ A)),
      (restriction_comp _ _ A).symm.trans ((congrArg (restriction · A) e.stableIso.hom_inv_id).trans
        (restriction_id _ A))⟩, b,
    postcomp_comparisonInto e T'.reflectionLift T.reflectionLift andersonDual⟩

end FurtherNotions.TheorySpaces
