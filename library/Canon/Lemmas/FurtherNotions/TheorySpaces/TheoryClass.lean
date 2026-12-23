import Canon.AlgebraicTopology.StableHomotopy.DiscreteReflectionPositive
import Canon.Lemmas.HigherCat.HoPullbackComponents
import Canon.Lemmas.FurtherNotions.TheorySpaces.ComparisonRelation
import Canon.Lemmas.FurtherNotions.TheorySpaces.SpanClasses
import Canon.Lemmas.FurtherNotions.TheorySpaces.StableClass

/-!
# The components of the space of reflection positive theories

The components of the space of reflection positive theories are the classes of maps of spans from
the span of dimension `n` to that of the target.  The comparison with stable theories and the
deformation classes of discrete theories are those of the classes of maps of spans.

## Main results

* `FurtherNotions.TheorySpaces.theoryClass`: components are classes of maps of spans.
* `FurtherNotions.TheorySpaces.isImageUnder_comparisonInto_iff_comparisonMap_eq`: the comparison
  relation.
* `FurtherNotions.TheorySpaces.mem_liftableClasses_iff`: the theories that lift along a map of
  coefficients.
* `FurtherNotions.TheorySpaces.mem_liftableClasses_iff_mem_spanDeformationClasses`: the deformation
  classes.
-/

open CategoryTheory CartesianMonoidalCategory GSpectrum HigherCat CobordismProgram

noncomputable section

namespace FurtherNotions.TheorySpaces

open ReflectionComparison
open SequentialSpectrum (HomotopyClasses)

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

/-- The components of the theories on a span are the classes of maps of spans to the span of the
target. -/
def theoryClass (S : PositivitySpan signLoopFunctor) (A : SequentialSpectrum.{0}) :
    SSet.π₀ (positivityPullback (deltaSpan.obj S) A) ≃
      PositivitySpan.Classes (borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences S
        (SymmetryType.Stabilization.targetSpan A) :=
  ((deltaClassesEquiv S A).trans (spanClassesEquiv (deltaSpan.obj S) A)).symm

theorem spanClassesEquiv_theoryClass (S : PositivitySpan signLoopFunctor)
    (A : SequentialSpectrum.{0}) (c : SSet.π₀ (positivityPullback (deltaSpan.obj S) A)) :
    spanClassesEquiv _ A (deltaClassesEquiv S A (theoryClass S A c)) = c :=
  ((deltaClassesEquiv S A).trans (spanClassesEquiv (deltaSpan.obj S) A)).apply_symm_apply c

theorem theoryClass_restrict {S S' : PositivitySpan signLoopFunctor} (f : S ⟶ S')
    (A : SequentialSpectrum.{0}) (c : SSet.π₀ (positivityPullback (deltaSpan.obj S') A)) :
    theoryClass S A (SSet.mapπ₀ (positivityPullback.restrict (deltaSpan.map f) A) c) =
      PositivitySpan.restrict f (theoryClass S' A c) := by
  refine ((deltaClassesEquiv S A).trans (spanClassesEquiv (deltaSpan.obj S) A)).injective ?_
  refine (spanClassesEquiv_theoryClass S A _).trans ?_
  rw [Equiv.trans_apply, deltaClassesEquiv_restrict, spanClassesEquiv_restrict,
    spanClassesEquiv_theoryClass]

/-- The stable part of a theory on the stable span is its class. -/
theorem mapπ₀_stablePart (A : SequentialSpectrum.{0})
    (z : SSet.π₀ (positivityPullback (deltaSpan.obj L.stableSpan) A)) :
    SSet.mapπ₀ (stablePart L A) z =
      componentOfClass (L.stableClassesEquiv A (theoryClass _ A z)) := by
  have h := mapπ₀_snd_spanClassesEquiv A (deltaClassesEquiv _ A (theoryClass _ A z))
  rw [spanClassesEquiv_theoryClass] at h
  refine (SSet.mapπ₀_comp_apply _ _ z).trans ((congrArg (SSet.mapπ₀ _) h).trans ?_)
  exact (componentOfClass_map_comp (toLoopShift T) _).symm.trans
    (congrArg componentOfClass (comp_toPositive_deltaClassesEquiv L _))

variable (J : SequentialSpectrum.{0})

/-- **The comparison relation is that of the classes of maps of spans.** -/
theorem isImageUnder_comparisonInto_iff_comparisonMap_eq
    (u : HomotopyClasses T.madsenTillmann (theoryTarget m J)) (x : SSet.π₀ (theoriesInto L J)) :
    IsImageUnder (comparisonInto L J) u x ↔ L.comparisonMap u = theoryClass _ _ x := by
  rw [isImageUnder_comparisonInto_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain rfl := bijective_componentOfClass.1 ((mapπ₀_stablePart L _ z).symm.trans hz)
    rw [theoryClass_restrict, SymmetryType.Stabilization.ReflectionLift.comparisonMap,
      Equiv.symm_apply_apply]
  · intro h
    refine ⟨(theoryClass _ _).symm ((L.stableClassesEquiv _).symm u), ?_, ?_⟩
    · rw [mapπ₀_stablePart, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · refine (theoryClass (L.span 0) _).injective ?_
      rw [theoryClass_restrict, Equiv.apply_symm_apply]
      exact h

section Lifts

variable {A : SequentialSpectrum.{0}} {Z : GSpectrum.{0} ℤˣ}
  (δ : Z ⟶ ((GSpectrum.trivial ℤˣ).obj A).gammaTwist) (D : PositivitySpan signLoopFunctor)

/-- The effect of a change of coefficients on the classes of theories with reflection structure. -/
theorem mapπ₀_changeCoefficients (X : GSpectrum.{0} ℤˣ)
    (F : BorelHomotopyClasses (deltaTwistFunctor.obj X) (deltaTwistFunctor.obj Z)) :
    SSet.mapπ₀ (changeCoefficients δ X) (equivariantClassesEquiv _ _ F) =
      equivariantClassesEquiv _ _ (F ≫ hoDelta.map ((toBorelHomotopyCategory ℤˣ).map δ)) :=
  mapπ₀_equivariantMaps_target _ F

/-- The class of the theory with reflection structure of a theory. -/
theorem mapπ₀_bulkPart (t : SSet.π₀ (positivityPullback (deltaSpan.obj D) A)) :
    SSet.mapπ₀ (bulkPart A D) t = equivariantClassesEquiv _ _
      (hoDelta.map (PositivitySpan.toBulk (theoryClass D A t))) := by
  have h := mapπ₀_fst_spanClassesEquiv A (deltaClassesEquiv D A (theoryClass D A t))
  rw [spanClassesEquiv_theoryClass] at h
  exact (congrArg (fun k => SSet.mapπ₀ k t) (lift_fst (hoPullback.fst _ _)
    (hoPullback.snd _ _))).trans (h.trans (congrArg (equivariantClassesEquiv _ _)
      (toBulk_deltaClassesEquiv _)))

/-- **A theory lifts along `δ` if its bulk component factors through `δ`.** -/
theorem mem_liftableClasses_iff (x : SSet.π₀ (positivityPullback (deltaSpan.obj D) A)) :
    x ∈ liftableClasses δ D ↔
      theoryClass D A x ∈ PositivitySpan.bulkImage ((toBorelHomotopyCategory ℤˣ).map δ) := by
  refine (Set.ext_iff.1 (range_mapπ₀_hoPullback_snd _ _) x).trans ⟨?_, ?_⟩
  · rintro ⟨s, hs⟩
    obtain ⟨F, rfl⟩ := (equivariantClassesEquiv _ _).surjective s
    obtain ⟨F, rfl⟩ := hoDelta.map_surjective (X := (toBorelHomotopyCategory ℤˣ).obj D.bulk)
      (Y := (toBorelHomotopyCategory ℤˣ).obj Z) F
    exact ⟨F, hoDelta.map_injective ((hoDelta.map_comp _ _).trans
      ((equivariantClassesEquiv _ _).injective ((mapπ₀_changeCoefficients δ _ _).symm.trans
        (hs.trans (mapπ₀_bulkPart D x)))))⟩
  · rintro ⟨F, hF⟩
    refine ⟨equivariantClassesEquiv _ _ (hoDelta.map F), (mapπ₀_changeCoefficients δ _ _).trans
      ((congrArg (equivariantClassesEquiv _ _) ?_).trans (mapπ₀_bulkPart D x).symm)⟩
    exact (hoDelta.map_comp _ _).symm.trans (congrArg hoDelta.map hF)

end Lifts

/-- **The deformation classes are those of the classes of maps of spans.** -/
theorem mem_liftableClasses_iff_mem_spanDeformationClasses {J : SequentialSpectrum.{0}}
    (E : RealExponentialSequence J (m + 1 + 1)) (x : SSet.π₀ (theoriesInto L J)) :
    x ∈ liftableClasses (fiberProjection E.inclusion) (L.span 0) ↔
      theoryClass (L.span 0) (theoryTarget m J) x ∈ L.SpanDeformationClasses E := by
  obtain ⟨e, he⟩ := E.exists_iso_fiber
  refine (mem_liftableClasses_iff _ _ x).trans ⟨?_, ?_⟩
  · rintro ⟨F, hF⟩
    refine ⟨F ≫ e.inv, (congrArg ((F ≫ e.inv) ≫ ·) he).trans ?_⟩
    exact ((Category.assoc _ _ _).trans (congrArg (F ≫ ·) (Iso.inv_hom_id_assoc _ _))).trans hF
  · rintro ⟨F, hF⟩
    exact ⟨F ≫ e.hom, (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) he.symm).trans hF)⟩

/-- A map to the classes of maps of spans whose graph is the comparison relation there, read on the
components of the space of theories. -/
theorem isComparisonClass_iff_of
    {c : HomotopyClasses T.madsenTillmann (theoryTarget m andersonDual) →
      T.reflectionLift.SpanTheoryClasses andersonDual}
    (hc : ∀ u x, T.reflectionLift.IsSpanComparisonClass u x ↔ c u = x)
    (u : HomotopyClasses T.madsenTillmann (theoryTarget m andersonDual))
    (x : SSet.π₀ (reflectionPositiveTheories T)) :
    SymmetryType.Stabilization.ReflectionLift.IsComparisonClass u x ↔
      (theoryClass (T.reflectionLift.span 0) (theoryTarget m andersonDual)).symm (c u) = x :=
  (isImageUnder_comparisonInto_iff_comparisonMap_eq T.reflectionLift andersonDual u x).trans
    ((hc u _).trans (Equiv.symm_apply_eq _).symm)

end FurtherNotions.TheorySpaces
