import Canon.Lemmas.FurtherNotions.TheorySpaces.DeltaSpan

/-!
# The stable class of a class of maps of spans

A class of maps from the stable span to the span of a target is a stable class; smashed with
`S^{σ-1}` it has the stable class as its positive part.

## Main results

* `FurtherNotions.TheorySpaces.comp_toPositive_deltaClassesEquiv`
-/

open CategoryTheory GSpectrum HigherCat CobordismProgram

noncomputable section

namespace FurtherNotions.TheorySpaces

open SequentialSpectrum (toHomotopyCategory HomotopyClasses hoSuspension hoLoop
  hoSuspensionLoopAdjunction hoSuspensionLoopAdjunction_unit_app)

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

/-- The suspension of the stable class of a class on the stable span. -/
theorem hoSuspension_map_stableClassesEquiv {J : SequentialSpectrum.{0}}
    (x : PositivitySpan.Classes (borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences
      L.stableSpan (SymmetryType.Stabilization.targetSpan J)) :
    hoSuspension.map (L.stableClassesEquiv J x) =
      toHomotopyCategory.map T.madsenTillmannShift ≫ PositivitySpan.toPositive x :=
  ((Functor.FullyFaithful.ofFullyFaithful hoSuspension.{0}).homEquiv
      (X := toHomotopyCategory.obj T.madsenTillmann)
      (Y := toHomotopyCategory.obj J)).apply_symm_apply _ |>.trans
    (congrArg (toHomotopyCategory.map T.madsenTillmannShift ≫ ·)
      (Category.comp_id (PositivitySpan.toPositive x)))

/-- **The stable class of a class on the stable span is its positive part**, after smashing with
`S^{σ-1}`. -/
theorem comp_toPositive_deltaClassesEquiv {J : SequentialSpectrum.{0}}
    (x : PositivitySpan.Classes (borelWeakEquivalences ℤˣ) SequentialSpectrum.weakEquivalences
      L.stableSpan (SymmetryType.Stabilization.targetSpan J)) :
    toHomotopyCategory.map (toLoopShift T) ≫
        PositivitySpan.toPositive (deltaClassesEquiv L.stableSpan J x) =
      L.stableClassesEquiv J x := by
  have hJ : IsIso (toHomotopyCategory.map J.loopUnit) :=
    SequentialSpectrum.weakEquivalences.Q_inverts _ J.weakEquivalences_loopUnit
  refine (cancel_mono (toHomotopyCategory.map J.loopUnit)).1 ?_
  have h : L.stableClassesEquiv J x ≫ toHomotopyCategory.map J.loopUnit =
      toHomotopyCategory.map T.madsenTillmann.loopUnit ≫
        hoLoop.map (hoSuspension.map (L.stableClassesEquiv J x)) := by
    rw [← hoSuspensionLoopAdjunction_unit_app, ← hoSuspensionLoopAdjunction_unit_app]
    exact hoSuspensionLoopAdjunction.unit.naturality (L.stableClassesEquiv J x)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toPositive_deltaClassesEquiv x)).trans
    (Eq.trans ?_ h.symm))
  refine (congrArg (· ≫ hoLoop.map (PositivitySpan.toPositive x))
    (toHomotopyCategory.map_comp _ _)).trans ((Category.assoc _ _ _).trans
      (congrArg (toHomotopyCategory.map T.madsenTillmann.loopUnit ≫ ·) ?_))
  exact (hoLoop.map_comp _ _).symm.trans
    (congrArg hoLoop.map (hoSuspension_map_stableClassesEquiv L x).symm)

end FurtherNotions.TheorySpaces
