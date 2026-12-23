/-
The theories that lift do not depend on the exponential sequence.
-/
import Canon.Lemmas.FurtherNotions.TheorySpaces.TheoryClass
import Canon.Lemmas.StableHomotopy.RealSequenceUnique

/-!
# Any exponential sequence serves

The discrete reflection positive theories are defined with one exponential sequence
`Σᵈ⁻¹ I_{ℂˣ} → Σᵈ Iℤ(1)^γ → Σᵈ Hℂ` of spectra with real structures, which is taken by choice.
Every other one is isomorphic to it over `Σᵈ Iℤ(1)^γ`, so it has the same lifts.

## Main results

* `FurtherNotions.TheorySpaces.liftableClasses_exponentialSequence`: the theories with a lift are the
  same for every exponential sequence.
-/

open CategoryTheory GSpectrum

namespace FurtherNotions.TheorySpaces

/-- The theories with a lift along the first map of the chosen exponential sequence are those with
a lift along the first map of any other one. -/
theorem liftableClasses_exponentialSequence {d : ℕ} (E : RealExponentialSequence andersonDual d)
    (D : PositivitySpan signLoopFunctor) :
    liftableClasses (fiberProjection (exponentialSequence d).inclusion) D =
      liftableClasses (fiberProjection E.inclusion) D := by
  obtain ⟨-, b, -, hb⟩ := (exponentialSequence d).exists_iso E
  obtain ⟨e, he⟩ := exists_iso_fiber_comp (exponentialSequence d).inclusion E.inclusion
    (Iso.refl _) b (hb.trans (Category.id_comp _).symm)
  replace he := he.trans (Category.comp_id _)
  refine Set.ext fun x => (mem_liftableClasses_iff _ D x).trans (Iff.trans ⟨?_, ?_⟩
    (mem_liftableClasses_iff _ D x).symm)
  · rintro ⟨F, hF⟩
    exact ⟨F ≫ e.hom, (Category.assoc _ _ _).trans ((congrArg (F ≫ ·) he).trans hF)⟩
  · rintro ⟨F, hF⟩
    exact ⟨F ≫ e.inv, (congrArg ((F ≫ e.inv) ≫ ·) he.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (F ≫ ·) (e.inv_hom_id_assoc _)).trans hF))⟩

end FurtherNotions.TheorySpaces
