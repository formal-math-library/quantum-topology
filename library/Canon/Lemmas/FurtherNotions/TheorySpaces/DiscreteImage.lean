import Canon.Lemmas.FurtherNotions.TheorySpaces.TheoryClass
import Canon.Lemmas.StableHomotopy.ConcentratedDetection
import Canon.Lemmas.StableHomotopy.DeformationClassDegree
import Canon.Lemmas.StableHomotopy.DiscreteTorsion
import Canon.Lemmas.StableHomotopy.SwapAveraging

/-!
# The deformation classes of discrete theories as an image

A class of continuous reflection positive theories is the deformation class of a discrete one
exactly when its theory with reflection structure comes from a discrete theory.  This does not
depend on the exponential sequence, as a class lifts along its map exactly when it is trivial on
the homotopy group in the degree of the integers.

See more: Freed and Hopkins, *Reflection positivity and invertible topological phases*, (8.27).

## Main results

* `GSpectrum.RealExponentialSequence.exists_comp_toContinuous_iff`: lifts along the map.
* `SymmetryType.Stabilization.ReflectionLift.mem_deformationClasses_iff_exists`: the deformation
  classes as an image, for any exponential sequence.
-/

open CategoryTheory Opposite HigherCat FurtherNotions.TheorySpaces

noncomputable section

namespace GSpectrum

/-- **Lifts along the map of an exponential sequence** exist exactly for the classes that are
trivial on the homotopy group in its degree. -/
theorem RealExponentialSequence.exists_comp_toContinuous_iff {J : SequentialSpectrum.{0}} {d : ℕ}
    (E : RealExponentialSequence J d) {A : GSpectrum.{0} ℤˣ}
    (φ : BorelHomotopyClasses A
      (gammaTwist ((trivial ℤˣ).obj (SequentialSpectrum.suspension^[d] J)))) :
    (∃ F, F ≫ E.toContinuous = φ) ↔
      ∀ z, ((SequentialSpectrum.hoHomotopyGroupCommGrp (d : ℤ)).map (hoForget.map φ)).hom z = 1 := by
  obtain ⟨C, i, hi, h⟩ := E.exists_inclusion_iff
  obtain ⟨ι, hι, -, hinj, -⟩ := hi.2.2
  have hc := hoForget_map_comp_apply φ ((toBorelHomotopyCategory ℤˣ).map i) (d : ℤ)
  refine (h A φ).trans ⟨fun h₀ z => hinj ?_, fun h₁ => ?_⟩
  · refine (hc z).symm.trans (Eq.trans ?_ (map_one _).symm)
    rw [h₀, Functor.map_zero]
    exact SequentialSpectrum.hoHomotopyGroupCommGrp_map_zero _ _ _ z
  · exact eq_zero_of_hoForget_map_eq_zero (hi.bijective_pow 2 two_pos)
      (SequentialSpectrum.eq_zero_of_homotopyGroupMap_eq_one hi.1 d hi.2.1 ι hι _ fun z =>
        (hc z).trans ((congrArg _ (h₁ z)).trans (map_one _)))

end GSpectrum

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-- **The deformation classes of discrete theories** are the classes of reflection positive theories
whose theory with reflection structure comes from a discrete one, for any exponential sequence. -/
theorem mem_deformationClasses_iff_exists
    (E : GSpectrum.RealExponentialSequence andersonDual (m + 1 + 1))
    (x : SSet.π₀ (reflectionPositiveTheories T)) :
    x ∈ DeformationClasses T ↔
      ∃ y, SSet.mapπ₀ (changeCoefficients (GSpectrum.fiberProjection E.inclusion)
          (T.reflectionLift.span 0).bulk) y =
        SSet.mapπ₀ (bulkPart _ (T.reflectionLift.span 0)) x := by
  have h := mem_liftableClasses_iff_mem_spanDeformationClasses T.reflectionLift (J := andersonDual)
  refine ((h _ x).trans ?_).trans ((h E x).symm.trans
    (Set.ext_iff.1 (range_mapπ₀_hoPullback_snd _ _) x))
  exact (GSpectrum.RealExponentialSequence.exists_comp_toContinuous_iff _ _).trans
    (E.exists_comp_toContinuous_iff _).symm

end SymmetryType.Stabilization.ReflectionLift
