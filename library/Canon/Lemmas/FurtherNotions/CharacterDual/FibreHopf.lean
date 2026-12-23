import Canon.Lemmas.Algebra.ComplexCharacter
import Canon.Lemmas.FurtherNotions.CharacterDual.FibreHomotopy
import Canon.Lemmas.FurtherProofs.ReflectionComparison.HopfLoop
import Canon.Lemmas.StableHomotopy.FundamentalLoopsIso

/-!
# The fibre of the exponential map of spectra is not an Eilenberg–MacLane spectrum

The Hopf map is stably not trivial, so the first homotopy group of the sphere spectrum has a
character other than the trivial one.  These characters form the homotopy group in degree `-2` of
the homotopy fibre of the exponential map of spectra.

## Main results

* `FurtherNotions.CharacterDual.nontrivial_homotopyGroup_one_sphereSpectrum`: the first homotopy group
  of the sphere spectrum is not trivial.
* `FurtherNotions.CharacterDual.nontrivial_fiber_neg_two`: the homotopy group of the fibre in degree
  `-2` is not trivial.
-/

open CategoryTheory SequentialSpectrum

namespace FurtherNotions.CharacterDual

/-- The first homotopy group of the sphere spectrum is not trivial: the class of the Hopf map is
an element other than the identity. -/
theorem nontrivial_homotopyGroup_one_sphereSpectrum :
    Nontrivial (sphereSpectrum.{0}.homotopyGroup 1) := by
  have : Nontrivial ((hoHomotopyGroup 1).obj (toHomotopyCategory.obj
      FurtherProofs.ReflectionComparison.pointThom)) :=
    ⟨_, _, FurtherProofs.ReflectionComparison.homotopyGroupOf_hopfLoop_ne_one⟩
  exact ((hoHomotopyGroup 1).mapIso (sphereFundamentalLoops.iso
    FurtherProofs.ReflectionComparison.pointThomLoops)).toEquiv.nontrivial

/-- The homotopy group of the fibre of the exponential map in degree `-2` is not trivial. -/
theorem nontrivial_fiber_neg_two {H I : SequentialSpectrum.{0}}
    {θ : H.homotopyGroup 0 →* Multiplicative ℂ} {ε : I.homotopyGroup 0 →* ℂˣ} (f : H ⟶ I)
    (hH : H.IsEilenbergMacLane θ) (hI : I.IsBrownComenetzDual ε) :
    Nontrivial ((fiber f).homotopyGroup (-2)) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_fiber f hH hI le_rfl
  have := nontrivial_homotopyGroup_one_sphereSpectrum
  obtain ⟨χ, hχ⟩ := CommGroup.exists_character_ne_one (sphereSpectrum.{0}.homotopyGroup 1)
  have : Nontrivial (sphereSpectrum.{0}.homotopyGroup (1 : ℕ) →* ℂˣ) := ⟨χ, 1, hχ⟩
  exact e.toEquiv.nontrivial

end FurtherNotions.CharacterDual
