import Canon.Lemmas.FoundationalLemmas.StrictSpectrum.Sphere
import Canon.Lemmas.Topology.IndiscreteLoops
import Canon.Topology.OmegaSpectrum

/-!
# Spectra without connectivity or separation

The loop space of the zeroth space can be put in front of a spectrum. Applied to the spectrification
of the sphere spectrum this gives a spectrum, and so an Ω-spectrum, whose space of index one is not
path connected: no connectivity of the spaces is part of the two notions. The indiscrete space
`LoopSet` shows that the spaces of a spectrum need not be separated.

## Main definitions

* `FoundationalLemmas.SpectrumHardening.prependLoops`: the spectrum `ΩE_0, E_0, E_1, …`.

## Main results

* `FoundationalLemmas.SpectrumHardening.exists_spectrum_one_not_joined`
* `FoundationalLemmas.SpectrumHardening.exists_omegaSpectrum_one_not_joined`
* `FoundationalLemmas.SpectrumHardening.not_t2Space_loopSet`
-/

noncomputable section

universe u

open scoped Topology.Homotopy unitInterval ContinuousMap
open Topology

namespace FoundationalLemmas.SpectrumHardening

/-- Evaluation of loops as a map out of the reduced suspension of the loop space. -/
def loopEvaluation (X : Type u) [TopologicalSpace X] (x : X) :
    C(ReducedSuspensionSpace (Ω X x) (Path.refl x), X) :=
  ⟨Quot.lift (fun p : Ω X x × I => p.1 p.2) (by
      have key : ∀ p : Ω X x × I, (p.1 = Path.refl x ∨ p.2 = 0 ∨ p.2 = 1) → p.1 p.2 = x := by
        rintro ⟨γ, θ⟩ (rfl | rfl | rfl)
        exacts [rfl, γ.source, γ.target]
      rintro p q ⟨hp, hq⟩
      rw [key p hp, key q hq]),
    continuous_quot_lift _ continuous_eval⟩

/-- The loop space of the zeroth space put in front of a spectrum. -/
def prependLoops (E : Spectrum.{u}) : Spectrum.{u} where
  space n := Nat.casesOn n (Ω (E.space 0) (E.base 0)) E.space
  topologicalSpace n :=
    Nat.casesOn n (inferInstanceAs (TopologicalSpace (Ω (E.space 0) (E.base 0))))
      fun n => inferInstanceAs (TopologicalSpace (E.space n))
  base n := Nat.casesOn n (Path.refl (E.base 0)) E.base
  structureMap n := Nat.casesOn n (loopEvaluation (E.space 0) (E.base 0)) E.structureMap
  structureMap_base n := Nat.casesOn n rfl E.structureMap_base
  isHomeomorph_loopAdjoint n :=
    Nat.casesOn n (Homeomorph.refl (Ω (E.space 0) (E.base 0))).isHomeomorph
      E.isHomeomorph_loopAdjoint

/-- The space of index one of a spectrum need not be path connected. -/
theorem exists_spectrum_one_not_joined :
    ∃ (E : Spectrum.{u}) (x : E.space 1), ¬Joined x (E.base 1) := by
  obtain ⟨E, x, hx⟩ := StrictSpectrum.exists_spectrum_not_joined.{u}
  exact ⟨prependLoops E, x, hx⟩

/-- The space of index one of an Ω-spectrum need not be path connected. -/
theorem exists_omegaSpectrum_one_not_joined :
    ∃ (X : OmegaSpectrum.{u}) (x : X.space 1), ¬Joined x (X.base 1) := by
  obtain ⟨E, x, hx⟩ := exists_spectrum_one_not_joined.{u}
  refine ⟨{ space := E.space
            base := E.base
            equiv := fun n => (E.isHomeomorph_loopAdjoint n).homeomorph.toHomotopyEquiv
            equiv_base := fun n => Path.ext (funext fun θ => ?_) }, x, hx⟩
  exact (congrArg (E.structureMap n) (Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩)).trans
    (E.structureMap_base n)

/-- The space `LoopSet`, which is homeomorphic to its loop space, is not Hausdorff. -/
theorem not_t2Space_loopSet : ¬T2Space LoopSet := by
  intro h
  have ho : IsOpen ({LoopSet.base}ᶜ : Set LoopSet) := isOpen_compl_singleton
  rcases (TopologicalSpace.isOpen_top_iff _).1 ho with h | h
  · exact Set.eq_empty_iff_forall_notMem.1 h LoopSet.top LoopSet.top_ne_base
  · exact Set.eq_univ_iff_forall.1 h LoopSet.base rfl

end FoundationalLemmas.SpectrumHardening
