import Canon.Lemmas.FoundationalLemmas.EilenbergMacLaneSpectrum.ZModTwo
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.RealizationCWComplex
import Canon.Lemmas.Topology.WeakHomotopyEquivComponents
import Canon.Topology.OmegaSpectrum.CW

/-!
# An Ω-spectrum of CW complexes with a disconnected first complex

The realised cocycle spectrum of an abelian group `A`, read from index one, is an Ω-spectrum of
CW complexes whose first complex is discrete with the points of `A`. Hence the complexes of an
Ω-spectrum need not be connected, and a map to the loops sends a point outside the component of
the base point to a loop outside the component of the constant loop.

## Main results

* `FoundationalLemmas.SpectrumHardening.exists_cwOmegaSpectrum_discrete_one`
* `FoundationalLemmas.SpectrumHardening.exists_cwOmegaSpectrum_one_not_joined`
* `FoundationalLemmas.SpectrumHardening.not_joined_map_refl`
-/

noncomputable section

open scoped Topology.Homotopy
open Topology

namespace FoundationalLemmas.SpectrumHardening

open EilenbergMacLaneSpectrum OmegaExamples

/-- For every abelian group there is an Ω-spectrum of CW complexes whose first complex is
discrete, with the elements of the group as points. -/
theorem exists_cwOmegaSpectrum_discrete_one (A : Type) [AddCommGroup A] :
    ∃ X : CWOmegaSpectrum.{0}, DiscreteTopology (X.space 1) ∧ Nonempty (A ≃ X.space 1) := by
  let X : CWOmegaSpectrum.{0} :=
    { space := fun n => (spectrumOf A).space n.natPred
      t2Space := fun _ => SSet.t2Space_toTop
      cwComplex := fun n => realizationCWComplex ((cocycleSpectrum A).X n.natPred)
      base := fun n => (spectrumOf A).base n.natPred
      map := fun n => match n with
        | ⟨k + 1, _⟩ => toLoops (spectrumOf A) k
      map_base := fun n => match n with
        | ⟨k + 1, _⟩ => toLoops_base (spectrumOf A) k
      isWeakHomotopyEquiv_map := fun n => match n with
        | ⟨k + 1, _⟩ => EilenbergMacLaneSpectrum.isWeakHomotopyEquiv_toLoops A k }
  exact ⟨X, discreteTopology_zero A, nonempty_equiv_zero A⟩

/-- The first complex of an Ω-spectrum of CW complexes need not be path connected. -/
theorem exists_cwOmegaSpectrum_one_not_joined :
    ∃ (X : CWOmegaSpectrum.{0}) (x : X.space 1), ¬Joined x (X.base 1) := by
  obtain ⟨X, hd, ⟨e⟩⟩ := exists_cwOmegaSpectrum_discrete_one (ZMod 2)
  obtain ⟨x, hx⟩ : ∃ x, x ≠ X.base 1 :=
    haveI : Nontrivial (X.space 1) := e.symm.nontrivial
    exists_ne _
  exact ⟨X, x, fun h => hx h.eq_in_totallyDisconnectedSpace⟩

/-- The map to the loops sends a point that is not joined to the base point to a loop that is
not joined to the constant loop. -/
theorem not_joined_map_refl (X : CWOmegaSpectrum.{0}) {n : ℕ+} {x : X.space n}
    (hx : ¬Joined x (X.base n)) : ¬Joined (X.map n x) (Path.refl (X.base (n + 1))) := fun h =>
  hx ((X.isWeakHomotopyEquiv_map n).joined_of_joined_apply
    (h.trans (by rw [X.map_base n])))

end FoundationalLemmas.SpectrumHardening
