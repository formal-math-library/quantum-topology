import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.LoopEquiv
import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.WeakEquivalence
import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# A non-contractible Ω-spectrum

The replacement of the sphere spectrum is an Ω-spectrum, with homotopy equivalences to the loop
spaces, in which some space is not contractible: the replacement keeps `π_0` of the spectrum,
which is not trivial.

## Main definitions

* `FoundationalLemmas.OmegaExamples.sphereReplacement`: the Ω-spectrum of the sphere spectrum.

## Main results

* `FoundationalLemmas.OmegaExamples.exists_nontrivial_homotopyGroup_sphereReplacement`: some
  `π_q(S_q)` is not trivial.
* `FoundationalLemmas.OmegaExamples.exists_not_contractibleSpace_sphereReplacement`: some `S_q` is
  not contractible.
-/

noncomputable section

universe u

open CategoryTheory
open FoundationalLemmas.OmegaReplacement (toOmegaSpectrum replacementObj
  weakEquivalences_toReplacement)
open scoped Topology Topology.Homotopy

namespace FoundationalLemmas.OmegaExamples

/-- The Ω-spectrum of the sphere spectrum. -/
def sphereReplacement : Topology.OmegaSpectrum.{u} :=
  toOmegaSpectrum SequentialSpectrum.sphereSpectrum.{u}

/-- Some space of the Ω-spectrum has a nontrivial homotopy group in the degree of its index, a
positive one. -/
theorem exists_nontrivial_homotopyGroup_sphereReplacement :
    ∃ q : ℕ, 0 < q ∧
      Nontrivial (π_ q (sphereReplacement.{u}.space q) (sphereReplacement.{u}.base q)) := by
  by_contra h
  simp only [not_exists, not_and, not_nontrivial_iff_subsingleton] at h
  refine not_subsingleton (SequentialSpectrum.sphereSpectrum.{u}.homotopyGroup 0) ?_
  refine @Function.Injective.subsingleton _ _ _
    (weakEquivalences_toReplacement (X := SequentialSpectrum.sphereSpectrum.{u}) 0).1
    ⟨fun a b => ?_⟩
  suffices key : ∀ c : (replacementObj SequentialSpectrum.sphereSpectrum.{u}).homotopyGroup 0,
      c = 1 from (key a).trans (key b).symm
  intro c
  obtain ⟨j, x, rfl⟩ := SequentialSpectrum.homotopyGroupOf_surjective _ 0 c
  have := h (2 + j) (by omega)
  exact (congrArg _ (this.elim x 1)).trans (map_one _)

/-- Some space of the Ω-spectrum is not contractible. -/
theorem exists_not_contractibleSpace_sphereReplacement :
    ∃ q : ℕ, ¬ ContractibleSpace (sphereReplacement.{u}.space q) := by
  obtain ⟨q, hq, hn⟩ := exists_nontrivial_homotopyGroup_sphereReplacement
  refine ⟨q, fun hc => ?_⟩
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact not_subsingleton (π_ q (sphereReplacement.{u}.space q) (sphereReplacement.{u}.base q))
    (HomotopyGroup.subsingleton_of_contractibleSpace _)

end FoundationalLemmas.OmegaExamples
