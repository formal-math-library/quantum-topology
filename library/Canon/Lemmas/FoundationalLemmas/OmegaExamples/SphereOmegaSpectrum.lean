import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.UnitEquivalence
import Canon.Lemmas.FoundationalLemmas.OmegaExamples.RealizedCWOmegaSpectrum
import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# The Ω-spectrum of CW complexes of the sphere spectrum

The stabilisation of the singular complex of the sphere spectrum is a spectrum of Kan complexes
whose adjoint structure maps are isomorphisms. Its realisation is an Ω-spectrum of CW complexes
in which some space is not contractible, since `π_0` of the sphere spectrum is not trivial.

## Main definitions

* `FoundationalLemmas.OmegaExamples.sphereOmegaSpectrum`: the Ω-spectrum of CW complexes.

## Main results

* `FoundationalLemmas.OmegaExamples.exists_nontrivial_homotopyGroup`: some `π_n(K_n)` is not
  trivial.
* `FoundationalLemmas.OmegaExamples.exists_not_contractibleSpace`: some `K_n` is not contractible.
-/

noncomputable section

open CategoryTheory CobordismProgram
open scoped Topology Topology.Homotopy

namespace FoundationalLemmas.OmegaExamples

/-- The singular complex of the sphere spectrum, stabilised. -/
def stableSphere : SSet.Spectrum.{0} :=
  SimplicialStabilisation.spectrum (singularSpectrum.obj SequentialSpectrum.sphereSpectrum.{0})

/-- The levels of the stabilised sphere spectrum are Kan complexes. -/
theorem kanComplex_stableSphere (m : ℕ) : SSet.KanComplex (stableSphere.X m) :=
  SimplicialStabilisation.kanComplex _ (fun _ => TopCat.kanComplex_toSSet_obj _) m

/-- Its adjoint structure maps are weak equivalences, being isomorphisms. -/
theorem isWeakEquivalence_adjointStructureMap_stableSphere (m : ℕ) :
    HigherCat.IsWeakEquivalence (stableSphere.adjointStructureMap m) :=
  have : IsIso (stableSphere.adjointStructureMap m) :=
    SimplicialStabilisation.isIso_adjointStructureMap _ m
  HigherCat.isWeakEquivalence_of_isIso _

/-- The Ω-spectrum of CW complexes of the sphere spectrum. -/
def sphereOmegaSpectrum : Topology.CWOmegaSpectrum.{0} :=
  realizedOmegaSpectrum stableSphere kanComplex_stableSphere
    isWeakEquivalence_adjointStructureMap_stableSphere

/-- Some space of the Ω-spectrum has a nontrivial homotopy group in the degree of its index. -/
theorem exists_nontrivial_homotopyGroup :
    ∃ n : ℕ+, Nontrivial (π_ n (sphereOmegaSpectrum.space n) (sphereOmegaSpectrum.base n)) := by
  by_contra h
  simp only [not_exists, not_nontrivial_iff_subsingleton] at h
  let X₀ := singularSpectrum.obj SequentialSpectrum.sphereSpectrum.{0}
  have hY : Subsingleton ((spectrumRealisation.obj stableSphere).homotopyGroup 0) := by
    refine ⟨fun a b => ?_⟩
    suffices key : ∀ c : (spectrumRealisation.obj stableSphere).homotopyGroup 0, c = 1 from
      (key a).trans (key b).symm
    intro c
    obtain ⟨j, x, rfl⟩ := SequentialSpectrum.homotopyGroupOf_surjective _ 0 c
    have : Subsingleton ((spectrumRealisation.obj stableSphere).Stage 0 2 j) :=
      h ⟨2 + j, by omega⟩
    exact (congrArg _ (this.elim x 1)).trans (map_one _)
  have hX : Subsingleton ((spectrumRealisation.obj X₀).homotopyGroup 0) :=
    @Function.Injective.subsingleton _ _ _
      (weakEquivalences_spectrumRealisation_map_unit X₀
        (fun _ => TopCat.kanComplex_toSSet_obj _) 0).1 hY
  exact not_subsingleton (SequentialSpectrum.sphereSpectrum.{0}.homotopyGroup 0)
    (@Function.Surjective.subsingleton _ _ _ hX
      (weakEquivalences_realisationCounit SequentialSpectrum.sphereSpectrum.{0} 0).2)

/-- Some space of the Ω-spectrum is not contractible. -/
theorem exists_not_contractibleSpace :
    ∃ n : ℕ+, ¬ ContractibleSpace (sphereOmegaSpectrum.space n) := by
  obtain ⟨n, hn⟩ := exists_nontrivial_homotopyGroup
  refine ⟨n, fun hc => ?_⟩
  have : Nonempty (Fin (n : ℕ)) := ⟨⟨0, n.pos⟩⟩
  exact not_subsingleton (π_ n (sphereOmegaSpectrum.space n) (sphereOmegaSpectrum.base n))
    (HomotopyGroup.subsingleton_of_contractibleSpace _)

end FoundationalLemmas.OmegaExamples
