import Canon.FurtherTheory.StolzTeichner.TopologicalModularForms

/-!
# The spectrum of topological modular forms is unique

The global sections of all derived structure sheaves on the étale site of the moduli stack of
elliptic curves are equivalent.

* `FurtherTheory.IsTopologicalModularForms.tfae`: the ring spectra `TMF` are the global sections of
  every such sheaf, and the ring spectra that are equivalent to one of them.
-/

open CategoryTheory FurtherNotions FurtherTheory.TopologicalModularForms

namespace FurtherTheory.IsTopologicalModularForms

/-- **`TMF` is unique up to equivalence.**  Let `A` be `TMF`.  A ring spectrum `B` is `TMF` if and
only if it is the homotopy limit of the values of every derived structure sheaf, and if and only if
it is equivalent to `A`. -/
theorem tfae {A : CommutativeRingSpectrum} (h : IsTopologicalModularForms A)
    (B : CommutativeRingSpectrum) :
    [IsTopologicalModularForms B,
      ∀ O, IsDerivedStructureSheaf O → IsHomotopyLimit stableEquivalences O B,
      Nonempty (stableEquivalences.Q.obj A ≅ stableEquivalences.Q.obj B)].TFAE := by
  tfae_have 1 → 2 := fun ⟨O', _, hu, ⟨r⟩⟩ O hO => (hu O hO).map fun e =>
    r.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso e.symm))
  tfae_have 2 → 3 := fun hB => by
    obtain ⟨O, hO, -, ⟨r⟩⟩ := h
    exact (hB O hO).map r.uniqueUpToIso
  tfae_have 3 → 1 := fun ⟨e⟩ => by
    obtain ⟨O, hO, hu, ⟨r⟩⟩ := h
    exact ⟨O, hO, hu, ⟨r.ofIsoObj e.symm⟩⟩
  tfae_finish

end FurtherTheory.IsTopologicalModularForms
