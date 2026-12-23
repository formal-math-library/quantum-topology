import Canon.FurtherTheory.StolzTeichner.TopologicalModularForms

/-!
# Topological modular forms as a limit

The ring spectrum `TMF` is the limit of the elliptic cohomology theories `O^top(R, E)` over the
étale site of the moduli stack of elliptic curves. Limits up to homotopy are the values of the right
adjoint to the functor of constant diagrams between homotopy categories.

* `FurtherTheory.TopologicalModularForms.exists_globalSections_eq_iff`: the ring spectra `TMF` are
  the ones that are equivalent to this limit.
-/

open CategoryTheory AlgebraicGeometry.EllipticCurve FurtherNotions

namespace FurtherTheory.TopologicalModularForms

/-- **`TMF` is the limit of the derived structure sheaf.** Once there is a ring spectrum `TMF`, let
`lim` be the right adjoint to constant diagrams on the homotopy categories and `O` any derived
structure sheaf. A ring spectrum is `TMF` if and only if it is equivalent to `lim O`. -/
theorem exists_globalSections_eq_iff (M : TopologicalModularForms)
    {O : EtaleSite.{0}ᵒᵖ ⥤ CommutativeRingSpectrum} (hO : IsDerivedStructureSheaf O)
    {lim : (stableEquivalences.functorCategory EtaleSite.{0}ᵒᵖ).Localization ⥤
      stableEquivalences.Localization}
    (adj : constantDiagram stableEquivalences EtaleSite.{0}ᵒᵖ ⊣ lim) (A : CommutativeRingSpectrum) :
    (∃ N : TopologicalModularForms, N.globalSections = A) ↔
      Nonempty (stableEquivalences.Q.obj A ≅
        lim.obj ((stableEquivalences.functorCategory EtaleSite.{0}ᵒᵖ).Q.obj O)) := by
  constructor
  · rintro ⟨⟨A, P, -, hu, ⟨r⟩⟩, rfl⟩
    obtain ⟨e⟩ := hu O hO
    exact ⟨r.uniqueUpToIso (adj.representableBy _) ≪≫ lim.mapIso e.symm⟩
  · rintro ⟨e⟩
    obtain ⟨P, -, hu, -⟩ := M.isTopologicalModularForms
    obtain ⟨f⟩ := hu O hO
    refine ⟨⟨A, O, hO, fun F hF => (hu F hF).map (· ≪≫ f.symm), ⟨?_⟩⟩, rfl⟩
    exact (adj.representableBy _).ofIsoObj e

end FurtherTheory.TopologicalModularForms
