import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatTransitivity
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.Crossing
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection

/-!
# Invariance under handleslides

The proofs assume of handleslides that the hat complexes of the two diagrams are equivalent, with a
partner for each choice of filtration levels.  The official notion of equivalence asks for one
choice of levels on each side.  As two choices differ by a constant on each part of the relative
grading, both say the same, for each pair of diagrams and so for the claim about all handleslides.

## Main results

* `Published2.Links.HandleslideClaim.areHatEquivalent_iff`: for two given paths.
* `Published2.Links.HandleslideClaim.areHatEquivalentForGenericPaths_iff`: for generic paths.
* `Published2.Links.HandleslideClaim.hasHandleslideInvariance_iff`: the claim on handleslides.
-/

open scoped Manifold

namespace Published2.Links.HandleslideClaim

open FloerAnalysis

variable {D D' : PointedDiagram}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
    TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
  {z : Finset D.Surface} {z' : Finset D'.Surface}

/-- In an equivalence of filtered hat complexes every choice of levels has a partner. -/
theorem hasFilteredPartners (h : D.VanishesOnPeriodic z → AreEquivalent D J z D' J' z') :
    HasFilteredPartners D J z D' J' z' := fun hv => by
  obtain ⟨-, hv', A₀, A₀', hA₀, hA₀', e⟩ := h hv
  have := D.finite_generator
  have := D'.finite_generator
  refine ⟨hv', ⟨A₀, hA₀⟩, fun A hA => ?_⟩
  obtain ⟨s, hs, he⟩ := e.symm.exists_add_levels (s' := fun x => A x - A₀ x) fun x y m hm =>
    hA.sub_eq_sub_of_hasDegreeDifference hv hA₀ hm
  simp only [add_sub_cancel] at he
  exact ⟨_, hA₀'.add_of_forall_eq hs, he.symm⟩

/-- The equivalence of hat complexes in the proofs says that the complexes are equivalent without
filtration, and equivalent as filtered complexes when either set of points filters. -/
theorem areHatEquivalent_iff : AreHatEquivalent D J z D' J' z' ↔
    AreEquivalent D J ∅ D' J' ∅ ∧
      (D.VanishesOnPeriodic z ∨ D'.VanishesOnPeriodic z' → AreEquivalent D J z D' J' z') := by
  refine ⟨fun h => ⟨h.areEquivalent_empty, h.areEquivalent⟩, fun ⟨⟨_, _, _, _, _, _, e⟩, h⟩ =>
    ⟨areFilteredHomotopyEquivalent_unfiltered e, hasFilteredPartners fun hv => h (.inl hv),
      hasFilteredPartners fun hv => ?_⟩⟩
  obtain ⟨h1, h2, A, A', hA, hA', e'⟩ := h (.inr hv)
  exact ⟨h2, h1, A', A, hA', hA, e'.symm⟩

/-- The same for generic paths: the proofs' equivalence is the conclusion of the official theorem on
handleslides. -/
theorem areHatEquivalentForGenericPaths_iff {data : AnalyticData D} {data' : AnalyticData D'} :
    AreHatEquivalentForGenericPaths data z data' z' ↔
      AreEquivalentForGenericPaths data ∅ data' ∅ ∧
        (D.VanishesOnPeriodic z ∨ D'.VanishesOnPeriodic z' →
          AreEquivalentForGenericPaths data z data' z') := by
  refine ⟨fun h => h.invariance, fun ⟨⟨P, P', hP, hP', h⟩, h'⟩ => ?_⟩
  by_cases hv : D.VanishesOnPeriodic z ∨ D'.VanishesOnPeriodic z'
  · obtain ⟨Q, Q', hQ, hQ', hz⟩ := h' hv
    exact ⟨_, _, hP.and_of_compactSpace hQ, hP'.and_of_compactSpace hQ', fun J J' hJ hJ' =>
      areHatEquivalent_iff.2 ⟨h J J' hJ.1 hJ'.1, fun _ => hz J J' hJ.2 hJ'.2⟩⟩
  · exact ⟨P, P', hP, hP', fun J J' hJ hJ' =>
      areHatEquivalent_iff.2 ⟨h J J' hJ hJ', fun hv' => absurd hv' hv⟩⟩

/-- **Invariance under handleslides.**  What the proofs assume of handleslides is that for two
admissible diagrams which differ by a handleslide the hat complexes are equivalent for generic
paths in the official sense, without filtration and, where the further points filter, with it. -/
theorem hasHandleslideInvariance_iff : Stab.HasHandleslideInvariance ↔
    ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ Set.range (D.lower i) ∪ Set.range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsHandleslide (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreEquivalentForGenericPaths data ∅ data' ∅ ∧
          (D.VanishesOnPeriodic z ∨ D'.VanishesOnPeriodic z' →
            AreEquivalentForGenericPaths data z data' z') := by
  simp only [Stab.HasHandleslideInvariance, areHatEquivalentForGenericPaths_iff]

end Published2.Links.HandleslideClaim
