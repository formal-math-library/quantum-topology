/-
A pair of regular paths of a split stabilisation with systems for all chosen generators.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.SplitPartners
import Canon.Lemmas.FloerTheory.SuturedRefined.Split.Proofs.SelectedCounts

/-!
# Partners of a split stabilisation on chosen generators

At one regular path and its split path every system of either diagram of a split stabilisation
has one system of the other with which, for every set of generators and the set of their images,
the signed hat complexes on the two sets have one homology.  The system does not depend on the
set.

## Main results

* `FarFloer.Sutured.exists_selected_split_pair`: the pair of paths and the partners.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Sutured

open Based in
/-- **Partners at a pair of regular paths.**  A split stabilisation has regular paths on both
sides at which every system of one has a system of the other with the same homology on all sets
of generators that correspond. -/
theorem exists_selected_split_pair {B B' : BasedDiagram}
    {f : OpenPartialHomeomorph B.Surface B'.Surface} {W : Set B'.Surface}
    {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}
    (h : IsSplitStabilisation B B' f W σ τ c K) (hB : B.IsAdmissible) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ (A : AnalyticData B) (A' : AnalyticData (B'.recount (IsSplitStabilisation.d_eq σ)))
      (J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d))
      (J' : EndomorphismPath 𝓘(ℝ, Fin (B.d + 1) → ℂ)
        (SymmetricProductSpace B'.Surface (B.d + 1))),
      A.IsPath J ∧ A'.IsPath J' ∧ B.IsHatRegular p J ∧
      (B'.recount (IsSplitStabilisation.d_eq σ)).IsHatRegular p J' ∧
      (∀ o : Systems A, ∃ o' : Systems A', ∀ S : Set B.Generator,
        Nonempty (o.signedHomology J (IsHatClass B) S ≃+ o'.signedHomology J'
          (IsHatClass (B'.recount (IsSplitStabilisation.d_eq σ))) (h.generatorEquiv '' S))) ∧
      ∀ o' : Systems A', ∃ o : Systems A, ∀ S : Set B.Generator,
        Nonempty (o.signedHomology J (IsHatClass B) S ≃+ o'.signedHomology J'
          (IsHatClass (B'.recount (IsSplitStabilisation.d_eq σ))) (h.generatorEquiv '' S)) := by
  obtain ⟨A, A', χ, K₁, hVK, hK₁, hK₁W, hχ, hχI, hχ0, hχ1, hsplit⟩ := h.exists_splitData
  have hgen := NearlySymmetricData.HoldsForGenericPath.and_isPath
    (A.holdsForGenericPath_isHatRegular (p := p) hp hp')
  obtain ⟨J, ⟨hr, hJ⟩, -⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath hgen hgen
  have hr' := h.isHatRegular_splitPath hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ hp hp' hr
  obtain ⟨o₀, o₀', h₀⟩ := h.exists_agreeAlongSplit hχ1 hJ (hsplit J hJ) hp hp' hr
  refine ⟨A, A', J, splitPath f h.isOpen h.disjoint χ J, hJ, hsplit J hJ, hr, hr', fun o => ?_,
    fun o' => ?_⟩
  · obtain ⟨o', ho'⟩ := h.exists_system_right h₀ (hasDomainSigns B) hJ o
    exact ⟨o', nonempty_signedHomology_split_addEquiv h hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ hp hp' hB
      hr ho'⟩
  · obtain ⟨o, ho⟩ := h.exists_system_left h₀ o'
    exact ⟨o, nonempty_signedHomology_split_addEquiv h hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ hp hp' hB
      hr ho⟩

end FarFloer.Sutured

end
