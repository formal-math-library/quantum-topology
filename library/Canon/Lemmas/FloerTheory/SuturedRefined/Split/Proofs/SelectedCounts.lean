/-
The signed counts of a split stabilisation on chosen generators.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.SplitCounts
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.SplitSystems

/-!
# Split stabilisations and groups of chosen generators

Two signed complexes on chosen generators whose counts agree along a bijection of the chosen
generators have the same homology.  A split stabilisation keeps every count at a regular path and
its split path, so the generators of any set and their images with the new crossing span
complexes with the same homology.

## Main results

* `FarFloer.Sutured.nonempty_signedHomology_addEquiv_of_counts`: equal counts along a bijection.
* `FarFloer.Sutured.nonempty_signedHomology_split_addEquiv`: chosen generators of a split.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Sutured

/-- **Equal counts along a bijection.**  Complexes on chosen generators whose signed counts agree
along a bijection of the chosen generators have isomorphic homology. -/
theorem nonempty_signedHomology_addEquiv_of_counts {d d' : ℕ} {X X' : Type}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    [TopologicalSpace X'] [ChartedSpace (Fin d' → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X']
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
    (o : CoherentOrientation 𝒥 Tα Tβ) (o' : CoherentOrientation 𝒥' Tα' Tβ')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X'}
    {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
    {P' : ∀ x y : ↥(Tα' ∩ Tβ'), WhitneyClass Tα' Tβ' (x : X') y → Prop}
    {G : Set ↥(Tα ∩ Tβ)} {G' : Set ↥(Tα' ∩ Tβ')} [Finite G] (e : G ≃ G')
    (h : ∀ x y : G, o'.signedCount J' (e x) (e y) (P' (e x) (e y)) =
      o.signedCount J x.1 y (P x.1 y)) :
    Nonempty (o.signedHomology J P G ≃+ o'.signedHomology J' P' G') := by
  classical
  have : Finite G' := Finite.of_equiv _ e
  have := Fintype.ofFinite G
  have := Fintype.ofFinite G'
  let L := Finsupp.domLCongr (R := ℤ) (M := ℤ) e
  have hcomm : L.toLinearMap ∘ₗ o.signedDifferential J P G =
      o'.signedDifferential J' P' G' ∘ₗ L.toLinearMap := by
    refine Finsupp.lhom_ext fun x a => Finsupp.ext fun z => ?_
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
      CoherentOrientation.signedDifferential, Finsupp.linearCombination_single, map_smul,
      Finsupp.smul_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_single, FarFloer.finsum_single_apply]
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [e.symm_apply_apply, h x z]
  obtain ⟨f⟩ := Signs.nonempty_linearEquiv_of_bijective_homology hcomm
    (fun a _ ⟨b, hb⟩ => ⟨L.symm b, L.injective (by
      rw [← LinearEquiv.coe_coe, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
        LinearEquiv.coe_coe, L.apply_symm_apply, hb, LinearEquiv.coe_coe])⟩)
    fun b hb => ⟨L.symm b, L.injective (by
        rw [map_zero, ← LinearEquiv.coe_coe, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
          LinearEquiv.coe_coe, L.apply_symm_apply, hb]),
      by rw [LinearEquiv.coe_coe, L.apply_symm_apply, sub_self]; exact zero_mem _⟩
  exact ⟨f.toAddEquiv⟩

open Based in
/-- **Chosen generators of a split stabilisation.**  At a regular path and its split path the
complex on any set of generators and the complex on their images have the same homology. -/
theorem nonempty_signedHomology_split_addEquiv {B B' : BasedDiagram}
    {f : OpenPartialHomeomorph B.Surface B'.Surface} {W : Set B'.Surface}
    {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}
    (h : IsSplitStabilisation B B' f W σ τ c K)
    {A : AnalyticData B} {A' : AnalyticData (B'.recount (IsSplitStabilisation.d_eq σ))}
    {χ : B'.Surface → ℝ}
    {K₁ : Set B'.Surface}
    {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (hVK : ∀ x : SymmetricProductSpace B.Surface B.d, (∃ a ∈ points x, a ∉ K) → x ∈ A.nearDiagonal)
    (hK₁ : IsCompact K₁) (hK₁W : K₁ ⊆ W) (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ e ∉ K₁, χ e = 0) (hχ1 : ∀ᶠ e in 𝓝 c, χ e = 1)
    (hJ : A.IsPath J) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hB : B.IsAdmissible)
    (hr : B.IsHatRegular p J) {o : Systems A} {o' : Systems A'}
    (hag : h.AgreeAlongSplit J (splitPath f h.isOpen h.disjoint χ J) o o')
    (S : Set B.Generator) :
    Nonempty (o.signedHomology J (IsHatClass B) S ≃+
      o'.signedHomology (splitPath f h.isOpen h.disjoint χ J)
        (IsHatClass (B'.recount (IsSplitStabilisation.d_eq σ)))
        (h.generatorEquiv '' S)) :=
  have : Finite B.Generator := B.finite_generator
  nonempty_signedHomology_addEquiv_of_counts o o' (h.generatorEquiv.image S) fun x y =>
    h.signedCount_generatorEquiv hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ hp hp' hB hr hag x.1 y.1

end FarFloer.Sutured

end
