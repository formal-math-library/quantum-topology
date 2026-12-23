/-
Paths of the data of one diagram that tend to a path with regular discs of low index.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Pushed
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Counts
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Regular
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedConstant

/-!
# Nearby paths of one choice of data

Let paths of the data of a diagram tend to one whose discs of index at most one are regular.  Then
eventually their discs of index at most one are regular, and each class of index one has as many
unparametrised discs as for the limit.  These discs are near those of the limit, so they take values
in every open set that holds the values of the latter.

## Main results

* `FurtherTheory.FloerNaturality.eventually_isLowRegular_of_tendsto`: regularity.
* `FurtherTheory.FloerNaturality.eventually_nonempty_equiv_orbits`: the counts.
* `FurtherTheory.FloerNaturality.eventually_mem_of_isOpen`: the values.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
  FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {ι : Type*}
  {l : Filter ι} {F : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- Paths of the data that tend to one of them are nearby paths on the constant family. -/
theorem isNearbyPaths_of_isPath (hJ₀ : A.IsPath J₀) (hF : Tendsto F l (𝓝 J₀))
    (hpath : ∀ᶠ i in l, A.IsPath (F i)) :
    IsNearbyPaths A (fun _ : ℝ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) (fun _ : ι => (0 : ℝ)) F 0 J₀ l := by
  refine IsNearbyPaths.of_eq_pullback A.isTrivialisedFamily_refl (empty_subset _) hJ₀
    tendsto_const_nhds hF (hpath.mono fun i hi => hi.1) (hpath.mono fun i hi s hs x hx => ?_)
  rw [pullbackPath_refl]
  exact ContinuousLinearMap.ext fun v => hi.2.1 s hs x hx v

variable [l.IsCountablyGenerated] (hJ₀ : A.IsPath J₀) (hF : Tendsto F l (𝓝 J₀))
  (hpath : ∀ᶠ i in l, A.IsPath (F i)) (hk : D.k = 1) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
  (hreg : IsLowRegular p S J₀) (hord : HasDomainOrder D S)

include hJ₀ hF hpath hk hp hp' hS hreg hord

/-- **Regularity in low index persists.** -/
theorem eventually_isLowRegular_of_tendsto : ∀ᶠ i in l, IsLowRegular p S (F i) :=
  (isNearbyPaths_of_isPath hJ₀ hF hpath).eventually_isLowRegular A.isTrivialisedFamily_refl
    (empty_subset _) hJ₀ hk hp hp' hS hreg hord

omit [l.IsCountablyGenerated] hF hpath in
/-- A class of index one has finitely many unparametrised discs. -/
theorem finite_orbits_of_isLowRegular {x y : D.Generator} (hx : x ∈ S)
    {φ : Cls D.lower D.upper x y}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    (Orbits D.lower D.upper J₀ φ).Finite :=
  ((isNearbyPaths_of_isPath (l := (pure () : Filter Unit)) (F := fun _ => J₀) hJ₀
    tendsto_const_nhds (Eventually.of_forall fun _ => hJ₀)).eventually_ncard_eq_of_class
      A.isTrivialisedFamily_refl (empty_subset _) hJ₀ hk hp hp' hS hreg hord hx hμ).1

/-- **The counts persist.**  Eventually each class of index one has as many unparametrised discs as
for the limit. -/
theorem eventually_nonempty_equiv_orbits :
    ∀ᶠ i in l, ∀ x ∈ S, ∀ y ∈ S, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      Nonempty (Orbits D.lower D.upper (F i) φ ≃ Orbits D.lower D.upper J₀ φ) := by
  filter_upwards [hpath, eventually_isLowRegular_of_tendsto hJ₀ hF hpath hk hp hp' hS hreg hord,
    (isNearbyPaths_of_isPath hJ₀ hF hpath).eventually_ncard_eq A.isTrivialisedFamily_refl
      (empty_subset _) hJ₀ hk hp hp' hS hreg hord] with i hi hri hn x hx y hy φ hμ
  have h₁ := (finite_orbits_of_isLowRegular hi hk hp hp' hS hri hord hx hμ).to_subtype
  have h₀ := (finite_orbits_of_isLowRegular hJ₀ hk hp hp' hS hreg hord hx hμ).to_subtype
  exact Finite.card_eq.1 (by
    simpa only [← Nat.card_coe_set_eq] using hn x hx y hy φ hμ)

/-- **The values.**  Let an open set hold the values of the discs of index at most one of the limit.
Then eventually it holds those of the nearby paths. -/
theorem eventually_mem_of_isOpen {U : Set (SymmetricProductSpace D.Surface D.d)} (hU : IsOpen U)
    (hJU : ∀ x ∈ S, ∀ y ∈ S, ∀ (φ : Cls D.lower D.upper x y) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∀ z, u z ∈ U) (hSU : ∀ x ∈ S, x.1 ∈ U) :
    ∀ᶠ i in l, ∀ x ∈ S, ∀ y ∈ S, ∀ (φ : Cls D.lower D.upper x y) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (F i) (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∀ z, u z ∈ U := by
  have := D.finite_generator
  suffices h : ∀ x y : S, ∀ᶠ i in l, ∀ (φ : Cls D.lower D.upper x.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (F i) (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1.1 y.1.1 φ, ∀ z, u z ∈ U from
    (eventually_all.2 fun x => eventually_all.2 (h x)).mono fun i hi x hx y hy =>
      hi ⟨x, hx⟩ ⟨y, hy⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  push Not at hbad
  choose φ μ hμ hμ1 u hu z hz using hbad
  -- a constant disc has the value of a generator
  have hne : ∀ n, ∃ z z', u n z ≠ u n z' := fun n => by
    by_contra! hconst
    refine hz n ?_
    have h := (hu n).2.choose.1 ⟨-Complex.I, by simp⟩ rfl
    rw [hconst (z n) ⟨-Complex.I, by simp⟩, h]
    exact hSU x hx
  obtain ⟨σ, ψ, v, v₀, hσ, hψ, hv₀, -, hv, hlim⟩ := (isNearbyPaths_of_isPath hJ₀ hF
    hpath).exists_tendsto_translate A.isTrivialisedFamily_refl (empty_subset _) hJ₀ hk hp hp' hS
      hreg hord hx hi hμ hμ1 hu hne
  have hval := hJU x hx y hy ψ (μ (σ 0)) (hψ 0 ▸ hμ (σ 0)) (hμ1 _) v₀ hv₀
  obtain ⟨n, hn⟩ := (hlim.eventually
    (ContinuousMap.eventually_mapsTo isCompact_univ hU fun z _ => hval z)).exists
  obtain ⟨c, hc, h⟩ := (hv n).symm.exists_eq_comp_diskTranslation
  exact hz (σ n) (h ▸ hn (mem_univ (diskTranslation c hc (z (σ n)))))

end FurtherTheory.FloerNaturality

end
