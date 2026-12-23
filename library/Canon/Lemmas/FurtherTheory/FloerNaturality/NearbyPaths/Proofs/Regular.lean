/-
Regularity in index at most one persists at nearby paths.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Compactness
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.RegularDisc
import Canon.Lemmas.FloerAnalysis.TR.RegularTranslate

/-!
# Regularity in low index is open

On a diagram with one basepoint let a set of generators be closed under classes of discs and let the
index be monotone in the domain on it, as on a strongly admissible diagram for the generators of a
`Spin^c` structure.  If the non-constant discs of index at most one of a path of the data between
these generators are regular, then eventually so are those of nearby paths, all classes at once:
translates of such discs converge to a regular disc.

## Main result

* `FurtherTheory.FloerNaturality.IsNearbyPaths.eventually_isLowRegular`: regularity persists.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality.IsNearbyPaths

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type*}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {W : Set (SymmetricProductSpace D.Surface D.d)} {ι : Type*} {τ : ι → E}
  {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {a₀ : E}
  {l : Filter ι} [l.IsCountablyGenerated] (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
  (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
  (hJ₀ : A.IsPath J₀) (hk : D.k = 1) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
  (hreg : IsLowRegular p S J₀)

include H hF hWV hJ₀ hk hp hp' hS hreg

/-- **Regularity in low index is open.**  For nearby paths the non-constant discs of index at most
one between generators of `S` are eventually regular, all classes at once. -/
theorem eventually_isLowRegular (hord : HasDomainOrder D S) :
    ∀ᶠ i in l, IsLowRegular p S (J i) := by
  have := D.finite_generator
  suffices h : ∀ x : ↥S, ∀ y : ↥S, ∀ᶠ i in l, ∀ (φ : Cls D.lower D.upper x.1 y.1) (μ : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → μ ≤ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1.1 y.1.1 φ, (∃ z z', u z ≠ u z') →
        TR.IsRegularDisc p (J i) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1
          u from
    (eventually_all.2 fun x => eventually_all.2 (h x)).mono fun i hi x hx y hy => hi ⟨x, hx⟩ ⟨y, hy⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  push Not at hbad
  choose φ μ hμ hμ1 u hu hne hirr using hbad
  obtain ⟨σ, ψ, v, v₀, hσ, hψ, hv₀, hne₀, hv, hlim⟩ :=
    H.exists_tendsto_translate hF hWV hJ₀ hk hp hp' hS hreg hord hx hi hμ hμ1 hu hne
  have hiσ : Tendsto (fun n => i (σ n)) atTop l := hi.comp hσ.tendsto_atTop
  have hvn : ∀ n, v n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J (i (σ n))) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 ψ := fun n => by
    obtain ⟨t, ht⟩ := GLUB.exists_translate_eq (hv n)
    exact ht ▸ translate_mem_moduliSpace (hψ n ▸ hu (σ n)) t
  obtain ⟨n, hn⟩ := (eventually_isRegularDisc_of_tendsto (A := A) (J₀ := ⟨J₀, hJ₀⟩)
    (J := fun n => J (i (σ n))) hp hp' (A.hasDiscIndex hp hp') (fun n => (hu _).1)
    (H.tendsto_path.comp hiσ) ⟨hv₀.2.choose, hv₀.2.choose_spec.2⟩
    (hreg x hx y hy ψ _ (hψ 0 ▸ hμ (σ 0)) (hμ1 _) v₀ hv₀ hne₀) hlim
    ((hiσ.eventually H.isSmooth).mono fun n hn =>
      ⟨(hvn n).2.choose, (hvn n).2.choose_spec.2, hn x y ψ _ (hvn n)⟩)).exists
  obtain ⟨t, ht⟩ := GLUB.exists_translate_eq (hv n)
  exact hirr _ ((TR.isRegularDisc_translate_iff t).1 (ht ▸ hn))

end FurtherTheory.FloerNaturality.IsNearbyPaths
