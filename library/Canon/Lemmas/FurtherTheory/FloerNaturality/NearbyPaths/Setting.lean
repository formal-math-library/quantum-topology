/-
Paths of almost complex structures pulled back from nearby surfaces of a trivialised family.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Family.NearbyPullbacks

/-!
# Nearby paths

On a diagram with analytic data let paths `J i` of almost complex structures tend to a path of the
data.  Near the diagonal they are the complex structures of the surfaces of a trivialised family, at
parameters that tend to its base, and their discs are smooth up to the boundary and have
exponential ends; both hold for the pullbacks of paths of data on these surfaces.  Eventually the
discs have domains without negative coefficient, and their Dirichlet integrals are bounded by their
multiplicities at the marked points, with one constant.

## Main definition

* `FurtherTheory.FloerNaturality.IsNearbyPaths A Φ τ J a₀ J₀ l`: the setting.

## Main results

* `FurtherTheory.FloerNaturality.IsNearbyPaths.eventually_nonneg_domain`: the domains.
* `FurtherTheory.FloerNaturality.IsNearbyPaths.exists_eventually_dirichlet`: the Dirichlet
  integrals.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {D : PointedDiagram} (A : AnalyticData D) {E : Type*} [NormedAddCommGroup E]
  {S : E → Type*} [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace ℂ (S a)]
  [∀ a, RiemannSurface (S a)] [∀ a, Nonempty (S a)]
  (Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (S a) D.d) {ι κ : Type*} (τ : ι → E)
  (J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (a₀ : E)
  (J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (l : Filter ι)

/-- Along `l` the parameters `τ i` tend to `a₀` and the paths `J i` of almost complex structures
tend to `J₀`.  Near the diagonal of the data `A` they are the complex structures of the surfaces
`S (τ i)`, pulled back by `Φ (τ i)`, and their discs are smooth up to the boundary and have
exponential ends. -/
structure IsNearbyPaths : Prop where
  tendsto_param : Tendsto τ l (𝓝 a₀)
  tendsto_path : Tendsto J l (𝓝 J₀)
  isAlmostComplexPath : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J i)
  eq_pullback : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ A.nearDiagonal, J i s x =
    pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (S (τ i)) D.d)) s x
  isSmooth : ∀ᶠ i in l, ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧ HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1

namespace IsNearbyPaths

variable {A Φ τ J a₀ J₀ l} (H : IsNearbyPaths A Φ τ J a₀ J₀ l)

include H

/-- Nearby paths along a map to their index set. -/
theorem comp {k : Filter κ} {σ : κ → ι} (hσ : Tendsto σ k l) :
    IsNearbyPaths A Φ (τ ∘ σ) (J ∘ σ) a₀ J₀ k :=
  ⟨H.tendsto_param.comp hσ, H.tendsto_path.comp hσ, hσ.eventually H.isAlmostComplexPath,
    hσ.eventually H.eq_pullback, hσ.eventually H.isSmooth⟩

variable [NormedSpace ℝ E] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S a}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : S a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)

include hF hWV

/-- **The domains are not negative.**  Eventually the classes of discs have domains without
negative coefficient. -/
theorem eventually_nonneg_domain :
    ∀ᶠ i in l, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p := by
  obtain ⟨-, ⟨-, -, hV, hdis, hBV, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  filter_upwards [H.tendsto_param.eventually (ball_mem_nhds a₀ hr), H.eq_pullback] with i hi hiV
  intro x y φ u hu
  exact hF.exists_nonneg_isDomain hrU hi (fun k => (D.isClosed_circles k).1)
    (fun k => (D.isClosed_circles k).2) A.meetsEveryRegion ⟨hV, hdis, hBV, hT, hg⟩ hWV hiV hu

/-- **The Dirichlet integrals are bounded by the multiplicities**, with one constant. -/
theorem exists_eventually_dirichlet (hJ₀ : A.IsPath J₀) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {e : SymmetricProductSpace D.Surface D.d → F}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, F) ∞ e) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ M : ℕ,
      (∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) z φ n → n ≤ (M : ℤ)) →
      dirichletIntegral (e ∘ stripForm u) univ ≤ ENNReal.ofReal (C * M) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨-, ⟨-, -, hV, hdis, hBV, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨C, hC⟩ := hF.exists_eventually_energy_le_mul (G := G)
    (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2)
    (isChartNull_iUnion fun k => (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
      (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff))
    A.meetsEveryRegion ⟨hV, hdis, hBV, hT, hg⟩ hWV hJ₀ H.tendsto_param H.tendsto_path
    H.isAlmostComplexPath H.eq_pullback
  obtain ⟨K, hK⟩ := exists_forall_dirichletIntegral_stripForm_le G he
    (isCompact_univ : IsCompact (univ : Set (SymmetricProductSpace D.Surface D.d)))
  refine ⟨K * C, ?_⟩
  filter_upwards [hC, H.isSmooth] with i hi hsm
  intro x y φ u hu M hM
  obtain ⟨hsmu, hexp⟩ := hsm x y φ u hu
  refine (hK u (diskExtension u) (fun _ _ => rfl) (mapsTo_univ _ _)
    fun z hz => ((hu.2.2.2.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt).trans ?_
  rw [← NNReal.coe_natCast, ← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, mul_assoc,
    ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_natCast]
  gcongr
  exact hi x.1 y.1 φ u hu (EN.energy_ball_ne_top hsmu hexp) M hM

end IsNearbyPaths

end FurtherTheory.FloerNaturality
