/-
Continuous paths over moving marked surfaces, carried to one surface.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.TransitionPath
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.SmoothPaths

/-!
# Carried paths

Paths that are continuous along a curve of marked surfaces come from paths over the surface at the
time `0` that converge in all derivatives, and so do the complex structures.  The maps between the
surfaces carry them off a closed set of tuples near the diagonal.

## Main definitions

* `FurtherProofs.FloerNaturality.CarriesPaths`: a map carries two paths to a path and to the
  complex structure.

## Main results

* `FurtherProofs.FloerNaturality.IsContinuousCurve.exists_carriesPaths`: the paths over the
  surface at the time `0`.
-/

open Set Metric Function Filter FloerAnalysis FurtherTheory.FloerNaturality
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- On the tuples off the set `W` the map `z` carries the path `M` to the path `L` and the path `K`
to the complex structure. -/
def CarriesPaths {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [Nonempty X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [Nonempty Y] {d : ℕ}
    (W : Set (SymmetricProductSpace X d))
    (M K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X d))
    (L : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace Y d)) (z : X → Y) : Prop :=
  ∀ s, ∀ x ∉ W, ∀ v : Fin d → ℂ,
    ((show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace.map z) x
      (M s x v)) = L s (SymmetricProductSpace.map z x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.map z) x v)) ∧
    (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace.map z) x
      (K s x v)) = Complex.I • (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.map z) x v)

variable {D : PointedDiagram} {A : AnalyticData D} {Z : ℝ → MarkedSurface D.Surface}
  {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (Z t).Carrier D.d)}

/-- **Continuous paths over marked surfaces, carried to one surface,** are continuous. -/
theorem IsContinuousCurve.exists_carriesPaths (hJ : IsContinuousCurve A.nearDiagonal Z J)
    (hJA : ∀ t, (markedData (Z t) A).IsPath (J t)) :
    ∃ (W : Set (SymmetricProductSpace (Z 0).Carrier D.d)) (M K : ℝ → EndomorphismPath
        𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace (Z 0).Carrier D.d)), IsClosed W ∧
      W ⊆ (markedData (Z 0) A).nearDiagonal ∧
      (∀ x₁, IsSmoothLimit (𝓝 0) (PathSpace.chartDomain (Fin D.d → ℂ) x₁)
        (fun t => coefficients (M t) x₁) (coefficients (M 0) x₁)) ∧
      (∀ x₁, IsSmoothLimit (𝓝 0) (PathSpace.chartDomain (Fin D.d → ℂ) x₁)
        (fun t => coefficients (K t) x₁) (coefficients (K 0) x₁)) ∧
      ∀ᶠ t in 𝓝 0, CarriesPaths W (M t) (K t) (J t) ((Z 0).map.symm.trans (Z t).map) := by
  obtain ⟨ε, τ, W, Φ, hε, hτ, hτid, -, hWV, hF⟩ :=
    hJ.isSurfaceFamily.exists_isTrivialisedFamily isOpen_univ (mem_univ (0 : ℝ))
      (g := fun t => (markedData (Z t) A).metric)
      (fun t _ => (markedData (Z t) A).toNearlySymmetricData.metric_mul_I)
      (fun t _ => metric_markedData (Z t) A)
      (markedData (Z 0) A).toNearlySymmetricData.isOpen_nearDiagonal
      (markedData (Z 0) A).toNearlySymmetricData.diagonal_subset
  have hτev : ∀ᶠ a in 𝓝 (0 : ℝ), τ a = a := eventually_of_mem (ball_mem_nhds 0 hε) hτid
  have hlim := hJ.tendsto τ W Φ _ _ hτ hτev (nearDiagonal_markedData (Z 0) A ▸ hWV) hF
  have hac := fun a => (isAlmostComplexPath_iff (intertwines_pullbackPath (Φ a) _)).1
    (hJA (τ a)).1
  have h0 : pullbackPath (Φ 0) (J (τ 0)) = J 0 :=
    pullbackPath_of_eq_zero hτev.self_of_nhds (Φ 0) hF.apply_base
  refine ⟨W, fun a => pullbackPath (Φ a) (J (τ a)), referencePath Φ, hF.isClosed_support, hWV,
    isSmoothLimit_path (fun a => contDiffOn_coefficients (hac a).2)
      (contDiffOn_coefficients (hac 0).2) (hlim.trans (congrArg 𝓝 h0.symm).le),
    isSmoothLimit_path (fun a => contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ a).2)
      (contDiffOn_coefficients (isAlmostComplexPath_referencePath Φ 0).2)
      (tendsto_referencePath hF tendsto_id), ?_⟩
  have key : ∀ M K t t', t = t' → CarriesPaths W M K (J t) ((Z 0).map.symm.trans (Z t).map) →
      CarriesPaths W M K (J t') ((Z 0).map.symm.trans (Z t').map) := by
    rintro M K t _ rfl h
    exact h
  filter_upwards [hτev] with a ha
  refine key _ _ _ _ ha fun s x hx v => ?_
  have h1 : Φ a =ᶠ[𝓝 x] SymmetricProductSpace.map ((Z 0).map.symm.trans (Z (τ a)).map) := by
    filter_upwards [hF.isClosed_support.isOpen_compl.mem_nhds hx] with y hy
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective y
    exact (hF.apply_of_notMem a (mem_univ a) p hy).trans (SymmetricProductSpace.map_mk _ p).symm
  have h2 := h1.self_of_nhds
  rw [← h1.mfderiv_eq (I := 𝓘(ℝ, Fin D.d → ℂ)) (I' := 𝓘(ℝ, Fin D.d → ℂ)), ← h2]
  exact ⟨intertwines_pullbackPath (Φ a) _ s x v, intertwines_pullbackPath (Φ a) _ s x v⟩

end FurtherProofs.FloerNaturality

end
