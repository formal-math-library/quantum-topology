import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Canon.Published2.HolomorphicStrip

/-!
# Holomorphic strips on the open strip

The proofs about injective points use maps of the open strip `(0, 1) × ℝ` that solve the equation
`∂f/∂s + J_s ∂f/∂t = 0` in every chart and tend to `x` and `y` at the two ends.  These are the
official holomorphic strips from `x` to `y` on the open strip, for a path `J` of almost complex
structures; the two boundary conditions are empty there.

## Main results

* `isOpenStripSolution_iff`: the two notions agree for every path of almost complex structures.
-/

open Set Filter FloerAnalysis HeegaardFloer Published2.HolomorphicStrip
open HeegaardFloer.PathCoefficients (coefficients)
open scoped Manifold ContDiff Topology

namespace Published2.Links.HolomorphicStrip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ℝ → ∀ q : X, TangentSpace 𝓘(ℝ, E) q →L[ℝ] TangentSpace 𝓘(ℝ, E) q} {f : ℝ × ℝ → X}

/-- In a chart the left side of the equation is the image of the left side in the manifold under the
derivative of the chart. -/
theorem chart_equation {p : ℝ × ℝ} (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p) {x₀ : X}
    (hx : f p ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) p (1, 0) +
        coefficients J x₀ (p.1, extChartAt 𝓘(ℝ, E) x₀ (f p))
          (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) p (0, 1)) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (f p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p ((1, 0) : ℝ × ℝ) +
          J p.1 (f p) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p ((0, 1) : ℝ × ℝ))) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (f p) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source 𝓘(ℝ, E)])
  have h1 (w : ℝ × ℝ) : fderiv ℝ (fun q => extChartAt 𝓘(ℝ, E) x₀ (f q)) p w =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (f p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p w) := by
    rw [← mfderiv_eq_fderiv, ← Function.comp_def (extChartAt 𝓘(ℝ, E) x₀) f, mfderiv_comp p hc hf]
    rfl
  have h2 (v : TangentSpace 𝓘(ℝ, E) (f p)) :
      coefficients J x₀ (p.1, extChartAt 𝓘(ℝ, E) x₀ (f p))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (f p) v) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (f p) (J p.1 (f p) v) := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, E)) hx
    rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at h
    have key (y : E) (z : X) (hz : (extChartAt 𝓘(ℝ, E) x₀).symm y = z) (w : E) :
        coefficients J x₀ (p.1, y) w = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) z
          (J p.1 z (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm y w)) := by
      subst hz
      rfl
    exact (key _ _ ((extChartAt 𝓘(ℝ, E) x₀).left_inv hx) _).trans
      (congrArg (fun u => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (f p) (J p.1 (f p) u))
        (ContinuousLinearMap.ext_iff.1 h v))
  rw [h1, h1]
  exact (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (f p)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f p ((1, 0) : ℝ × ℝ)) + ·) (h2 _)).trans (map_add _ _ _).symm

/-- A map of the open strip solves the equation of the proofs and tends to `x` and `y` exactly when
`J` is a smooth path of almost complex structures and the map is an official holomorphic strip from
`x` to `y` on the open strip, whatever the two boundary conditions are. -/
theorem isOpenStripSolution_iff (Tα Tβ : Set X) (x y : X) :
    IsOpenStripSolution J f x y ↔
      IsAlmostComplexPath 𝓘(ℝ, E) J ∧ IsStripBetween 𝓘(ℝ, E) J Tα Tβ x y openStrip f := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hbot (W : Set X) : (∃ R : ℝ, ∀ p ∈ openStrip, R ≤ -p.2 → f p ∈ W) ↔
      ∀ᶠ p in comap Prod.snd atBot ⊓ 𝓟 openStrip, f p ∈ W := by
    rw [eventually_inf_principal, eventually_comap, eventually_atBot]
    exact ⟨fun ⟨R, h⟩ => ⟨-R, fun t ht p hp hq => h p hq (by rw [hp]; linarith)⟩,
      fun ⟨R, h⟩ => ⟨-R, fun p hp hR => h p.2 (by linarith) p rfl hp⟩⟩
  have htop (W : Set X) : (∃ R : ℝ, ∀ p ∈ openStrip, R ≤ p.2 → f p ∈ W) ↔
      ∀ᶠ p in comap Prod.snd atTop ⊓ 𝓟 openStrip, f p ∈ W := by
    rw [eventually_inf_principal, eventually_comap, eventually_atTop]
    exact ⟨fun ⟨R, h⟩ => ⟨R, fun t ht p hp hq => h p hq (by rwa [hp])⟩,
      fun ⟨R, h⟩ => ⟨R, fun p hp hR => h p.2 hR p rfl hp⟩⟩
  constructor
  · rintro ⟨hJ, hs, he, hb, ht⟩
    refine ⟨hJ, ⟨isOpen_openStrip.uniqueDiffOn, hs, fun p hp => ⟨?_, ?_, ?_⟩⟩,
      fun W hW => (hbot W).1 (hb W hW), fun W hW => (htop W).1 (ht W hW)⟩
    · have hf := (hs.contMDiffAt (isOpen_openStrip.mem_nhds hp)).mdifferentiableAt (by simp)
      have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (f p)
      rw [mfderivWithin_of_isOpen isOpen_openStrip hp]
      refine (isInvertible_mfderiv_extChartAt hx).injective ((chart_equation hf hx).symm.trans ?_)
      exact (he _ p hp hx).trans (map_zero _).symm
    · exact fun h => absurd h hp.1.2.ne
    · exact fun h => absurd h hp.1.1.ne'
  · rintro ⟨hJ, ⟨-, hs, he⟩, hb, ht⟩
    refine ⟨hJ, hs, fun x₀ p hp hx => ?_, fun W hW => (hbot W).2 (hb hW),
      fun W hW => (htop W).2 (ht hW)⟩
    have hf := (hs.contMDiffAt (isOpen_openStrip.mem_nhds hp)).mdifferentiableAt (by simp)
    have h := (he p hp).1
    rw [mfderivWithin_of_isOpen isOpen_openStrip hp] at h
    exact (chart_equation hf hx).trans ((congrArg _ h).trans (map_zero _))

end Published2.Links.HolomorphicStrip
