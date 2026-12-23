/-
Sheets near the complete structure of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheory.FigureEightCurve.Family
import Canon.Lemmas.FurtherNotions.CuspShape

/-!
# The complete structure of the figure-eight knot is a regular point

On the elliptic curve of the figure-eight knot the square of the eigenvalue of the meridian has
non-zero differential at the point of the complete structure, so there are small sheets around it.

## Main results

* `FurtherNotions.FigureEightComplete.riemannSurface`: the curve is a Riemann surface.
* `FurtherNotions.FigureEightComplete.isGeometricCurve`: it is the geometric component.
* `FurtherNotions.FigureEightComplete.complete_mem_logRegularSet`: the logarithm is a coordinate.
* `FurtherNotions.FigureEightComplete.exists_determination_point`: a sheet around each of the two points
  over the complete structure on which `log ℓ dlog m²` has a primitive.
-/

noncomputable section

open Filter Set TopologicalRecursion ColoredJones FurtherTheory.FigureEightCurve
open FurtherNotions.DeterminationPotential
open scoped Topology Manifold OnePoint

namespace FurtherNotions.FigureEightComplete

/-- The curve of the figure-eight knot is a Riemann surface. -/
theorem riemannSurface : RiemannSurface Surface :=
  { toIsManifold := isManifold, toT2Space := inferInstance }

/-- The curve is the geometric component of the figure-eight knot. -/
theorem isGeometricCurve :
    Knot.IsGeometricCurve Knot.figureEight.toSphere meridianSq longitude complete where
  surface := riemannSurface
  compact := inferInstance
  connected := inferInstance
  meromorphic p := ⟨meromorphicNFAt_meridianSq p, meromorphicNFAt_longitude p⟩
  injOn := exists_finite_injOn
  aPolynomial := exists_aPolynomial
  nonconstant := eventually_meridianSq_ne
  deforms_faithful := exists_family

/-- On the curve of the figure-eight knot `u` is a coordinate at both points over `m² = 1`. -/
theorem point_mem_logRegularSet {w₀ : ℂ} (h₀ : w₀ ^ 2 = poly 1) :
    point (1, w₀) h₀ ∈ logRegularSet meridianSq := by
  set p : Surface := point (1, w₀) h₀ with hp
  have hfin : p ∈ piece false := OnePoint.coe_ne_infty _
  obtain ⟨hs, hw, hev⟩ := analyticAt_coords hfin
  set φ := chartAt ℂ p
  set s : ℂ → ℂ := fun z => (coords false (φ.symm z)).1
  set w : ℂ → ℂ := fun z => (coords false (φ.symm z)).2
  have hφ : φ.symm (φ p) = p := φ.left_inv (mem_chart_source ℂ p)
  have hc : coords false p = (1, w₀) := affine_point _ h₀
  have hs0 : s (φ p) = 1 := by simp only [s, hφ, hc]
  have hw0 : w (φ p) ^ 2 = -3 := by
    simp only [w, hφ, hc, h₀, poly]
    norm_num
  have hm : meridianSq ∘ φ.symm =ᶠ[𝓝 (φ p)] s := by
    filter_upwards [hev] with z hz
    obtain ⟨c, hc, e⟩ := exists_point (r := φ.symm z) hz
    show meridianSq (φ.symm z) = (affine (φ.symm z)).1
    rw [← e, affine_point, meridianSq_point]
  refine ⟨hs.congr hm.symm, by simp [hp, meridianSq_point], fun h0 => ?_⟩
  have hs' : HasDerivAt s 0 (φ p) := by
    rw [← h0, hm.deriv_eq]
    exact hs.differentiableAt.hasDerivAt
  have hw' : HasDerivAt w 0 (φ p) := by
    have h1 : HasDerivAt (fun z => w z ^ 2) (2 * w (φ p) * deriv w (φ p)) (φ p) := by
      simpa using hw.differentiableAt.hasDerivAt.fun_pow 2
    have h2 : HasDerivAt (fun z => w z ^ 2) 0 (φ p) := by
      have hp := (differentiable_poly (s (φ p))).hasDerivAt.comp _ hs'
      have h3 := hp.congr_of_eventuallyEq (f₁ := fun z => w z ^ 2) ?_
      · simpa using h3
      · filter_upwards [hev] with z hz
        exact affine_sq hz
    have h3 := h1.unique h2
    have h4 : w (φ p) ≠ 0 := fun h => by
      rw [h] at hw0
      norm_num at hw0
    rw [← (mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero h4)]
    exact hw.differentiableAt.hasDerivAt
  have hid : ∀ g : ℂ → ℂ, HasDerivAt g 0 (φ p) → ¬ g =ᶠ[𝓝 (φ p)] id := fun g hg he =>
    zero_ne_one ((hg.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id _))
  obtain ⟨k, hk, hcoord, -⟩ := chart_mem_atlas ℂ p
  have htar : ∀ᶠ z in 𝓝 (φ p), z ∈ φ.target :=
    φ.open_target.mem_nhds (mem_chart_target ℂ p)
  have hmap : ∀ z ∈ φ.target, φ (φ.symm z) = z := fun z hz => φ.right_inv hz
  cases k
  · rcases hcoord with h | h
    · refine hid s hs' ?_
      filter_upwards [htar] with z hz
      exact (h _ (φ.map_target hz)).symm.trans (hmap z hz)
    · refine hid w hw' ?_
      filter_upwards [htar] with z hz
      exact (h _ (φ.map_target hz)).symm.trans (hmap z hz)
  · have hglue : ∀ᶠ z in 𝓝 (φ p), coords true (φ.symm z) = ((s z)⁻¹, -w z / s z ^ 2) := by
      filter_upwards [htar, hev] with z hz hz'
      exact (coords_of_ne (by simp) hz' (hk (φ.map_target hz))).2
    rcases hcoord with h | h
    · refine hid (fun z => (s z)⁻¹) (by simpa [hs0] using hs'.fun_inv (by simp [hs0])) ?_
      filter_upwards [htar, hglue] with z hz hg
      exact (congrArg Prod.fst hg).symm.trans ((h _ (φ.map_target hz)).symm.trans (hmap z hz))
    · refine hid (fun z => -w z / s z ^ 2)
        (by simpa [hs0] using hw'.fun_neg.fun_div (hs'.fun_pow 2) (by simp [hs0])) ?_
      filter_upwards [htar, hglue] with z hz hg
      exact (congrArg Prod.snd hg).symm.trans ((h _ (φ.map_target hz)).symm.trans (hmap z hz))

/-- On the curve of the figure-eight knot `u` is a coordinate at the complete structure. -/
theorem complete_mem_logRegularSet : complete ∈ logRegularSet meridianSq :=
  point_mem_logRegularSet sq_sqrtNegThree

/-- Both points over `m² = 1` lie on sheets on which `log ℓ dlog m²` has a primitive `W`, with
`log ℓ = iπ` there. -/
theorem exists_determination_point {w₀ : ℂ} (h₀ : w₀ ^ 2 = poly 1) :
    ∃ (D : Determination meridianSq longitude) (W : Surface → ℂ), point (1, w₀) h₀ ∈ D.sheet ∧
      D.logL (point (1, w₀) h₀) = Real.pi * Complex.I ∧ W (point (1, w₀) h₀) = 0 ∧ ∀ q ∈ D.sheet,
        HasDerivAt (W ∘ (chartAt ℂ q).symm) (D.logL q * dlog meridianSq q) (chartAt ℂ q q) := by
  have hl : longitude (point (1, w₀) h₀) = -1 := by
    rw [longitude_point, longitudeValue, longitudePoly]
    norm_num
  have hl0 : longitude (point (1, w₀) h₀) ≠ 0 := by simp [hl]
  obtain ⟨D, W, -, h2, h3, h4, h5, h6⟩ := exists_determination (u := 0) (v := Real.pi * Complex.I)
    (point_mem_logRegularSet h₀) (CuspShape.analyticAt_longitude isGeometricCurve hl0) hl0
    (by rw [Complex.exp_zero, meridianSq_point]) (by rw [Complex.exp_pi_mul_I, hl]) univ_mem
  exact ⟨D, W, h3 ▸ (D.point_mem _ h2).1, h4, h5, h6⟩

end FurtherNotions.FigureEightComplete

end
