import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalIsometry
import Canon.Lemmas.FurtherTheory.StolzTeichner.PointSpinors
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal

/-!
# The identity theorem for harmonic spinors

A harmonic spinor on a super Euclidean surface over the point that is zero near one point of a
component is zero near the others.

## Main definitions

* `FurtherTheory.CSManifold.IsZeroNear`: a function is zero near a point.

## Main results

* `FurtherTheory.EuclideanFamily.isZeroNear_of_isPreconnected`: the identity theorem.
-/

open TopologicalSpace Set Filter Topology Complex
open scoped ComplexConjugate

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

/-- The function `a` is zero near the point `y`. -/
def CSManifold.IsZeroNear {M : CSManifold.{u}} {U : Opens M.space} (a : M.functions U)
    (y : M.space) : Prop :=
  ∃ (W : Opens M.space) (h : W ≤ U), y ∈ W ∧ M.restrict h a = 0

/-- If `∂f/∂z` vanishes, then the complex conjugate of `f` is holomorphic. -/
theorem differentiableAt_conj {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {w : ℂ} (hL : HasFDerivAt f L w)
    (h : L 1 - I * L I = 0) : DifferentiableAt ℂ (fun w => conj (f w)) w := by
  have hF := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp w hL
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨hF.differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun w => conj (f w)) w = _ from hF.fderiv]
  change conj (L I) = I • conj (L 1)
  rw [sub_eq_zero.1 h, map_mul, conj_I, smul_eq_mul, neg_mul, mul_neg, ← mul_assoc, I_mul_I,
    neg_one_mul, neg_neg]

variable {S M : CSManifold.{0}}

/-- Over a point the coordinate `z` of a chart identifies its domain with an open set of complex
numbers. -/
theorem PlaneChart.IsOpenEmbedding.exists_coordinate (hS : S.IsPoint) {p : Hom M S}
    {c : PlaneChart M} (hc : c.IsOpenEmbedding p) :
    ∃ ζ : c.domain → ℂ, Topology.IsOpenEmbedding ζ ∧
      ∀ y : c.domain, M.HasValue c.coords.z y (ζ y) := by
  obtain ⟨_⟩ := hS.2.2
  refine ⟨fun y => (c.position p y).2, (Homeomorph.uniqueProd S.space ℂ).isOpenEmbedding.comp
    hc.isOpenEmbedding_position, fun y => ?_⟩
  obtain ⟨w, hw⟩ := exists_hasValue y.2 c.coords.z
  change M.HasValue c.coords.z y (c.position p y).2
  rwa [c.position_eq y hw]

namespace EuclideanFamily

variable {Y : EuclideanFamily S} {U : Opens Y.total.space} {a : Y.total.functions U}

/-- Near each point the coefficient of a harmonic spinor is the complex conjugate of a holomorphic
function of `z`. -/
theorem exists_differentiableOn (ha : a ∈ harmonicSpinors Y U) {c : PlaneChart Y.total}
    (hc : c ∈ Y.atlas) {ζ : c.domain → ℂ} (hζ : IsOpenEmbedding ζ)
    (hz : ∀ y : c.domain, Y.total.HasValue c.coords.z y (ζ y)) {y : c.domain} (hy : y.1 ∈ U) :
    ∃ r > 0, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (ζ y) r) ∧
      ∀ w ∈ Metric.ball (ζ y) r, ∃ x : c.domain, ζ x = w ∧ x.1 ∈ U ∧
        HasCoefficient a c.coords.θ x.1 (conj (F w)) := by
  obtain ⟨f, hf⟩ := ha.2 c hc y.1 y.2 hy
  have h : ∀ᶠ w in 𝓝 (ζ y), ∃ x : c.domain, ζ x = w ∧ x.1 ∈ U ∧
      HasCoefficient a c.coords.θ x.1 (f w) ∧
        ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt f L w ∧ L 1 - I * L I = 0 := by
    rw [← hζ.map_nhds_eq, eventually_map]
    filter_upwards [continuous_subtype_val.continuousAt.eventually hf,
      continuous_subtype_val.continuousAt.eventually (U.2.mem_nhds hy)]
      with x ⟨w, L, hw, hw', hL, hL'⟩ hx
    obtain rfl := hw.unique x.2 (hz x)
    exact ⟨x, rfl, hx, hw', L, hL, dirac_eq_zero_iff_apply.1 hL'⟩
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨r, hr, fun w => conj (f w), fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨-, -, -, -, L, hL, hL'⟩ := h w hw
    exact (differentiableAt_conj hL hL').differentiableWithinAt
  · obtain ⟨x, hx, hxU, hxf, -⟩ := h w hw
    exact ⟨x, hx, hxU, by rwa [Complex.conj_conj]⟩

/-- If a harmonic spinor is zero near a point that is close to `y`, then it is zero near `y`. -/
theorem eventually_isZeroNear (hS : S.IsPoint) (ha : a ∈ harmonicSpinors Y U) {y : Y.total.space}
    (hy : y ∈ U) : ∀ᶠ y' in 𝓝 y, IsZeroNear a y' → IsZeroNear a y := by
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart y
  obtain ⟨ζ, hζ, hz⟩ := (Y.isOpenEmbedding c hc).exists_coordinate hS
  obtain ⟨r, hr, F, hF, h⟩ := exists_differentiableOn ha hc hζ hz (y := ⟨y, hyc⟩) hy
  let B : Opens Y.total.space := subImage ⟨ζ ⁻¹' Metric.ball (ζ ⟨y, hyc⟩) r,
    Metric.isOpen_ball.preimage hζ.continuous⟩
  have hB : ∀ x ∈ B, ∃ hx : x ∈ c.domain, ζ ⟨x, hx⟩ ∈ Metric.ball (ζ ⟨y, hyc⟩) r ∧ x ∈ U ∧
      HasCoefficient a c.coords.θ x (conj (F (ζ ⟨x, hx⟩))) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨x', e, hx', hx''⟩ := h (ζ x) hx
    obtain rfl := hζ.injective e
    exact ⟨x'.2, hx, hx', hx''⟩
  have hBc : B ≤ c.domain := fun x hx => (hB x hx).1
  have hBU : B ≤ U := fun x hx => (hB x hx).2.2.1
  have hyB : y ∈ B := ⟨⟨y, hyc⟩, Metric.mem_ball_self hr, rfl⟩
  filter_upwards [B.2.mem_nhds hyB] with y' hy' ⟨W, hW, hyW, h0⟩
  obtain ⟨hyc', hyr, -, -⟩ := hB y' hy'
  have key := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (hF.analyticOnNhd Metric.isOpen_ball) (convex_ball _ r).isPreconnected hyr (by
      rw [EventuallyEq, ← hζ.map_nhds_eq, eventually_map]
      filter_upwards [continuous_subtype_val.continuousAt.eventually (W.2.mem_nhds hyW),
        continuous_subtype_val.continuousAt.eventually (B.2.mem_nhds hy')] with x hxW hxB
      obtain ⟨hx, -, -, h₁⟩ := hB x hxB
      have h₂ := h₁.restrict hW hxW
      rw [h0] at h₂
      exact (map_eq_zero conj).1 (coefficient_unique hS hc h₂ (hasCoefficient_zero _ hxW x.2)))
  refine ⟨B, hBU, hyB, restrict_eq_zero hS hc hBc hBU fun x hx => ?_⟩
  obtain ⟨hxc, hxr, -, h₁⟩ := hB x hx
  rwa [key hxr, Pi.zero_apply, map_zero] at h₁

/-- The identity theorem: a harmonic spinor that is zero near one point of a connected set is zero
near the others. -/
theorem isZeroNear_of_isPreconnected (hS : S.IsPoint) (ha : a ∈ harmonicSpinors Y U)
    {K : Set Y.total.space} (hK : IsPreconnected K) (hKU : K ⊆ U) {y y' : Y.total.space}
    (hy : y ∈ K) (hy' : y' ∈ K) (h : IsZeroNear a y) : IsZeroNear a y' := by
  refine hK.induction₂' (fun x x' => IsZeroNear a x → IsZeroNear a x') (fun x hx => ?_)
    (fun _ _ _ _ _ _ h h' => h' ∘ h) hy hy' h
  refine nhdsWithin_le_nhds ((eventually_imp_distrib_left.2 ?_).and
    (eventually_isZeroNear hS ha (hKU hx)))
  rintro ⟨W, hW, hxW, h0⟩
  filter_upwards [W.2.mem_nhds hxW] with x' hx'
  exact ⟨W, hW, hx', h0⟩

end EuclideanFamily

end FurtherTheory

end
