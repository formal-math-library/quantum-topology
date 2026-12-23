/-
The product of a sphere, a circle and an interval, in charts.
-/
import Canon.Lemmas.FurtherTheory.Gauge.IntervalProductChart
import Canon.Lemmas.Links3.RicciFlow.SphereTimesCircle
import Canon.Lemmas.Schoenflies.Smooth.Sphere

/-!
# The product of a sphere, a circle and an interval

The four-manifold `S² × S¹ × [0, 1]` over the half-space. Its sphere and its circle are together
`ℝ³` without the origin, modulo a dilation. So at both ends it has charts in which a vector `x` of
`ℝ³` stands for the point `x/|x|` of the sphere and the angle `log |x|` or `-log |x|`.

## Main definitions

* `KapustinWitten.SphereCircle.Space`: the manifold.
* `KapustinWitten.SphereCircle.point`, `KapustinWitten.SphereCircle.phase`: the projections to the
  sphere and to the circle.
* `KapustinWitten.SphereCircle.IsStandardChart`: these charts.

## Main results

* `KapustinWitten.SphereCircle.exists_isStandardChart`: they cover the manifold.
-/

open Set Manifold
open FurtherTheory
open FurtherTheory.IntervalProduct (tangential height E3)
open Published3.RicciFlow (SphereTimesCircle DilationGroup puncturedSpace)
open Published3.RicciFlow.SphereTimesCircle (mk mk_eq_mk_iff chartAt_symm_eq)
open scoped Manifold ContDiff

noncomputable section

namespace KapustinWitten.SphereCircle

instance : Fact (1 < Real.exp (2 * Real.pi)) := ⟨Real.one_lt_exp_iff.2 Real.two_pi_pos⟩

/-- The product of a sphere and a circle: `ℝ³` without the origin, modulo the dilation by
`exp (2π)`. -/
abbrev Base : Type := SphereTimesCircle (Real.exp (2 * Real.pi))

instance : T2Space Base :=
  inferInstanceAs (T2Space (Quotient (MulAction.orbitRel (DilationGroup _) puncturedSpace)))

/-- A point of `ℝ³` over the given one. -/
def lift (x : Base) : E3 := chartAt E3 x x

/-- The lift is not the origin and lies over the given point. -/
theorem lift_spec (x : Base) : lift x ≠ 0 ∧ mk _ (lift x) = x := by
  have h := chartAt_symm_eq x ((chartAt E3 x).map_source (mem_chart_source E3 x))
  exact ⟨h.1, h.2.symm.trans ((chartAt E3 x).left_inv (mem_chart_source E3 x))⟩

/-- The point of the unit sphere. -/
def basePoint (x : Base) : E3 := ‖lift x‖⁻¹ • lift x

/-- The point of the unit circle. -/
def basePhase (x : Base) : ℂ := Complex.exp (Real.log ‖lift x‖ * Complex.I)

/-- Both are given by any lift. -/
theorem base_mk {y : E3} (hy : y ≠ 0) : basePoint (mk _ y) = ‖y‖⁻¹ • y ∧
    basePhase (mk _ y) = Complex.exp (Real.log ‖y‖ * Complex.I) := by
  obtain ⟨k, hk⟩ := (mk_eq_mk_iff hy (lift_spec (mk _ y)).1).1 (lift_spec (mk _ y)).2.symm
  have h0 : 0 < Real.exp (2 * Real.pi) ^ k := zpow_pos (Real.exp_pos _) k
  have h1 : ‖lift (mk _ y)‖ = Real.exp (2 * Real.pi) ^ k * ‖y‖ := by
    rw [hk, norm_smul, Real.norm_of_nonneg h0.le]
  constructor
  · rw [basePoint, h1, hk, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
  · rw [basePhase, h1, Real.log_mul h0.ne' (norm_ne_zero_iff.2 hy), Real.log_zpow, Real.log_exp]
    push_cast
    rw [add_mul, Complex.exp_add, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- A function on the product of a sphere and a circle is smooth if it is smooth on `ℝ³` without
the origin. -/
theorem contMDiff_of_mk {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Base → V}
    {F : E3 → V} (hF : ∀ y, y ≠ 0 → ContDiffAt ℝ ∞ F y) (h : ∀ y, y ≠ 0 → f (mk _ y) = F y) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f := fun x => by
  have hx := (chartAt E3 x).map_source (mem_chart_source E3 x)
  refine ((hF _ (chartAt_symm_eq x hx).1).contMDiffAt.comp x
    (contMDiffOn_chart.contMDiffAt (chart_source_mem_nhds E3 x))).congr_of_eventuallyEq ?_
  filter_upwards [chart_source_mem_nhds E3 x] with w hw
  have hw' := chartAt_symm_eq x ((chartAt E3 x).map_source hw)
  rw [Function.comp_apply, ← h _ hw'.1, ← hw'.2, (chartAt E3 x).left_inv hw]

/-- **The product of a sphere, a circle and the interval** `[0, 1]`. -/
abbrev Space : Type := IntervalProduct.Space Base

/-- The projection to the unit sphere. -/
def point (q : Space) : E3 := basePoint (IntervalProduct.proj q)

/-- The projection to the unit circle. -/
def phase (q : Space) : ℂ := basePhase (IntervalProduct.proj q)

/-- The projection to the sphere is smooth. -/
theorem contMDiff_point : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E3) ∞ point :=
  (contMDiff_of_mk (F := fun y => ‖y‖⁻¹ • y) (fun _ hy => ((contDiffAt_norm ℝ hy).inv
    (norm_ne_zero_iff.2 hy)).smul contDiffAt_id) fun _ hy => (base_mk hy).1).comp
      IntervalProduct.contMDiff_proj

/-- The projection to the circle is smooth. -/
theorem contMDiff_phase : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ phase :=
  (contMDiff_of_mk (F := fun y => Complex.exp (Real.log ‖y‖ * Complex.I)) (fun _ hy =>
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((contDiffAt_norm ℝ hy).log
      (norm_ne_zero_iff.2 hy))).mul contDiffAt_const).cexp) fun _ hy => (base_mk hy).2).comp
        IntervalProduct.contMDiff_proj

/-- A chart in which the tangential coordinates `x` stand for the point `x/|x|` of the sphere and
the angle `s log |x|`, for a sign `s`; the normal coordinate is the parameter `t` of the interval
if `s = 1`, and `1 - t` if `s = -1`. -/
structure IsStandardChart (s : ℝ) (φ : OpenPartialHomeomorph Space (EuclideanHalfSpace 4)) :
    Prop where
  /-- The chart is smooth. -/
  mem : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Space
  /-- The number `s` is a sign. -/
  sign : s = 1 ∨ s = -1
  /-- The tangential coordinates do not vanish. -/
  ne_zero : ∀ z ∈ domain φ, tangential z ≠ 0
  /-- The chart does not reach the other end. -/
  lt_one : ∀ z ∈ domain φ, z 3 < 1
  /-- The point of the sphere. -/
  point_param : ∀ z ∈ domain φ, point (param φ z) = ‖tangential z‖⁻¹ • tangential z
  /-- The point of the circle. -/
  phase_param : ∀ z ∈ domain φ,
    phase (param φ z) = Complex.exp (s * Real.log ‖tangential z‖ * Complex.I)
  /-- The parameter of the interval. -/
  height_param : ∀ z ∈ domain φ, height (param φ z) = if s = 1 then z 3 else 1 - z 3

/-- Such charts come from charts of the two factors. -/
theorem isStandardChart_prodChart {s : ℝ} (hs : s = 1 ∨ s = -1) {c : OpenPartialHomeomorph Base E3}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Base) (hcs : ∀ x ∈ c.source, c x ≠ 0 ∧
      basePoint x = ‖c x‖⁻¹ • c x ∧ basePhase x = Complex.exp (s * Real.log ‖c x‖ * Complex.I))
    {d : OpenPartialHomeomorph (Icc (0 : ℝ) 1) (EuclideanHalfSpace 1)}
    (hd : d ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ (Icc (0 : ℝ) 1)) (hds : ∀ t ∈ d.source,
      (d t).val 0 < 1 ∧ (t : ℝ) = if s = 1 then (d t).val 0 else 1 - (d t).val 0) :
    IsStandardChart s (IntervalProduct.prodChart c d) := by
  have h (z : Coord) (hz : z ∈ domain (IntervalProduct.prodChart c d)) := by
    have h1 := IntervalProduct.coords_prodChart (c := c) (d := d)
      (param (IntervalProduct.prodChart c d) z)
    rw [coords_param hz] at h1
    exact h1
  have hm (z : Coord) (hz : z ∈ domain (IntervalProduct.prodChart c d)) :=
    IntervalProduct.mem_source_prodChart.1 (param_mem_source hz)
  exact {
    mem := IntervalProduct.prodChart_mem hc hd
    sign := hs
    ne_zero z hz := (h z hz).1 ▸ (hcs _ (hm z hz).1).1
    lt_one z hz := (h z hz).2 ▸ (hds _ (hm z hz).2).1
    point_param z hz := by
      rw [(h z hz).1]
      exact (hcs _ (hm z hz).1).2.1
    phase_param z hz := by
      rw [(h z hz).1]
      exact (hcs _ (hm z hz).1).2.2
    height_param z hz := by
      rw [(h z hz).2]
      exact (hds _ (hm z hz).2).2 }

/-- **Every point lies in such a chart.** At the end `t = 1` the sphere and the circle are read in
a chart after the inversion `x ↦ x/|x|²`. -/
theorem exists_isStandardChart (q : Space) : ∃ s φ, q ∈ φ.source ∧ IsStandardChart s φ := by
  obtain ⟨c, hqc, hc, hc0⟩ : ∃ c : OpenPartialHomeomorph Base E3,
      IntervalProduct.proj q ∈ c.source ∧ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Base ∧
        ∀ w ∈ c.source, c w ≠ 0 ∧ basePoint w = ‖c w‖⁻¹ • c w ∧
          basePhase w = Complex.exp (Real.log ‖c w‖ * Complex.I) := by
    refine ⟨chartAt E3 _, mem_chart_source E3 _, IsManifold.chart_mem_maximalAtlas _,
      fun w hw => ?_⟩
    have h := chartAt_symm_eq _ ((chartAt E3 _).map_source hw)
    rw [(chartAt E3 _).left_inv hw] at h
    have h' := base_mk h.1
    rw [← h.2] at h'
    exact ⟨h.1, h'⟩
  have hd : chartAt (EuclideanHalfSpace 1) (IntervalProduct.toProd q).2 ∈
      IsManifold.maximalAtlas (𝓡∂ 1) ∞ (Icc (0 : ℝ) 1) := IsManifold.chart_mem_maximalAtlas _
  by_cases hq : height q < 1
  · rw [Icc_chartedSpaceChartAt_of_le_top hq] at hd
    refine ⟨1, IntervalProduct.prodChart c (IccLeftChart 0 1),
      IntervalProduct.mem_source_prodChart.2 ⟨hqc, hq⟩, isStandardChart_prodChart (Or.inl rfl) hc
        (fun w hw => by simpa using hc0 w hw) hd fun t ht => ?_⟩
    have ht' : (t : ℝ) < 1 := ht
    rw [if_pos rfl, IccLeftChart_apply]
    simpa using ht'
  · rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.1 hq)] at hd
    let ι := Schoenflies.inversionChart (0 : E3)
    have hι : ContMDiffOn (𝓡 3) (𝓡 3) ∞ ι {0}ᶜ := fun y hy =>
      (Schoenflies.contDiffAt_unitInversion hy).contMDiffAt.contMDiffWithinAt
    have hι' (y : E3) : ι y = (‖y‖⁻¹ ^ 2) • y := by
      refine (Schoenflies.unitInversion_eq_inversion 0 y).trans ?_
      simp [EuclideanGeometry.inversion]
    have hcι : c.trans ι ∈ IsManifold.maximalAtlas (𝓡 3) ∞ Base := by
      rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hc ⊢
      exact ⟨hι.comp (hc.1.mono fun w hw => hw.1) fun w hw => hw.2,
        hc.2.comp (hι.mono fun y hy => hy.1) fun y hy => hy.2⟩
    refine ⟨-1, IntervalProduct.prodChart (c.trans ι) (IccRightChart 0 1),
      IntervalProduct.mem_source_prodChart.2 ⟨⟨hqc, (hc0 _ hqc).1⟩,
        zero_lt_one.trans_le (not_lt.1 hq)⟩,
      isStandardChart_prodChart (Or.inr rfl) hcι (fun w hw => ?_) hd fun t ht => ?_⟩
    · have h := hc0 w hw.1
      have hn := norm_ne_zero_iff.2 h.1
      have h2 : ‖ι (c w)‖ = ‖c w‖⁻¹ := by
        rw [hι', norm_smul, norm_pow, norm_inv, norm_norm]
        field_simp
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, h2]
      refine ⟨Schoenflies.unitInversion_zero_ne h.1, h.2.1.trans ?_, h.2.2.trans ?_⟩
      · rw [hι', smul_smul]
        congr 1
        field_simp
      · rw [Real.log_inv]
        push_cast
        rw [neg_mul_neg, one_mul]
    · have ht' : 0 < (t : ℝ) := ht
      rw [if_neg (by norm_num), IccRightChart_apply]
      simpa using ht'

end KapustinWitten.SphereCircle

end
