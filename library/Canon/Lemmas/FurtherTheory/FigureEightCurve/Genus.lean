/-
The elliptic curve of the figure-eight knot has genus one.
-/
import Canon.Lemmas.FurtherTheory.FigureEightCurve.Charts
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CanonicalDegree
import Canon.Lemmas.StableMappingClass.Moduli.HolomorphicGenus.Dimension

/-!
# The genus of the elliptic curve of the figure-eight knot

The form `dx / w` has neither zeros nor poles, so the genus is one.

## Main results

* `FurtherTheory.FigureEightCurve.analyticAt_form`: the form has neither zeros nor poles.
* `FurtherTheory.FigureEightCurve.genus_eq_one`: the genus is one.
-/

noncomputable section

open Set Topology Filter StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

namespace FurtherTheory.FigureEightCurve

instance : RiemannSurface Surface := { isManifold, (inferInstance : T2Space Surface) with }

/-- The coordinates of a piece satisfy the equation of the curve. -/
theorem coords_sq {k : Bool} {r : Surface} (h : r ∈ piece k) :
    (coords k r).2 ^ 2 = poly (coords k r).1 := by
  obtain ⟨c, hc, e⟩ := exists_point (r := pieceMap k r) h
  simp only [coords, ← e, affine_point]
  exact hc

/-- In the chart at a point one of the coordinates of a piece has a derivative other than zero. -/
theorem deriv_coords_ne_zero {k : Bool} {r : Surface} (h : r ∈ piece k) :
    deriv (fun z => (coords k ((chartAt ℂ r).symm z)).1) (chartAt ℂ r r) ≠ 0 ∨
      deriv (fun z => (coords k ((chartAt ℂ r).symm z)).2) (chartAt ℂ r r) ≠ 0 := by
  by_contra! h0
  obtain ⟨hs, hw, -⟩ := analyticAt_coords h
  have hs' := h0.1 ▸ hs.differentiableAt.hasDerivAt
  have hw' := h0.2 ▸ hw.differentiableAt.hasDerivAt
  obtain ⟨k', hsub, hc, -⟩ := chart_mem_atlas ℂ r
  have hk' : HasDerivAt (fun z => (coords k' ((chartAt ℂ r).symm z)).1) 0 (chartAt ℂ r r) ∧
      HasDerivAt (fun z => (coords k' ((chartAt ℂ r).symm z)).2) 0 (chartAt ℂ r r) := by
    by_cases hk : k = k'
    · exact hk ▸ ⟨hs', hw'⟩
    · have hne : (coords k ((chartAt ℂ r).symm (chartAt ℂ r r))).1 ≠ 0 := by
        rw [(chartAt ℂ r).left_inv (mem_chart_source ℂ r)]
        exact (coords_of_ne hk h (hsub (mem_chart_source ℂ r))).1
      have hev : ∀ᶠ z in 𝓝 (chartAt ℂ r r), coords k' ((chartAt ℂ r).symm z) =
          glue (coords k ((chartAt ℂ r).symm z)) := by
        filter_upwards [(analyticAt_coords h).2.2,
          (chartAt ℂ r).open_target.mem_nhds (mem_chart_target ℂ r)] with z hz hz'
        exact (coords_of_ne hk hz (hsub ((chartAt ℂ r).map_target hz'))).2
      refine ⟨((hs'.fun_inv hne).congr_deriv (by simp)).congr_of_eventuallyEq
          (hev.mono fun z hz => congrArg Prod.fst hz),
        ((hw'.fun_neg.fun_div (hs'.fun_pow 2) (pow_ne_zero 2 hne)).congr_deriv
          (by simp)).congr_of_eventuallyEq (hev.mono fun z hz => congrArg Prod.snd hz)⟩
  have hid : ∀ f : ℂ → ℂ, HasDerivAt f 0 (chartAt ℂ r r) →
      ¬ ∀ᶠ z in 𝓝 (chartAt ℂ r r), f z = z := fun f hf h1 =>
    zero_ne_one (hf.unique ((hasDerivAt_id _).congr_of_eventuallyEq h1))
  have ht : ∀ᶠ z in 𝓝 (chartAt ℂ r r), z ∈ (chartAt ℂ r).target :=
    (chartAt ℂ r).open_target.mem_nhds (mem_chart_target ℂ r)
  rcases hc with hc | hc
  · refine hid _ hk'.1 (ht.mono fun z hz => ?_)
    rw [← hc _ ((chartAt ℂ r).map_target hz), (chartAt ℂ r).right_inv hz]
  · refine hid _ hk'.2 (ht.mono fun z hz => ?_)
    rw [← hc _ ((chartAt ℂ r).map_target hz), (chartAt ℂ r).right_inv hz]

/-- Functions that satisfy the equation of the curve and have no common zero of their derivatives:
where the second one is not zero the first is a coordinate, at its zeros it is one itself and the
derivative of the first has a simple zero. -/
theorem deriv_of_sq_eq_poly {s w : ℂ → ℂ} {a : ℂ} (hs : AnalyticAt ℂ s a) (hw : AnalyticAt ℂ w a)
    (h : ∀ᶠ z in 𝓝 a, w z ^ 2 = poly (s z)) (h0 : deriv s a ≠ 0 ∨ deriv w a ≠ 0) :
    (w a ≠ 0 → deriv s a ≠ 0) ∧
      (w a = 0 → deriv w a ≠ 0 ∧ deriv s a = 0 ∧ deriv (deriv s) a ≠ 0) := by
  have h1 : ∀ᶠ z in 𝓝 a, 2 * w z * deriv w z = deriv poly (s z) * deriv s z := by
    filter_upwards [h.eventually_nhds, hs.eventually_analyticAt, hw.eventually_analyticAt]
      with z hz hsz hwz
    have e1 := hwz.differentiableAt.hasDerivAt.fun_pow 2
    have e2 := (differentiable_poly (s z)).hasDerivAt.comp z hsz.differentiableAt.hasDerivAt
    simpa using e1.unique (e2.congr_of_eventuallyEq hz)
  have h2 := h1.self_of_nhds
  refine ⟨fun hwa hsa => ?_, fun hwa => ?_⟩
  · rw [hsa, mul_zero] at h2
    exact (h0.resolve_left (not_not.2 hsa)) ((mul_eq_zero.1 h2).resolve_left
      (mul_ne_zero two_ne_zero hwa))
  · have hp : deriv poly (s a) ≠ 0 := deriv_poly_ne_zero (by
      rw [← h.self_of_nhds, hwa, zero_pow two_ne_zero])
    rw [hwa, mul_zero, zero_mul, eq_comm, mul_eq_zero] at h2
    have hsa := h2.resolve_left hp
    have hwa' := h0.resolve_left (not_not.2 hsa)
    refine ⟨hwa', hsa, fun hsa' => ?_⟩
    have e1 := (hw.differentiableAt.hasDerivAt.const_mul 2).fun_mul
      hw.deriv.differentiableAt.hasDerivAt
    have e2 := ((differentiable_poly.analyticAt (s a)).deriv.differentiableAt.hasDerivAt.comp a
      hs.differentiableAt.hasDerivAt).mul hs.deriv.differentiableAt.hasDerivAt
    have e3 := e1.unique (e2.congr_of_eventuallyEq h1)
    simp [hsa, hsa', hwa, hwa'] at e3

/-- On the second piece the square of the eigenvalue of the meridian is the inverse of the first
coordinate, and where this is not zero the coordinates of the first piece are glued to it. -/
theorem meridianSq_of_mem_true {r : Surface} (h : r ∈ piece true) :
    meridianSq r = (coords true r).1⁻¹ ∧
      ((coords true r).1 ≠ 0 → coords false r = glue (coords true r)) := by
  obtain ⟨c, hc, e⟩ := exists_point (r := flip r) h
  obtain rfl : flip (point c hc) = r := by rw [e, flip_flip]
  rw [show coords true (flip (point c hc)) = c by
    rw [coords, pieceMap, cond_true, flip_flip, affine_point]]
  by_cases h0 : c.1 = 0
  · rw [meridianSq, proj_flip, proj_point, h0, sphereInv_zero, inv_zero]
    exact ⟨rfl, fun h => absurd rfl h⟩
  · rw [flip_point h0]
    exact ⟨rfl, fun _ => affine_point _ (sq_glue h0 hc)⟩

/-- On the first piece it is the first coordinate. -/
theorem meridianSq_of_mem_false {r : Surface} (h : r ∈ piece false) :
    meridianSq r = (coords false r).1 := by
  obtain ⟨c, hc, rfl⟩ := exists_point h
  exact congrArg Prod.fst (affine_point c hc).symm

/-- The quotient of `dx` by `w` in the charts, where it is defined: where `w` is zero or infinite
its value is zero. -/
def quotient (e : atlas ℂ Surface) (z : ℂ) : ℂ :=
  deriv (meridianSq ∘ e.1.symm) z / (coords false (e.1.symm z)).2

/-- In the coordinates `(s, w)` of each piece the quotient is `ds / w` near each point, though not
always at it. -/
theorem quotient_eq {k : Bool} {r : Surface} (h : r ∈ piece k) :
    quotient (chartMem r) =ᶠ[𝓝[≠] (chartAt ℂ r r)] fun z =>
      deriv (fun z => (coords k ((chartAt ℂ r).symm z)).1) z /
        (coords k ((chartAt ℂ r).symm z)).2 := by
  obtain ⟨hs, hw, h3⟩ := analyticAt_coords h
  cases k
  · refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [h3.eventually_nhds] with z hz
    exact congrArg (· / _) (EventuallyEq.deriv_eq (hz.mono fun y hy => meridianSq_of_mem_false hy))
  · have hsq : ∀ᶠ z in 𝓝 (chartAt ℂ r r), (coords true ((chartAt ℂ r).symm z)).2 ^ 2 =
        poly (coords true ((chartAt ℂ r).symm z)).1 := h3.mono fun z hz => coords_sq hz
    have hne : ∀ᶠ z in 𝓝[≠] (chartAt ℂ r r), (coords true ((chartAt ℂ r).symm z)).1 ≠ 0 := by
      by_cases h0 : (coords true ((chartAt ℂ r).symm (chartAt ℂ r r))).1 = 0
      · refine hs.differentiableAt.hasDerivAt.eventually_ne
          ((deriv_of_sq_eq_poly hs hw hsq (deriv_coords_ne_zero h)).1 fun h1 => ?_)
        have h4 := hsq.self_of_nhds
        rw [h0, h1] at h4
        norm_num [poly] at h4
      · exact mem_nhdsWithin_of_mem_nhds (hs.continuousAt.eventually_ne h0)
    filter_upwards [hne, mem_nhdsWithin_of_mem_nhds h3.eventually_nhds,
      mem_nhdsWithin_of_mem_nhds hs.eventually_analyticAt] with z hz h3z hsz
    have h1 : HasDerivAt (meridianSq ∘ (chartAt ℂ r).symm) _ z :=
      (hsz.differentiableAt.hasDerivAt.fun_inv hz).congr_of_eventuallyEq
        (h3z.mono fun y hy => (meridianSq_of_mem_true hy).1)
    rw [quotient, h1.deriv, (meridianSq_of_mem_true h3z.self_of_nhds).2 hz, glue,
      div_div_div_cancel_right₀ (pow_ne_zero 2 hz), neg_div_neg_eq]

/-- Each point lies in a piece. -/
theorem exists_mem_piece (r : Surface) : ∃ k, r ∈ piece k :=
  (finite_or_finite_flip r).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩

/-- The quotient has order zero everywhere. -/
theorem formOrder_quotient (r : Surface) :
    MeromorphicAt (quotient (chartMem r)) (chartAt ℂ r r) ∧ formOrder quotient r = 0 := by
  obtain ⟨k, h⟩ := exists_mem_piece r
  obtain ⟨hs, hw, h3⟩ := analyticAt_coords h
  obtain ⟨h1, h2⟩ := deriv_of_sq_eq_poly hs hw (h3.mono fun z hz => coords_sq hz)
    (deriv_coords_ne_zero h)
  refine ⟨(hs.deriv.meromorphicAt.fun_div hw.meromorphicAt).congr (quotient_eq h).symm, ?_⟩
  rw [formOrder, meromorphicOrderAt_congr (quotient_eq h),
    fun_meromorphicOrderAt_div hs.deriv.meromorphicAt hw.meromorphicAt,
    hs.deriv.meromorphicOrderAt_eq, hw.meromorphicOrderAt_eq]
  by_cases hwr : (coords k ((chartAt ℂ r).symm (chartAt ℂ r r))).2 = 0
  · obtain ⟨hw', hs', hs''⟩ := h2 hwr
    rw [hs.deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hs' hs'',
      hw.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hwr hw']
    rfl
  · rw [hs.deriv.analyticOrderAt_eq_zero.2 (h1 hwr), hw.analyticOrderAt_eq_zero.2 hwr]
    rfl

/-- The quotient is a meromorphic family. -/
theorem isMeromorphicFamily_quotient : IsMeromorphicFamily quotient := by
  refine ⟨fun r => (formOrder_quotient r).1, fun e e' z hz => ?_⟩
  have h1 := (isMeromorphicFamily_deriv fun r _ =>
    (meromorphicNFAt_meridianSq r).meromorphicAt).transform e e' z hz
  rw [quotient, quotient, symm_transition e e' hz, h1]
  ring

/-- The quotient has order zero at every point of every chart. -/
theorem order_quotient (e : atlas ℂ Surface) {z : ℂ} (hz : z ∈ e.1.target) :
    MeromorphicAt (quotient e) z ∧ meromorphicOrderAt (quotient e) z = 0 := by
  set r := e.1.symm z with hr
  set w := e.1.symm.trans (chartMem r).1 with hw
  have hzw : z ∈ w.source := by simp [hw, hz, ← hr]
  have hwz : w z = chartAt ℂ r r := by simp [hw, ← hr]
  have hwa : AnalyticAt ℂ w z :=
    (differentiableOn_transition (chartMem r) e).analyticAt (w.open_source.mem_nhds hzw)
  have hd : deriv w z ≠ 0 := deriv_transition_ne_zero (chartMem r) e hzw
  have hev : quotient e =ᶠ[𝓝[≠] z] (quotient (chartMem r) ∘ w) * deriv w := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (w.open_source.mem_nhds hzw)] with y hy
    exact isMeromorphicFamily_quotient.transform (chartMem r) e y hy
  obtain ⟨h1, h2⟩ := formOrder_quotient r
  have hm : MeromorphicAt (quotient (chartMem r) ∘ w) z :=
    MeromorphicAt.comp_analyticAt (by rw [hwz]; exact h1) hwa
  refine ⟨(hm.mul hwa.deriv.meromorphicAt).congr hev.symm, ?_⟩
  rw [meromorphicOrderAt_congr hev, meromorphicOrderAt_mul hm hwa.deriv.meromorphicAt,
    meromorphicOrderAt_comp_of_deriv_ne_zero hwa hd, hwz, ← formOrder, h2,
    hwa.deriv.meromorphicOrderAt_eq, hwa.deriv.analyticOrderAt_eq_zero.2 hd]
  rfl

/-- The coefficients of the form `dx / w`: the quotient of `dx` by `w`, continued to the points
where `w` is zero or infinite. -/
def form (e : atlas ℂ Surface) : ℂ → ℂ := toMeromorphicNFOn (quotient e) e.1.target

/-- Near each point of a chart, though not always at it, the form is the quotient. -/
theorem form_eq (e : atlas ℂ Surface) {z : ℂ} (hz : z ∈ e.1.target) :
    form e =ᶠ[𝓝[≠] z] quotient e :=
  MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (fun _ hy => (order_quotient e hy).1) hz

/-- The form has neither zeros nor poles. -/
theorem analyticAt_form (e : atlas ℂ Surface) {z : ℂ} (hz : z ∈ e.1.target) :
    AnalyticAt ℂ (form e) z ∧ form e z ≠ 0 := by
  have h := meromorphicNFOn_toMeromorphicNFOn (quotient e) e.1.target hz
  have h0 : meromorphicOrderAt (form e) z = 0 :=
    (meromorphicOrderAt_congr (form_eq e hz)).trans (order_quotient e hz).2
  exact ⟨h.meromorphicOrderAt_nonneg_iff_analyticAt.1 h0.ge, h.meromorphicOrderAt_eq_zero_iff.1 h0⟩

/-- The coefficients transform as those of a form. -/
theorem isMeromorphicFamily_form : IsMeromorphicFamily form := by
  refine ⟨fun r => (analyticAt_form _ (mem_chart_target ℂ r)).1.meromorphicAt, fun e e' z hz => ?_⟩
  set w := e'.1.symm.trans e.1 with hw
  have hz' : z ∈ e'.1.target := hz.1
  have hwz : w z ∈ e.1.target := w.map_source hz |>.1
  have hwa : AnalyticAt ℂ w z :=
    (differentiableOn_transition e e').analyticAt (w.open_source.mem_nhds hz)
  have ht : Tendsto w (𝓝[≠] z) (𝓝[≠] (w z)) :=
    hwa.differentiableAt.hasDerivAt.tendsto_nhdsNE (deriv_transition_ne_zero e e' hz)
  refine (((analyticAt_form e' hz').1.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (((analyticAt_form e hwz).1.comp hwa).mul hwa.deriv).continuousAt).1 ?_).eq_of_nhds
  filter_upwards [form_eq e' hz', ht.eventually (form_eq e hwz),
    mem_nhdsWithin_of_mem_nhds (w.open_source.mem_nhds hz)] with y h1 h2 hy
  rw [h1, Pi.mul_apply, Function.comp_apply, h2]
  exact isMeromorphicFamily_quotient.transform e e' y hy

/-- The elliptic curve has genus one. -/
theorem genus_eq_one : _root_.Surface.genus Surface = 1 := by
  have h0 : ∀ r, formOrder form r = 0 := fun r => by
    obtain ⟨h1, h2⟩ := analyticAt_form (chartMem r) (mem_chart_target ℂ r)
    rw [formOrder, h1.meromorphicOrderAt_eq, h1.analyticOrderAt_eq_zero.2 h2]
    rfl
  have h := finsum_formOrder_eq_finrank isMeromorphicFamily_form fun r => by rw [h0]; simp
  simp only [h0, finrank_holomorphicOneForms, WithTop.untop₀_zero, finsum_zero] at h
  omega

end FurtherTheory.FigureEightCurve

end
