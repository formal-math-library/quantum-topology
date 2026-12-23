/-
Charts around a common point of two Lagrangians are joined by families of charts.
-/
import Canon.FurtherTheory.LagrangianFloer.PerverseSheaf
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CommonZeros
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ExistsChart
import Canon.Lemmas.FurtherNotions.ChartChains.Potential
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Chains of charts around a common point of two Lagrangians

Any two `L₀`-charts around a common point of the Lagrangians are joined by restrictions and by paths
in holomorphic families of charts around this point (`FurtherNotions.ChartChains.exists_chain`).
-/

noncomputable section

namespace FurtherNotions.ChartChains

/-!
### Steps between charts

Two `L₀`-charts around a point are one step from each other if one is a restriction of the other, or
if both are members of a holomorphic family and joined by a path of charts around the point.

#### Main definitions

* `FurtherNotions.ChartChains.IsStep`
-/

section Step

open FurtherTheory.LagrangianFloer

variable {n : ℕ} {L : LagrangianPair n}

/-- The charts around the point `x` which are one step from each other: the restrictions, and the
charts at the ends of a path of parameters of a holomorphic family. -/
inductive IsStep (x : L.ambient) : LZeroChart L → LZeroChart L → Prop
  | restriction {c' c : LZeroChart L} (h : c'.IsRestriction c) (hx : x ∈ c'.toChart.source) :
    IsStep x c' c
  | family {d : ℕ} (F : LZeroChartFamily L d) (γ : C(unitInterval, Coord d))
    (h : ∀ s, x ∈ (F.chart (γ s)).toChart.source) : IsStep x (F.chart (γ 0)) (F.chart (γ 1))

end Step

/-!
### Restrictions of charts

An `L₀`-chart around a common point of the two Lagrangians can be restricted to each neighbourhood
of the point. Therefore two charts which agree near the point are joined through a common
restriction: their functions have the same differentials near the point, and vanish at it.

#### Main results

* `FurtherNotions.ChartChains.exists_LZeroChart_eq`: charts with a given isomorphism and function.
* `FurtherNotions.ChartChains.exists_isRestriction`: small restrictions.
* `FurtherNotions.ChartChains.eqvGen_of_eventuallyEq`: charts which agree near a point are joined.
-/

section Restriction

open Set Filter Topology
open FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff

variable {n : ℕ} {L : LagrangianPair n}

/-- A chart with a given isomorphism onto a product, and a given function with zero as its only
critical value. -/
theorem exists_LZeroChart_eq {e : OpenPartialHomeomorph L.ambient (Coord n × Coord n)}
    {f : Coord n → ℂ} {A B : Set (Coord n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coord n × Coord n) ω L.ambient)
    (ht : e.target = A ×ˢ B) (hB : 0 ∈ B)
    (hform : ∀ y ∈ e.source, ∀ v w : TangentSpace 𝓘(ℂ, Coord n × Coord n) y, L.form y ![v, w] =
      canonicalForm (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) e y v)
        (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) e y w))
    (hf : ∀ q ∈ A, AnalyticAt ℂ f q ∧ differential f q ∈ B ∧ (differential f q = 0 → f q = 0))
    (h₀ : ∀ y ∈ e.source, y ∈ L.fst.carrier ↔ (e y).2 = 0)
    (h₁ : ∀ y ∈ e.source, y ∈ L.snd.carrier ↔ (e y).2 = differential f (e y).1) :
    ∃ c : LZeroChart L, c.toChart = e ∧ c.potential = f := by
  have hA : ∀ q : Coord n, (q, 0) ∈ e.target → q ∈ A := fun q hq => (ht ▸ hq).1
  let c : LZeroChart L :=
    { iso := e
      potential := f
      iso_mem_maximalAtlas := he
      iso_form_eq := hform
      iso_zero_mem := fun a ha => ht ▸ ⟨(ht ▸ ha).1, hB⟩
      iso_analyticOn := fun q hq => (hf q (hA q hq)).1
      iso_graph_mem := fun q hq => ht ▸ ⟨hA q hq, (hf q (hA q hq)).2.1⟩
      iso_mem_fst_iff := h₀
      iso_mem_snd_iff := h₁ }
  exact ⟨c, c.toChart_eq_iso fun q hq => (hf q (hA q hq)).2.2, rfl⟩

variable {x : L.ambient}

/-- At a common point of the Lagrangians the differential of the function of a chart vanishes. -/
theorem apply_eq (h₀ : x ∈ L.fst.carrier) (h₁ : x ∈ L.snd.carrier) {c : LZeroChart L}
    (hc : x ∈ c.toChart.source) :
    (c.toChart x).2 = 0 ∧ differential c.potential (c.toChart x).1 = 0 := by
  have h := (c.mem_fst_iff x hc).1 h₀
  exact ⟨h, ((c.mem_snd_iff x hc).1 h₁).symm.trans h⟩

/-- A chart around a common point of the Lagrangians has small restrictions. -/
theorem exists_isRestriction (h₀ : x ∈ L.fst.carrier) (h₁ : x ∈ L.snd.carrier) {c : LZeroChart L}
    (hc : x ∈ c.toChart.source) {N : Set L.ambient} (hN : N ∈ 𝓝 x) :
    ∃ c' : LZeroChart L, x ∈ c'.toChart.source ∧ c'.toChart.source ⊆ N ∩ c.toChart.source ∧
      ⇑c'.toChart = c.toChart ∧ c'.potential = c.potential := by
  obtain ⟨ha, hda⟩ := apply_eq h₀ h₁ hc
  set e := c.toChart with he
  set q₀ := (e x).1 with hq₀
  have hx : e x = (q₀, 0) := Prod.ext rfl ha
  have hmem : (q₀, (0 : Coord n)) ∈ e.target := hx ▸ e.map_source hc
  have hpre : e.target ∩ e.symm ⁻¹' N ∈ 𝓝 (q₀, (0 : Coord n)) :=
    inter_mem (e.open_target.mem_nhds hmem) ((e.continuousAt_symm hmem).preimage_mem_nhds (by
      rwa [← hx, e.left_inv hc]))
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hpre
  have hd : ∀ᶠ q in 𝓝 q₀, differential c.potential q ∈ Metric.ball 0 r :=
    (continuousAt_differential (c.analyticOn_potential q₀ hmem)).eventually (by
      rw [hda]
      exact Metric.ball_mem_nhds 0 hr)
  obtain ⟨ε, hε, hεr⟩ := Metric.eventually_nhds_iff_ball.1
    (hd.and (Metric.ball_mem_nhds q₀ hr))
  set T : Set (Coord n × Coord n) := Metric.ball q₀ ε ×ˢ Metric.ball 0 r with hT
  have hTN : T ⊆ e.target ∩ e.symm ⁻¹' N := fun a ha => hrN (by
    rw [← ball_prod_same]
    exact ⟨(hεr _ ha.1).2, ha.2⟩)
  have hS : IsOpen (e.source ∩ e ⁻¹' T) :=
    e.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have htarget : (e.restr (e.source ∩ e ⁻¹' T)).target = T := by
    rw [e.restr_target, hS.interior_eq]
    ext a
    refine ⟨fun h => ?_, fun h => ⟨(hTN h).1, e.map_target (hTN h).1, ?_⟩⟩
    · rw [← e.right_inv h.1]
      exact h.2.2
    · rw [mem_preimage, e.right_inv (hTN h).1]
      exact h
  have hsource : (e.restr (e.source ∩ e ⁻¹' T)).source = e.source ∩ e ⁻¹' T := by
    rw [e.restr_source' _ hS, inter_eq_right]
    exact inter_subset_left
  have hbase : ∀ q ∈ Metric.ball q₀ ε, (q, (0 : Coord n)) ∈ e.target := fun q hq =>
    (hTN ⟨hq, Metric.mem_ball_self hr⟩).1
  obtain ⟨c', hc', hf'⟩ := exists_LZeroChart_eq (f := c.potential)
    (restr_mem_maximalAtlas _ c.mem_maximalAtlas hS) htarget (Metric.mem_ball_self hr)
    (fun y hy => c.form_eq y hy.1)
    (fun q hq => ⟨c.analyticOn_potential q (hbase q hq), (hεr q hq).1,
      c.potential_eq_zero q (hbase q hq)⟩)
    (fun y hy => c.mem_fst_iff y hy.1) fun y hy => c.mem_snd_iff y hy.1
  refine ⟨c', ?_, fun y hy => ?_, by rw [hc']; rfl, hf'⟩
  · rw [hc', hsource]
    exact ⟨hc, by
      rw [mem_preimage, hx]
      exact ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hr⟩⟩
  · rw [hc', hsource] at hy
    refine ⟨?_, hy.1⟩
    have h := (hTN hy.2).2
    rwa [mem_preimage, e.left_inv hy.1] at h

/-- **Charts which agree near a common point of the Lagrangians** are joined through a common
restriction. -/
theorem eqvGen_of_eventuallyEq (h₀ : x ∈ L.fst.carrier) (h₁ : x ∈ L.snd.carrier)
    {c c' : LZeroChart L} (hc : x ∈ c.toChart.source) (hc' : x ∈ c'.toChart.source)
    (h : c.toChart =ᶠ[𝓝 x] c'.toChart) : Relation.EqvGen (IsStep x) c c' := by
  obtain ⟨ha, hda⟩ := apply_eq h₀ h₁ hc
  obtain ⟨-, hda'⟩ := apply_eq h₀ h₁ hc'
  rw [← h.self_of_nhds] at hda'
  set q₀ := (c.toChart x).1 with hq₀
  have hx : c.toChart x = (q₀, 0) := Prod.ext rfl ha
  have hmem : (q₀, (0 : Coord n)) ∈ c.toChart.target := hx ▸ c.toChart.map_source hc
  have hmem' : (q₀, (0 : Coord n)) ∈ c'.toChart.target := by
    rw [← hx, h.self_of_nhds]
    exact c'.toChart.map_source hc'
  have hf := c.analyticOn_potential q₀ hmem
  have hf' := c'.analyticOn_potential q₀ hmem'
  -- the differentials agree near the point
  have hsymm : Tendsto (fun q => c.toChart.symm (q, differential c.potential q)) (𝓝 q₀) (𝓝 x) := by
    have h1 := c.toChart.continuousAt_symm hmem
    have h2 : ContinuousAt (fun q => (q, differential c.potential q)) q₀ :=
      continuousAt_id.prodMk (continuousAt_differential hf)
    have h3 := h1.comp_of_eq h2 (by rw [hda])
    have h4 : c.toChart.symm (q₀, differential c.potential q₀) = x := by
      rw [hda, ← hx, c.toChart.left_inv hc]
    simpa only [ContinuousAt, Function.comp_def, h4] using h3
  have hd : ∀ᶠ q in 𝓝 q₀, AnalyticAt ℂ c.potential q ∧ AnalyticAt ℂ c'.potential q ∧
      differential c.potential q = differential c'.potential q := by
    filter_upwards [hf.eventually_analyticAt, hf'.eventually_analyticAt,
      c.isOpen_base.mem_nhds hmem, hsymm.eventually h,
      hsymm.eventually (c'.toChart.open_source.mem_nhds hc')] with q h1 h2 h3 h4 h5
    refine ⟨h1, h2, ?_⟩
    have h6 := c.graph_mem q h3
    have h7 : c.toChart.symm (q, differential c.potential q) ∈ L.snd.carrier := by
      rw [c.mem_snd_iff _ (c.toChart.map_target h6), c.toChart.right_inv h6]
    rw [c'.mem_snd_iff _ h5, ← h4, c.toChart.right_inv h6] at h7
    exact h7
  obtain ⟨ε, hε, hεd⟩ := Metric.eventually_nhds_iff_ball.1 hd
  have heq : EqOn c.potential c'.potential (Metric.ball q₀ ε) := by
    intro q hq
    have h1 := (convex_ball q₀ ε).is_const_of_fderivWithin_eq_zero
      (f := fun q => c.potential q - c'.potential q) (𝕜 := ℂ)
      (fun q hq => ((hεd q hq).1.differentiableAt.sub
        (hεd q hq).2.1.differentiableAt).differentiableWithinAt) (fun q hq => ?_) hq
      (Metric.mem_ball_self hε)
    · have h2 : c.potential q₀ = 0 := c.potential_eq_zero q₀ hmem hda
      have h3 : c'.potential q₀ = 0 := c'.potential_eq_zero q₀ hmem' hda'
      simpa [h2, h3, sub_eq_zero] using h1
    · rw [fderivWithin_of_isOpen Metric.isOpen_ball hq, fderiv_fun_sub
        (hεd q hq).1.differentiableAt (hεd q hq).2.1.differentiableAt, sub_eq_zero]
      refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ (Fin n)).ext fun i => ?_)
      simpa [differential] using congrFun (hεd q hq).2.2 i
  -- a common restriction
  obtain ⟨c'', hx'', hs, he'', hf''⟩ := exists_isRestriction h₀ h₁ hc
    (inter_mem (inter_mem h (c'.toChart.open_source.mem_nhds hc'))
      ((c.toChart.continuousAt hc).preimage_mem_nhds
        (prod_mem_nhds (Metric.ball_mem_nhds _ hε) univ_mem)))
  refine .trans _ c'' _ (.symm _ _ (.rel _ _ (.restriction
    ⟨fun y hy => (hs hy).2, fun y _ => congrFun he'' y, fun q _ => congrFun hf'' q⟩ hx'')))
    (.rel _ _ (.restriction ⟨fun y hy => (hs hy).1.1.2, fun y hy => ?_, fun q hq => ?_⟩ hx''))
  · exact (congrFun he'' y).trans (hs hy).1.1.1
  · have h1 := (hs (c''.toChart.map_target hq)).1.2
    rw [mem_preimage, ← he'', c''.toChart.right_inv hq] at h1
    rw [hf'']
    exact heq h1.1

end Restriction

/-!
### Families of charts from the changes of one chart

A chart around a common point of the two Lagrangians is changed by each symplectic map which keeps
the zero section and takes the second Lagrangian to a graph. A holomorphic family of such changes
gives a holomorphic family of charts, for the parameters near a given one.

#### Main definitions

* `FurtherNotions.ChartChains.IsChange`: holomorphic families of changes of a chart.

#### Main results

* `FurtherNotions.ChartChains.IsChange.exists_family`: the family of charts.
* `FurtherNotions.ChartChains.IsChange.eqvGen`: the charts of a connected family are joined.
-/

section Family

open Set Filter Topology
open FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff

variable {n : ℕ} {L : LagrangianPair n} {x : L.ambient}

/-- The partial derivatives of a function of a family, from the derivative of the family. -/
theorem differential_slice {d : ℕ} {F : Coord d × Coord n → ℂ} {w : Coord d × Coord n}
    (hF : AnalyticAt ℂ F w) (i : Fin n) :
    differential (fun q => F (w.1, q)) w.2 i = fderiv ℂ F w (0, Pi.single i 1) := by
  have h := HasFDerivAt.comp (f := fun q => (w.1, q)) w.2
    (show HasFDerivAt F (fderiv ℂ F w) (w.1, w.2) from hF.differentiableAt.hasFDerivAt)
    (hasFDerivAt_prodMk_right w.1 w.2)
  rw [differential, show fderiv ℂ (fun q => F (w.1, q)) w.2 = _ from h.fderiv]
  rfl

/-- The maps `Φ (t, ·)` change the chart `c` around the point `x`, for the parameters near `t`: they
are symplectic, keep the zero section, and take the graph of the differential of the function of the
chart to graphs. -/
structure IsChange (c : LZeroChart L) (x : L.ambient) {d : ℕ}
    (Φ : Coord d × Coord n × Coord n → Coord n × Coord n) (t : Coord d) : Prop where
  /-- The family is holomorphic. -/
  analyticAt : AnalyticAt ℂ Φ (t, c.toChart x)
  /-- The maps are symplectic. -/
  form_eq : ∀ᶠ z in 𝓝 (t, c.toChart x), ∀ u v,
    canonicalForm (fderiv ℂ Φ z (0, u)) (fderiv ℂ Φ z (0, v)) = canonicalForm u v
  /-- The maps keep the zero section. -/
  zero_iff : ∀ᶠ z in 𝓝 (t, c.toChart x), (Φ z).2 = 0 ↔ z.2.2 = 0
  /-- The image of the graph is transversal to the fibres. -/
  eq_zero : ∀ q, (fderiv ℂ Φ (t, c.toChart x)
    (0, q, fderiv ℂ (differential c.potential) (c.toChart x).1 q)).1 = 0 → q = 0

/-- **A holomorphic family of changes of a chart** gives a holomorphic family of charts. -/
theorem IsChange.exists_family (h₀ : x ∈ L.fst.carrier) (h₁ : x ∈ L.snd.carrier) {c : LZeroChart L}
    (hc : x ∈ c.toChart.source) {d : ℕ} {Φ : Coord d × Coord n × Coord n → Coord n × Coord n}
    {t₀ : Coord d} (h : IsChange c x Φ t₀) :
    ∃ F : LZeroChartFamily L d, ∀ᶠ t in 𝓝 t₀, x ∈ (F.chart t).toChart.source ∧
      (F.chart t).toChart =ᶠ[𝓝 x] fun y => Φ (t, c.toChart y) := by
  obtain ⟨hΦ, hform, hzero, htrans⟩ := h
  obtain ⟨ha, hda⟩ := apply_eq h₀ h₁ hc
  have hmem := c.toChart.map_source hc
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Coord n, c.toChart x = (q₀, 0) := ⟨_, Prod.ext rfl ha⟩
  rw [hq₀] at hΦ hform hzero htrans hda hmem
  set z₀ : Coord d × Coord n × Coord n := (t₀, q₀, 0) with hz₀
  obtain ⟨F, hF, hgraph, hcrit⟩ := exists_potential (c.analyticOn_potential q₀ hmem) hda
    (eventually_of_mem (c.isOpen_base.mem_nhds hmem) c.potential_eq_zero) hΦ hform hzero htrans
  obtain ⟨e, h0e, hes, he, hsymm⟩ := exists_biholomorphism_over hΦ
    (fun u hu => eq_zero_of_canonicalForm_eq
      (B := (fderiv ℂ Φ z₀).comp (ContinuousLinearMap.inr ℂ _ _)) hform.self_of_nhds hu)
    (hΦ.eventually_analyticAt.and (hform.and (hzero.and (hgraph.and
      (continuousAt_snd.eventually (c.toChart.open_target.mem_nhds hmem))))))
  set q₁ := (Φ z₀).1 with hq₁
  have hΦ0 : Φ z₀ = (q₁, 0) := Prod.ext rfl (hzero.self_of_nhds.2 rfl)
  have hback : ∀ z ∈ e.target, (e.symm z).1 = z.1 ∧ Φ (e.symm z) = z.2 := fun z hz => by
    have h := e.right_inv hz
    rw [he] at h
    exact ⟨(congrArg Prod.fst h :), (congrArg Prod.snd h :)⟩
  -- the inverses of the charts
  let Ψ : Coord d × Coord n × Coord n → L.ambient := fun z => c.toChart.symm (e.symm z).2
  have hΨ : ContMDiffOn 𝓘(ℂ, Coord d × Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ω Ψ e.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas c.mem_maximalAtlas).comp
      (fun z hz => (analyticAt_snd.comp (hsymm z hz)).contDiffAt.contMDiffAt.contMDiffWithinAt)
      fun z hz => (hes (e.map_target hz)).2.2.2.2
  have hcΨ : ∀ z ∈ e.target, c.toChart (Ψ z) = (e.symm z).2 := fun z hz =>
    c.toChart.right_inv (hes (e.map_target hz)).2.2.2.2
  have hΦΨ : ∀ t b, (t, b) ∈ e.target → (t, c.toChart (Ψ (t, b))) ∈ e.source ∧
      Φ (t, c.toChart (Ψ (t, b))) = b := fun t b hb => by
    have h : (t, c.toChart (Ψ (t, b))) = e.symm (t, b) :=
      Prod.ext (hback _ hb).1.symm (hcΨ _ hb)
    rw [h]
    exact ⟨e.map_target hb, (hback _ hb).2⟩
  -- the target
  obtain ⟨r, hr, hre⟩ := Metric.isOpen_iff.1 e.open_target (t₀, q₁, 0) (by
    have h := e.map_source h0e
    rwa [he, hΦ0] at h)
  rw [← ball_prod_same, ← ball_prod_same] at hre
  let G : Coord d × Coord n → Coord n := fun w => differential (fun q => F (w.1, q)) w.2
  have hG : ContinuousAt G (t₀, q₁) := by
    refine ContinuousAt.congr (continuousAt_pi.2 fun i => hF.fderiv.continuousAt.clm_apply
      (continuousAt_const (y := ((0 : Coord d), (Pi.single i 1 : Coord n))))) ?_
    filter_upwards [hF.eventually_analyticAt] with w hw
    exact funext fun i => (differential_slice hw i).symm
  have hG0 : G (t₀, q₁) = 0 :=
    (hgraph.self_of_nhds.1 hda.symm).symm.trans (congrArg Prod.snd hΦ0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hF.eventually_analyticAt.and
    ((hG.eventually (hG0 ▸ Metric.ball_mem_nhds 0 hr)).and
      (hcrit.and (Metric.ball_mem_nhds (t₀, q₁) hr))))
  let A : Coord d → Set (Coord n) := fun t => {q | (t, q) ∈ Metric.ball (t₀, q₁) δ}
  let T : Coord d → Set (Coord n × Coord n) := fun t => A t ×ˢ Metric.ball 0 r
  have hT : ∀ t b, b ∈ T t → (t, b) ∈ e.target := fun t b hb => hre (by
    have h := (hball _ hb.1).2.2.2
    rw [Prod.dist_eq, max_lt_iff] at h
    exact ⟨h.1, h.2, hb.2⟩)
  have hTo : IsOpen {z : Coord d × Coord n × Coord n | z.2 ∈ T z.1} :=
    (Metric.isOpen_ball.preimage (by fun_prop :
      Continuous fun z : Coord d × Coord n × Coord n => (z.1, z.2.1))).inter
      (Metric.isOpen_ball.preimage (by fun_prop :
        Continuous fun z : Coord d × Coord n × Coord n => z.2.2))
  have hTt : ∀ t, IsOpen (T t) := fun t => hTo.preimage (Continuous.prodMk_right t)
  -- the changes of the chart
  have hg : ∀ t, ∀ y ∈ c.toChart.source, (t, c.toChart y) ∈ e.source →
      HasMFDerivAt 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) (fun y => Φ (t, c.toChart y)) y
        (((fderiv ℂ Φ (t, c.toChart y)).comp (ContinuousLinearMap.inr ℂ _ _)).comp
          (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c.toChart y)) :=
    fun t y hy hty => ((hes hty).1.differentiableAt.hasFDerivAt.comp (f := fun a => (t, a)) _
      (hasFDerivAt_prodMk_right t _)).hasMFDerivAt.comp y
        ((contMDiffAt_of_mem_maximalAtlas c.mem_maximalAtlas hy).mdifferentiableAt
          (by simp)).hasMFDerivAt
  have hΨt : ∀ t, ContMDiffOn 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) ω
      (fun b => Ψ (t, b)) (T t) := fun t =>
    hΨ.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (hT t)
  have hΨs : ∀ z ∈ e.target, Ψ z ∈ c.toChart.source := fun z hz =>
    c.toChart.map_target (hes (e.map_target hz)).2.2.2.2
  have hchart := fun t => exists_chart (hTt t) (hΨt t) (fun b hb b' hb' hbb' => by
    rw [← (hΦΨ t b (hT t b hb)).2, ← (hΦΨ t b' (hT t b' hb')).2]
    exact congrArg (fun y => Φ (t, c.toChart y)) hbb') fun b hb =>
      (injective_iff_map_eq_zero _).2 fun u hu => by
    obtain ⟨h1, h2⟩ := hΦΨ t b (hT t b hb)
    have h3 := mfderiv_comp_apply b (hg t _ (hΨs _ (hT t b hb)) h1).mdifferentiableAt
      (((hΨt t b hb).contMDiffAt ((hTt t).mem_nhds hb)).mdifferentiableAt (by simp)) u
    have h4 : (fun y => Φ (t, c.toChart y)) ∘ (fun b => Ψ (t, b)) =ᶠ[𝓝 b] id :=
      eventually_of_mem ((hTt t).mem_nhds hb) fun b' hb' => (hΦΨ t b' (hT t b' hb')).2
    rw [hu, map_zero, h4.mfderiv_eq, mfderiv_id] at h3
    exact h3
  choose E hE hEt hEs using hchart
  have hEy : ∀ t, ∀ y ∈ (E t).source, y ∈ c.toChart.source ∧ (t, c.toChart y) ∈ e.source ∧
      Φ (t, c.toChart y) = E t y := fun t y hy => by
    have h1 := (hEt t).subset ((E t).map_source hy)
    have h2 : Ψ (t, E t y) = y := (congrFun (hEs t) _).symm.trans ((E t).left_inv hy)
    have h3 := hΦΨ t _ (hT t _ h1)
    have h4 := hΨs _ (hT t _ h1)
    rw [h2] at h3 h4
    exact ⟨h4, h3⟩
  have hEe : ∀ t, ∀ y ∈ (E t).source, E t =ᶠ[𝓝 y] fun y => Φ (t, c.toChart y) := fun t y hy =>
    eventually_of_mem ((E t).open_source.mem_nhds hy) fun y hy => (hEy t y hy).2.2.symm
  have hchart := fun t => exists_LZeroChart_eq (f := fun q => F (t, q)) (hE t) (hEt t)
    (Metric.mem_ball_self hr)
    (fun y hy v w => by
      obtain ⟨h1, h2, -⟩ := hEy t y hy
      rw [((hg t y h1 h2).congr_of_eventuallyEq (hEe t y hy)).mfderiv]
      exact (c.form_eq y h1 v w).trans ((hes h2).2.1 _ _).symm)
    (fun q hq => ⟨(hball _ hq).1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl, by
      have h := (hball _ hq).2.1
      rwa [hG0] at h, (hball _ hq).2.2.1⟩)
    (fun y hy => by
      obtain ⟨h1, h2, h3⟩ := hEy t y hy
      rw [c.mem_fst_iff y h1, ← h3]
      exact (hes h2).2.2.1.symm)
    fun y hy => by
      obtain ⟨h1, h2, h3⟩ := hEy t y hy
      rw [c.mem_snd_iff y h1, ← h3]
      exact (hes h2).2.2.2.1
  choose C hC hCf using hchart
  have hCT : ∀ t, (C t).toChart.target = T t := fun t => by rw [hC, hEt]
  refine ⟨⟨C, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [hCT] using hTo
  · simp only [hC, hEt, hEs]
    exact hΨ.mono fun z hz => hT _ _ hz
  · simp only [hCf]
    exact fun z hz => (hball z ((hCT z.1).subset hz).1).1
  · have hc0 : Tendsto (fun t => (t, c.toChart x)) (𝓝 t₀) (𝓝 z₀) := by
      rw [hq₀]
      exact (Continuous.prodMk_left _).tendsto t₀
    have h1 := (continuousAt_fst.prodMk hΦ.continuousAt).tendsto.comp hc0
    filter_upwards [hc0.eventually (e.open_source.mem_nhds h0e),
      h1.eventually (hTo.mem_nhds (show (Φ z₀) ∈ T t₀ by
        rw [hΦ0]
        exact ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hr⟩))] with t h2 h3
    have h4 : e.symm (t, Φ (t, c.toChart x)) = (t, c.toChart x) := by
      have h5 := e.left_inv h2
      rwa [he] at h5
    have h5 : (E t).symm (Φ (t, c.toChart x)) = x := by
      rw [hEs]
      exact (congrArg (fun z => c.toChart.symm z.2) h4).trans (c.toChart.left_inv hc)
    have h6 : x ∈ (E t).source := h5 ▸ (E t).map_target ((hEt t).superset h3)
    have h7 : (C t).toChart = E t := hC t
    exact ⟨h7 ▸ h6, h7 ▸ hEe t x h6⟩

/-- **The changes of a chart in a connected family** are joined. -/
theorem IsChange.eqvGen (h₀ : x ∈ L.fst.carrier) (h₁ : x ∈ L.snd.carrier) {c : LZeroChart L}
    (hc : x ∈ c.toChart.source) {d : ℕ} {Φ : Coord d × Coord n × Coord n → Coord n × Coord n}
    {T : Set (Coord d)} (hT : IsPreconnected T) (h : ∀ t ∈ T, IsChange c x Φ t) {t t' : Coord d}
    (ht : t ∈ T) (ht' : t' ∈ T) {c₁ c₂ : LZeroChart L} (hc₁ : x ∈ c₁.toChart.source)
    (hc₂ : x ∈ c₂.toChart.source) (e₁ : c₁.toChart =ᶠ[𝓝 x] fun y => Φ (t, c.toChart y))
    (e₂ : c₂.toChart =ᶠ[𝓝 x] fun y => Φ (t', c.toChart y)) :
    Relation.EqvGen (IsStep x) c₁ c₂ := by
  let P : Coord d → Coord d → Prop := fun t t' => ∀ c₁ c₂ : LZeroChart L, x ∈ c₁.toChart.source →
    x ∈ c₂.toChart.source → (c₁.toChart =ᶠ[𝓝 x] fun y => Φ (t, c.toChart y)) →
    (c₂.toChart =ᶠ[𝓝 x] fun y => Φ (t', c.toChart y)) → Relation.EqvGen (IsStep x) c₁ c₂
  refine hT.induction₂ P (fun t ht => ?_) (fun t s t' ht hs ht' h1 h2 c₁ c₂ hc₁ hc₂ e₁ e₂ => ?_)
    (fun t t' _ _ h1 c₁ c₂ hc₁ hc₂ e₁ e₂ => (h1 c₂ c₁ hc₂ hc₁ e₂ e₁).symm) ht ht' c₁ c₂ hc₁ hc₂
    e₁ e₂
  · obtain ⟨F, hF⟩ := (h t ht).exists_family h₀ h₁ hc
    obtain ⟨r, hr, hFr⟩ := Metric.eventually_nhds_iff_ball.1 hF
    refine eventually_nhdsWithin_of_eventually_nhds
      (eventually_of_mem (Metric.ball_mem_nhds t hr) fun t' ht' c₁ c₂ hc₁ hc₂ e₁ e₂ => ?_)
    let γ : C(unitInterval, Coord d) := ⟨fun s => t + ((s : ℝ) : ℂ) • (t' - t), by fun_prop⟩
    have hγ : ∀ s, γ s ∈ Metric.ball t r := fun s => by
      have h3 : ‖t' - t‖ < r := by rwa [← dist_eq_norm]
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [γ, ContinuousMap.coe_mk, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt h3
    have hγ0 : γ 0 = t := by simp [γ]
    have hγ1 : γ 1 = t' := by simp [γ]
    have h3 := Relation.EqvGen.rel _ _ (IsStep.family F γ fun s => (hFr _ (hγ s)).1)
    rw [hγ0, hγ1] at h3
    exact ((eqvGen_of_eventuallyEq h₀ h₁ hc₁ (hFr t (Metric.mem_ball_self hr)).1
      (e₁.trans (hFr t (Metric.mem_ball_self hr)).2.symm)).trans _ _ _ h3).trans _ _ _
        (eqvGen_of_eventuallyEq h₀ h₁ (hFr t' ht').1 hc₂ ((hFr t' ht').2.trans e₂.symm))
  · obtain ⟨F, hF⟩ := (h s hs).exists_family h₀ h₁ hc
    obtain ⟨h3, h4⟩ := hF.self_of_nhds
    exact (h1 c₁ _ hc₁ h3 e₁ h4).trans _ _ _ (h2 _ c₂ h3 hc₂ h4 e₂)

end Family

/-!
### Scaling a holomorphic map to its derivative

For a holomorphic map `Ψ` near a point `a` the maps `v ↦ (Ψ (a + s v) - Ψ a) / s` are a holomorphic
family, also at `s = 0`, where the map is the derivative of `Ψ` at `a`.  The derivative of a map of
the family at `v` is the derivative of `Ψ` at `a + s v`.

#### Main results

* `FurtherNotions.ChartChains.exists_scaling`
-/

section Scaling

open Set Filter Topology FurtherTheory StableMappingClass.Moduli

/-- **Scaling.** A holomorphic map is joined to its derivative at a point by a holomorphic family of
maps with the same derivatives. -/
theorem exists_scaling {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {Ψ : V → W} {a : V} (hΨ : AnalyticAt ℂ Ψ a) :
    ∃ Φ : ℂ × V → W, (∀ s, AnalyticAt ℂ Φ (s, 0)) ∧
      (∀ s v, Ψ (a + s • v) = Ψ a + s • Φ (s, v)) ∧ (∀ v, Φ (0, v) = fderiv ℂ Ψ a v) ∧
      ∀ s v, DifferentiableAt ℂ Ψ (a + s • v) →
        HasFDerivAt (fun w => Φ (s, w)) (fderiv ℂ Ψ (a + s • v)) v := by
  have := FiniteDimensional.complete ℂ V
  have := FiniteDimensional.complete ℂ W
  have hd0 : ∀ v, HasDerivAt (fun t : ℂ => Ψ (a + t • v)) (fderiv ℂ Ψ a v) 0 := fun v => by
    have h1 : HasDerivAt (fun t : ℂ => a + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add a
    have h2 : HasFDerivAt Ψ (fderiv ℂ Ψ a) (a + (0 : ℂ) • v) := by
      simpa using hΨ.differentiableAt.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℂ) h1
  have h0 : ∀ v, dslope (fun t : ℂ => Ψ (a + t • v)) 0 0 = fderiv ℂ Ψ a v := fun v => by
    rw [dslope_same, (hd0 v).deriv]
  refine ⟨fun p => dslope (fun t : ℂ => Ψ (a + t • p.2)) 0 p.1, fun s => ?_, fun s v => ?_, h0,
    fun s v hv => ?_⟩
  · obtain ⟨U, hUa, hU, haU⟩ := eventually_nhds_iff.1 hΨ.eventually_analyticAt
    let O : Set (V × ℂ) := {p | a + p.2 • p.1 ∈ U}
    have hO : IsOpen O := hU.preimage (by fun_prop)
    let e : W ≃L[ℂ] (Fin (Module.finrank ℂ W) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
    have hd : DifferentiableOn ℂ
        (fun p : V × ℂ => dslope (fun t : ℂ => Ψ (a + t • p.1)) 0 p.2) O := by
      rw [← e.comp_differentiableOn_iff, differentiableOn_pi]
      intro i
      let l : W →L[ℂ] ℂ := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).comp
        (e : W →L[ℂ] _)
      have h1 : DifferentiableOn ℂ (fun p : V × ℂ => l (Ψ (a + p.2 • p.1))) O := fun p hp =>
        ((l.differentiableAt.comp _ ((hUa _ hp).differentiableAt)).comp p
          (f := fun p : V × ℂ => a + p.2 • p.1) (by fun_prop)).differentiableWithinAt
      refine (differentiableOn_dslope_snd hO (fun p _ => by simpa [O] using haU) h1).congr
        fun p _ => ?_
      exact (l.dslope_comp (fun t : ℂ => Ψ (a + t • p.1)) 0 p.2 fun _ =>
        (hd0 p.1).differentiableAt).symm
    exact (analyticOnNhd_of_differentiableOn hO hd (0, s) (by simpa [O] using haU)).comp_of_eq
      (analyticAt_snd.prod analyticAt_fst) rfl
  · have h1 := sub_smul_dslope (fun t : ℂ => Ψ (a + t • v)) 0 s
    simp only [sub_zero, zero_smul, add_zero] at h1
    rw [h1, add_sub_cancel]
  · rcases eq_or_ne s 0 with rfl | hs
    · simp only [h0, zero_smul, add_zero]
      exact (fderiv ℂ Ψ a).hasFDerivAt
    · have h1 : HasFDerivAt (fun w => a + s • w) (s • ContinuousLinearMap.id ℂ V) v :=
        ((hasFDerivAt_id v).const_smul s).const_add a
      have h2 := ((hv.hasFDerivAt.comp v h1).sub_const (Ψ a)).const_smul s⁻¹
      refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv ?_
      · simp [dslope_of_ne _ hs, slope_def_module]
      · ext w
        simp [hs]

end Scaling

/-!
### Chains of charts

Two `L₀`-charts around a common point `x` of the Lagrangians differ by a symplectic map `K` of
`T*ℂⁿ` which keeps the zero section. Scaling joins `K` to its derivative, and this is joined to the
identity by linear maps. Therefore the two charts are joined by restrictions and by paths in
holomorphic families of charts around `x`.

#### Main result

* `FurtherNotions.ChartChains.exists_chain`
-/

section Chain

open Set Filter Topology
open FurtherTheory.LagrangianFloer
open scoped Manifold ContDiff

variable {n : ℕ}

/-- A symplectic linear map which keeps the zero section takes no other points to it. -/
theorem snd_eq_zero_iff {B : Coord n × Coord n →L[ℂ] Coord n × Coord n}
    (hB : ∀ a b, canonicalForm (B a) (B b) = canonicalForm a b) (hB0 : ∀ q, (B (q, 0)).2 = 0)
    (v : Coord n × Coord n) : (B v).2 = 0 ↔ v.2 = 0 := by
  refine ⟨fun h => funext fun i => ?_, fun h => ?_⟩
  · have h1 := hB v (Pi.single i 1, 0)
    simpa [canonicalForm, h, hB0, Pi.single_apply] using h1.symm
  · rw [show v = (v.1, 0) from Prod.ext rfl h, hB0]

/-- The derivative of a family in the direction of a fibre. -/
theorem fderiv_apply_inr {P E F : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Φ : P × E → F} {z : P × E} (hΦ : DifferentiableAt ℂ Φ z) {D : E →L[ℂ] F}
    (hD : HasFDerivAt (fun a => Φ (z.1, a)) D z.2) (u : E) : fderiv ℂ Φ z (0, u) = D u :=
  DFunLike.congr_fun ((HasFDerivAt.comp (f := fun a => (z.1, a)) z.2
    (show HasFDerivAt Φ (fderiv ℂ Φ z) (z.1, z.2) from hΦ.hasFDerivAt)
    (hasFDerivAt_prodMk_right z.1 z.2)).unique hD) u

variable {L : LagrangianPair n}

/-- The change from the coordinates of one chart to those of another. -/
def transition (c' c : LZeroChart L) (a : Coord n × Coord n) : Coord n × Coord n :=
  c.toChart (c'.toChart.symm a)

section Transition

variable {c' c : LZeroChart L} {a : Coord n × Coord n} (ha : a ∈ c'.toChart.target)
  (ha' : c'.toChart.symm a ∈ c.toChart.source)
include ha ha'

/-- The change of coordinates is defined near each point at which it is defined. -/
theorem eventually_transition : ∀ᶠ b in 𝓝 a, b ∈ c'.toChart.target ∧
    c'.toChart.symm b ∈ c.toChart.source :=
  inter_mem (c'.toChart.open_target.mem_nhds ha)
    ((c'.toChart.continuousAt_symm ha).preimage_mem_nhds (c.toChart.open_source.mem_nhds ha'))

/-- The change of coordinates is analytic. -/
theorem analyticAt_transition : AnalyticAt ℂ (transition c' c) a :=
  ((contMDiffAt_of_mem_maximalAtlas c.mem_maximalAtlas ha').comp a
    (contMDiffAt_symm_of_mem_maximalAtlas c'.mem_maximalAtlas ha)).contDiffAt.analyticAt

/-- The change of coordinates is symplectic. -/
theorem canonicalForm_fderiv_transition (u v : Coord n × Coord n) :
    canonicalForm (fderiv ℂ (transition c' c) a u) (fderiv ℂ (transition c' c) a v) =
      canonicalForm u v := by
  have h1 := (contMDiffAt_symm_of_mem_maximalAtlas c'.mem_maximalAtlas ha).mdifferentiableAt
    (by simp)
  have h2 := (contMDiffAt_of_mem_maximalAtlas c.mem_maximalAtlas ha').mdifferentiableAt (by simp)
  have h3 := (contMDiffAt_of_mem_maximalAtlas c'.mem_maximalAtlas
    (c'.toChart.map_target ha)).mdifferentiableAt (by simp)
  have h4 : ∀ w : Coord n × Coord n, fderiv ℂ (transition c' c) a w =
      mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c.toChart (c'.toChart.symm a)
        (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c'.toChart.symm a w) := fun w => by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply a h2 h1 w
  have h5 : ∀ w : Coord n × Coord n,
      mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c'.toChart (c'.toChart.symm a)
        (mfderiv 𝓘(ℂ, Coord n × Coord n) 𝓘(ℂ, Coord n × Coord n) c'.toChart.symm a w) = w :=
    fun w => by
    have h6 : c'.toChart ∘ c'.toChart.symm =ᶠ[𝓝 a] id :=
      eventually_of_mem (c'.toChart.open_target.mem_nhds ha) fun b hb => c'.toChart.right_inv hb
    refine (mfderiv_comp_apply a h3 h1 w).symm.trans ?_
    rw [h6.mfderiv_eq, mfderiv_id]
    rfl
  rw [h4, h4, ← c.form_eq _ ha', c'.form_eq _ (c'.toChart.map_target ha), h5, h5]

/-- The change of coordinates sends the points of the zero section, and no others, to the zero
section. -/
theorem transition_snd_eq_zero_iff : (transition c' c a).2 = 0 ↔ a.2 = 0 := by
  rw [transition, ← c.mem_fst_iff _ ha', c'.mem_fst_iff _ (c'.toChart.map_target ha),
    c'.toChart.right_inv ha]

/-- The change of coordinates sends the graph of the differential of the one potential to that of
the other. -/
theorem transition_snd_eq (h : a.2 = differential c'.potential a.1) :
    (transition c' c a).2 = differential c.potential (transition c' c a).1 := by
  rw [transition, ← c.mem_snd_iff _ ha', c'.mem_snd_iff _ (c'.toChart.map_target ha),
    c'.toChart.right_inv ha, h]

end Transition

variable {x : L.ambient}

/-- The image of the graph under the derivative of the change of coordinates is a graph. -/
theorem eq_zero_of_fderiv_transition (h₀ : x ∈ L.fst.carrier) (h₁ : x ∈ L.snd.carrier)
    {c' c : LZeroChart L} (hc' : x ∈ c'.toChart.source) (hc : x ∈ c.toChart.source) {q : Coord n}
    (hq : (fderiv ℂ (transition c' c) (c'.toChart x)
      (q, fderiv ℂ (differential c'.potential) (c'.toChart x).1 q)).1 = 0) : q = 0 := by
  obtain ⟨ha2, hda⟩ := apply_eq h₀ h₁ hc'
  set a := c'.toChart x with ha
  have hx : c'.toChart.symm a = x := c'.toChart.left_inv hc'
  have hat : a ∈ c'.toChart.target := c'.toChart.map_source hc'
  have has : c'.toChart.symm a ∈ c.toChart.source := hx.symm ▸ hc
  have ha0 : (a.1, (0 : Coord n)) = a := Prod.ext rfl ha2.symm
  have hKa : transition c' c a = c.toChart x := congrArg c.toChart hx
  -- the graph
  let s : Coord n → Coord n × Coord n := fun b => (b, differential c'.potential b)
  have hs0 : s a.1 = a := Prod.ext rfl (hda.trans ha2.symm)
  have hs : HasFDerivAt s ((ContinuousLinearMap.id ℂ _).prod
      (fderiv ℂ (differential c'.potential) a.1)) a.1 :=
    (hasFDerivAt_id a.1).prodMk (analyticAt_differential (c'.analyticOn_potential a.1
      (show (a.1, (0 : Coord n)) ∈ c'.toChart.target from
        ha0.symm ▸ hat))).differentiableAt.hasFDerivAt
  have hK0 : HasFDerivAt (transition c' c) (fderiv ℂ (transition c' c) a) (s a.1) :=
    hs0.symm ▸ (analyticAt_transition hat has).differentiableAt.hasFDerivAt
  have hK := hK0.comp a.1 hs
  have hf : HasFDerivAt (differential c.potential)
      (fderiv ℂ (differential c.potential) (c.toChart x).1) (transition c' c (s a.1)).1 := by
    rw [hs0, hKa]
    refine (analyticAt_differential (c.analyticOn_potential _ ?_)).differentiableAt.hasFDerivAt
    exact c.zero_mem _ (c.toChart.map_source hc)
  have h2 := DFunLike.congr_fun (hK.snd.unique ((hf.comp a.1 hK.fst).congr_of_eventuallyEq (by
    have h3 := hs.continuousAt
    rw [ContinuousAt, hs0] at h3
    filter_upwards [h3.eventually (eventually_transition hat has)] with b hb
    exact transition_snd_eq hb.1 hb.2 rfl))) q
  have h3 : fderiv ℂ (transition c' c) a (q, fderiv ℂ (differential c'.potential) a.1 q) = 0 :=
    Prod.ext hq (h2.trans ((congrArg (fderiv ℂ (differential c.potential) (c.toChart x).1) hq).trans
      (map_zero _)))
  exact congrArg Prod.fst
    (eq_zero_of_canonicalForm_eq (canonicalForm_fderiv_transition hat has) h3)

/-- **The charts around a common point of two Lagrangians are joined.** -/
theorem exists_chain (h₀ : x ∈ L.fst.carrier) (h₁ : x ∈ L.snd.carrier) {c c' : LZeroChart L}
    (hc : x ∈ c.toChart.source) (hc' : x ∈ c'.toChart.source) :
    Relation.EqvGen (IsStep x) c c' := by
  set a := c'.toChart x with ha
  have hx : c'.toChart.symm a = x := c'.toChart.left_inv hc'
  have hat : a ∈ c'.toChart.target := c'.toChart.map_source hc'
  have has : c'.toChart.symm a ∈ c.toChart.source := hx.symm ▸ hc
  have ha2 : a.2 = 0 := (apply_eq h₀ h₁ hc').1
  set K := transition c' c with hK
  have hKa : K a = c.toChart x := congrArg c.toChart hx
  have hKa2 : (K a).2 = 0 := hKa ▸ (apply_eq h₀ h₁ hc).1
  have hd := canonicalForm_fderiv_transition hat has
  have hd0 : ∀ q, (fderiv ℂ K a (q, 0)).2 = 0 := fun q => by
    have h1 : (a.1, (0 : Coord n)) = a := Prod.ext rfl ha2.symm
    have h2 : HasFDerivAt K (fderiv ℂ K a) (a.1, 0) :=
      h1.symm ▸ (analyticAt_transition hat has).differentiableAt.hasFDerivAt
    have h3 := (HasFDerivAt.comp (f := fun b => (b, (0 : Coord n))) a.1 h2
      (hasFDerivAt_prodMk_left a.1 0)).snd
    have h4 : Tendsto (fun b => (b, (0 : Coord n))) (𝓝 a.1) (𝓝 a) := by
      have h5 := (Continuous.prodMk_left (0 : Coord n)).tendsto a.1
      rwa [h1] at h5
    exact DFunLike.congr_fun (h3.unique ((hasFDerivAt_const (0 : Coord n) a.1).congr_of_eventuallyEq
      ((h4.eventually (eventually_transition hat has)).mono fun b hb =>
        (transition_snd_eq_zero_iff hb.1 hb.2).2 rfl))) q
  -- from the change of coordinates to its derivative
  obtain ⟨Φ₀, hΦ₀, hΦK, hΦ0, hΦd⟩ := exists_scaling (analyticAt_transition hat has)
  have hp : ∀ z : Coord 1 × Coord n × Coord n,
      AnalyticAt ℂ (fun z : Coord 1 × Coord n × Coord n => z.1 0) z := fun z =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp
      (ContinuousLinearMap.fst ℂ _ _)).analyticAt z
  let Φ : Coord 1 × Coord n × Coord n → Coord n × Coord n := fun z =>
    a + z.1 0 • (K a - a) + Φ₀ (z.1 0, z.2 - a)
  have hΦ : ∀ t, IsChange c' x Φ t := fun t => by
    have hev : ∀ᶠ z : Coord 1 × Coord n × Coord n in 𝓝 (t, a),
        a + z.1 0 • (z.2 - a) ∈ c'.toChart.target ∧
          c'.toChart.symm (a + z.1 0 • (z.2 - a)) ∈ c.toChart.source := by
      have h1 : Continuous fun z : Coord 1 × Coord n × Coord n => a + z.1 0 • (z.2 - a) := by
        fun_prop
      have h2 := h1.tendsto (t, a)
      rw [sub_self, smul_zero, add_zero] at h2
      exact h2.eventually (eventually_transition hat has)
    have han : AnalyticAt ℂ Φ (t, a) :=
      (analyticAt_const.add ((hp _).smul analyticAt_const)).add ((hΦ₀ (t 0)).comp_of_eq
        ((hp _).prod (analyticAt_snd.sub analyticAt_const)) (by simp))
    have hfd : ∀ᶠ z : Coord 1 × Coord n × Coord n in 𝓝 (t, a), ∀ u, fderiv ℂ Φ z (0, u) =
        fderiv ℂ K (a + z.1 0 • (z.2 - a)) u := by
      filter_upwards [han.eventually_analyticAt, hev] with z h1 h2 u
      have h3 := (hΦd (z.1 0) (z.2 - a) (analyticAt_transition h2.1 h2.2).differentiableAt).comp z.2
        ((hasFDerivAt_id z.2).sub_const a)
      exact fderiv_apply_inr h1.differentiableAt (h3.const_add (a + z.1 0 • (K a - a))) u
    exact {
      analyticAt := han
      form_eq := by
        filter_upwards [hfd, hev] with z h1 h2 u v
        rw [h1, h1, canonicalForm_fderiv_transition h2.1 h2.2]
      zero_iff := by
        filter_upwards [hev] with z h1
        have h2 : (Φ z).2 = (Φ₀ (z.1 0, z.2 - a)).2 := by simp [Φ, ha2, hKa2]
        rw [h2]
        rcases eq_or_ne (z.1 0) 0 with hs | hs
        · rw [hs, hΦ0, snd_eq_zero_iff hd hd0, Prod.snd_sub, ha2, sub_zero]
        · have h3 := transition_snd_eq_zero_iff h1.1 h1.2
          rw [hΦK, ← hK] at h3
          simpa [hKa2, ha2, hs] using h3
      eq_zero := fun q hq => eq_zero_of_fderiv_transition h₀ h₁ hc' hc (by
        rw [hfd.self_of_nhds, sub_self, smul_zero, add_zero] at hq
        exact hq) }
  obtain ⟨F, hF⟩ := (hΦ 0).exists_family h₀ h₁ hc'
  obtain ⟨hxF, hFe⟩ := hF.self_of_nhds
  have h1 := IsChange.eqvGen h₀ h₁ hc' isPreconnected_univ (fun t _ => hΦ t) (mem_univ fun _ => 1)
    (mem_univ 0) hc hxF (by
      filter_upwards [c'.toChart.open_source.mem_nhds hc'] with y hy
      have h2 := hΦK 1 (c'.toChart y - a)
      rw [one_smul, one_smul, add_sub_cancel] at h2
      simp only [Φ, one_smul, add_sub_cancel]
      exact (congrArg c.toChart (c'.toChart.left_inv hy).symm).trans h2) hFe
  -- from the derivative to the identity
  obtain ⟨T, Ψ, hT, hJ, hΨ, hΨ0, hΨ1, hΨt⟩ := exists_linear_family hd hd0
    fun q => eq_zero_of_fderiv_transition h₀ h₁ hc' hc
  let Φ' : Coord 1 × Coord n × Coord n → Coord n × Coord n := fun z => a + Ψ (z.1 0) (z.2 - a)
  have hΦ' : ∀ t : Coord 1, t 0 ∈ T → IsChange c' x Φ' t := fun t ht => by
    have han : AnalyticAt ℂ Φ' (t, a) :=
      analyticAt_const.add (((ContinuousLinearMap.id ℂ _).analyticAt_bilinear _).comp₂
        ((hΨ _ ht).comp_of_eq (hp _) rfl) (analyticAt_snd.sub analyticAt_const))
    have hfd : ∀ᶠ z : Coord 1 × Coord n × Coord n in 𝓝 (t, a), ∀ u, fderiv ℂ Φ' z (0, u) =
        Ψ (z.1 0) u := by
      filter_upwards [han.eventually_analyticAt] with z h1 u
      exact fderiv_apply_inr h1.differentiableAt (((Ψ (z.1 0)).hasFDerivAt.comp z.2
        ((hasFDerivAt_id z.2).sub_const a)).const_add a) u
    have hev : ∀ᶠ z : Coord 1 × Coord n × Coord n in 𝓝 (t, a), z.1 0 ∈ T :=
      (hp (t, a)).continuousAt.preimage_mem_nhds (hT.mem_nhds ht)
    exact {
      analyticAt := han
      form_eq := by
        filter_upwards [hfd, hev] with z h1 h2 u v
        rw [h1, h1, (hΨt _ h2).1]
      zero_iff := by
        filter_upwards [hev] with z h1
        have h2 := snd_eq_zero_iff (hΨt _ h1).1 (hΨt _ h1).2.1 (z.2 - a)
        simpa [Φ', ha2] using h2
      eq_zero := fun q hq => (hΨt _ ht).2.2 q (by
        rw [hfd.self_of_nhds] at hq
        exact hq) }
  let γ : unitInterval → Coord 1 := fun s _ => hJ.somePath s
  have h2 := IsChange.eqvGen h₀ h₁ hc' (isPreconnected_range (f := γ) (by fun_prop))
    (by rintro _ ⟨s, rfl⟩; exact hΦ' _ (hJ.somePath_mem s)) (mem_range_self 1) (mem_range_self 0)
    hxF hc' (hFe.trans (Eventually.of_forall fun y => by simp [Φ, Φ', γ, hΦ0, hΨ1]))
    (Eventually.of_forall fun y => by simp [Φ', γ, hΨ0])
  exact h1.trans _ _ _ h2

end Chain

end FurtherNotions.ChartChains

end
