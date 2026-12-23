/-
Charts in an embedded symplectic manifold from charts in the normed space.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Embedded

/-!
# Charts in an embedded symplectic manifold from charts in the normed space
-/

open Topology Set Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer

open FarTopology.SkeinFloer (PairData ChartFamily zeroSection coordGradient projectionRatio)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : PairData V}
  {A : LagrangianPair L.halfDim} {ι : A.ambient → V} {s₀ : ∀ x, A.fst.spin.fibre x}
  {s₁ : ∀ x, A.snd.spin.fibre x} (H : IsEmbeddedPair (L := L) ι s₀ s₁)
  (c : ChartFamily L) [Nonempty A.ambient] [CompleteSpace V]

/-- The charts in the normed space, as maps to the manifold. -/
def liftMap (ι : A.ambient → V) (x : Coord c.paramDim × Coord L.halfDim × Coord L.halfDim) :
    A.ambient :=
  Function.invFun ι (c.map x)

variable {x : Coord c.paramDim × Coord L.halfDim × Coord L.halfDim}

omit [CompleteSpace V] in
include H in
theorem apply_liftMap (hx : x ∈ c.domain) : ι (liftMap c ι x) = c.map x :=
  Function.invFun_eq (H.range_eq.symm ▸ c.mem_ambient x hx : c.map x ∈ range ι)

include H in
theorem contMDiffAt_liftMap (hx : x ∈ c.domain) :
    ContMDiffAt 𝓘(ℂ, Coord c.paramDim × Coord L.halfDim × Coord L.halfDim)
      𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) ω (liftMap c ι) x := by
  have e : ι ∘ liftMap c ι =ᶠ[𝓝 x] c.map :=
    eventually_of_mem (c.isOpen_domain.mem_nhds hx) fun _ hy => apply_liftMap H c hy
  refine (ContMDiffAt.iff_comp_isImmersionAt
    (H.isSmoothEmbedding.isImmersion.isImmersionAt _)).2 ⟨?_, ?_⟩
  · rw [H.isSmoothEmbedding.isEmbedding.isInducing.continuousAt_iff]
    exact (c.analyticOn_map x hx).continuousAt.congr e.symm
  · exact (c.analyticOn_map x hx).contDiffAt.contMDiffAt.congr_of_eventuallyEq e

include H in
theorem mfderiv_liftMap (hx : x ∈ c.domain)
    (w : Coord c.paramDim × Coord L.halfDim × Coord L.halfDim) :
    mfderiv 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, V) ι (liftMap c ι x)
        (mfderiv 𝓘(ℂ, Coord c.paramDim × Coord L.halfDim × Coord L.halfDim)
          𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) (liftMap c ι) x w) = fderiv ℂ c.map x w := by
  have e : ι ∘ liftMap c ι =ᶠ[𝓝 x] c.map :=
    eventually_of_mem (c.isOpen_domain.mem_nhds hx) fun _ hy => apply_liftMap H c hy
  rw [← mfderiv_eq_fderiv, ← e.mfderiv_eq, mfderiv_comp x
    (H.isSmoothEmbedding.contMDiff.mdifferentiable (by simp) _)
    ((contMDiffAt_liftMap H c hx).mdifferentiableAt (by simp))]
  rfl

include H in
theorem contMDiffAt_slice (t : Coord c.paramDim) {a : Coord L.halfDim × Coord L.halfDim}
    (ha : (t, a) ∈ c.domain) : ContMDiffAt 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim)
      𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) ω (fun a => liftMap c ι (t, a)) a :=
  (contMDiffAt_liftMap H c ha).comp a (f := fun a => (t, a))
    (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt

include H in
theorem mfderiv_slice (t : Coord c.paramDim) {a : Coord L.halfDim × Coord L.halfDim}
    (ha : (t, a) ∈ c.domain) (u : Coord L.halfDim × Coord L.halfDim) :
    mfderiv 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, V) ι (liftMap c ι (t, a))
        (mfderiv 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim)
          𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) (fun a => liftMap c ι (t, a)) a u) =
      fderiv ℂ c.map (t, a) (0, u) := by
  have hp : HasMFDerivAt 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim)
      𝓘(ℂ, Coord c.paramDim × Coord L.halfDim × Coord L.halfDim) (fun b => (t, b)) a
      (ContinuousLinearMap.inr ℂ (Coord c.paramDim) (Coord L.halfDim × Coord L.halfDim)) :=
    (hasFDerivAt_prodMk_right t a).hasMFDerivAt
  have h := (((contMDiffAt_liftMap H c ha).mdifferentiableAt (by simp)).hasMFDerivAt.comp
    (f := fun b => (t, b)) a hp).mfderiv
  rw [← mfderiv_liftMap H c ha (0, u)]
  exact congrArg _ (congrArg (fun f : (Coord L.halfDim × Coord L.halfDim) →L[ℂ]
    (Coord L.halfDim × Coord L.halfDim) => f u) h)

include H in
/-- The charts are immersions, being symplectic. -/
theorem injective_mfderiv_slice (t : Coord c.paramDim) {a : Coord L.halfDim × Coord L.halfDim}
    (ha : (t, a) ∈ c.domain) : Function.Injective
      (mfderiv 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim)
        (fun a => liftMap c ι (t, a)) a) := by
  refine (injective_iff_map_eq_zero _).2 fun (u : Coord L.halfDim × Coord L.halfDim) hu => ?_
  have h0 : fderiv ℂ c.map (t, a) (0, u) = 0 :=
    (mfderiv_slice H c t ha u).symm.trans ((congrArg _ hu).trans (map_zero _))
  have h : ∀ b : Coord L.halfDim × Coord L.halfDim,
      ∑ i, (u.2 i * b.1 i - b.2 i * u.1 i) = 0 := fun b => by
    rw [← c.form_eq _ ha u b, h0, map_zero, LinearMap.zero_apply]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · show u.1 i = 0
    simpa [Pi.single_apply] using h (0, Pi.single i 1)
  · show u.2 i = 0
    simpa [Pi.single_apply] using h (Pi.single i 1, 0)

/-- The coordinates of a chart with both the point and its projection in the domain. -/
def sliceDomain (t : Coord c.paramDim) : Set (Coord L.halfDim × Coord L.halfDim) :=
  {a | (t, a) ∈ c.domain ∧ (t, a.1, 0) ∈ c.domain}

omit [CompleteSpace V] in
theorem isOpen_setOf_sliceDomain :
    IsOpen {x : Coord c.paramDim × Coord L.halfDim × Coord L.halfDim | x.2 ∈ sliceDomain c x.1} :=
  c.isOpen_domain.inter (c.isOpen_domain.preimage
    (f := fun x : Coord c.paramDim × Coord L.halfDim × Coord L.halfDim => (x.1, x.2.1, 0))
    (by fun_prop))

include H in
theorem exists_toChart (t : Coord c.paramDim) :
    ∃ e : OpenPartialHomeomorph A.ambient (Coord L.halfDim × Coord L.halfDim),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) ω A.ambient ∧
        e.target = sliceDomain c t ∧ ⇑e.symm = fun a => liftMap c ι (t, a) :=
  exists_chart ((isOpen_setOf_sliceDomain c).preimage (f := fun a => (t, a)) (by fun_prop))
    (fun a ha => (contMDiffAt_slice H c t ha.1).contMDiffWithinAt)
    (fun a ha b hb h => c.injective t a b ha.1 hb.1 (by
      rw [← apply_liftMap H c ha.1, ← apply_liftMap H c hb.1]; exact congrArg ι h))
    fun a ha => injective_mfderiv_slice H c t ha.1

/-- The chart of the manifold. -/
def toChart (t : Coord c.paramDim) :
    OpenPartialHomeomorph A.ambient (Coord L.halfDim × Coord L.halfDim) :=
  (exists_toChart H c t).choose

theorem toChart_target (t : Coord c.paramDim) : (toChart H c t).target = sliceDomain c t :=
  (exists_toChart H c t).choose_spec.2.1

theorem toChart_symm (t : Coord c.paramDim) (a : Coord L.halfDim × Coord L.halfDim) :
    (toChart H c t).symm a = liftMap c ι (t, a) :=
  congrFun (exists_toChart H c t).choose_spec.2.2 a

theorem toChart_mem (t : Coord c.paramDim) {y : A.ambient} (hy : y ∈ (toChart H c t).source) :
    toChart H c t y ∈ sliceDomain c t :=
  toChart_target H c t ▸ (toChart H c t).map_source hy

theorem map_toChart (t : Coord c.paramDim) {y : A.ambient} (hy : y ∈ (toChart H c t).source) :
    c.map (t, toChart H c t y) = ι y := by
  rw [← apply_liftMap H c (toChart_mem H c t hy).1, ← toChart_symm H c, (toChart H c t).left_inv hy]

theorem fderiv_map_toChart (t : Coord c.paramDim) {y : A.ambient} (hy : y ∈ (toChart H c t).source)
    (v : TangentSpace 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) y) :
    fderiv ℂ c.map (t, toChart H c t y) (0, mfderiv 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim)
      𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) (toChart H c t) y v) =
      mfderiv 𝓘(ℂ, Coord L.halfDim × Coord L.halfDim) 𝓘(ℂ, V) ι y v := by
  have h₁ := ((contMDiffAt_of_mem_maximalAtlas (exists_toChart H c t).choose_spec.1
    hy).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ : HasFDerivAt (fun a => c.map (t, a)) _ (toChart H c t y) :=
    ((c.analyticOn_map _ (toChart_mem H c t hy).1).differentiableAt.hasFDerivAt).comp _
      (hasFDerivAt_prodMk_right t (toChart H c t y))
  have e : (fun a => c.map (t, a)) ∘ toChart H c t =ᶠ[𝓝 y] ι :=
    eventually_of_mem ((toChart H c t).open_source.mem_nhds hy) fun _ hz => map_toChart H c t hz
  have h₃ := (h₂.hasMFDerivAt.comp (f := toChart H c t) y h₁).mfderiv
  rw [e.mfderiv_eq] at h₃
  exact (congrArg (fun f : (Coord L.halfDim × Coord L.halfDim) →L[ℂ] V => f v) h₃).symm

omit [Nonempty A.ambient] [CompleteSpace V] in
theorem differential_gen {t : Coord c.paramDim} {q : Coord L.halfDim}
    (h : (t, q) ∈ zeroSection c.domain) :
    differential (fun q => c.gen (t, q)) q = coordGradient c.gen (t, q) := by
  have h' := (c.analyticOn_gen _ h).differentiableAt.hasFDerivAt.comp q
    (hasFDerivAt_prodMk_right t q)
  funext i
  have e : fderiv ℂ (fun q => c.gen (t, q)) q = _ := h'.fderiv
  simp [differential, coordGradient, e]

/-- A chart of the pair in the manifold. -/
def toLZeroChart (t : Coord c.paramDim) : LZeroChart A where
  iso := toChart H c t
  potential q := c.gen (t, q)
  iso_mem_maximalAtlas := (exists_toChart H c t).choose_spec.1
  iso_form_eq x hx v w := by
    rw [H.form_eq, ← fderiv_map_toChart H c t hx, ← fderiv_map_toChart H c t hx,
      ← map_toChart H c t hx]
    exact c.form_eq _ (toChart_mem H c t hx).1 _ _
  iso_zero_mem a ha := by
    rw [toChart_target] at ha ⊢
    exact ⟨ha.2, ha.2⟩
  iso_analyticOn q hq := by
    have hq' : (q, 0) ∈ sliceDomain c t := toChart_target H c t ▸ hq
    exact AnalyticAt.comp (f := fun q => (t, q)) (c.analyticOn_gen _ hq'.1)
      (analyticAt_const.prod analyticAt_id)
  iso_graph_mem q hq := by
    rw [toChart_target] at hq ⊢
    rw [differential_gen c hq.1]
    exact ⟨c.graph_mem (t, q) hq.1, hq.1⟩
  iso_mem_fst_iff x hx := by
    rw [H.mem_fst_iff, ← map_toChart H c t hx]
    exact c.mem_fst_iff _ _ _ (toChart_mem H c t hx).1
  iso_mem_snd_iff x hx := by
    have h := toChart_mem H c t hx
    rw [H.mem_snd_iff, ← map_toChart H c t hx, differential_gen c h.2]
    exact (c.mem_snd_iff _ _ _ h.1).trans (and_iff_right h.2)

/-- The function of the chart vanishes at its critical points. -/
theorem toLZeroChart_toChart (t : Coord c.paramDim) :
    (toLZeroChart H c t).toChart = toChart H c t :=
  (toLZeroChart H c t).toChart_eq_iso fun q hq h => by
    have hq' : (q, 0) ∈ sliceDomain c t := toChart_target H c t ▸ hq
    exact c.gen_eq_zero _ hq'.1 (differential_gen c hq'.1 ▸ h)

theorem toLZeroChart_source (t : Coord c.paramDim) :
    (toLZeroChart H c t).toChart.source = (toChart H c t).source := by
  rw [toLZeroChart_toChart]

theorem toLZeroChart_target (t : Coord c.paramDim) :
    (toLZeroChart H c t).toChart.target = sliceDomain c t := by
  rw [toLZeroChart_toChart, toChart_target]

/-- A family of charts of the pair in the manifold. -/
def toLZeroChartFamily : LZeroChartFamily A c.paramDim := by
  refine ⟨toLZeroChart H c, ?_, fun x hx => ?_, fun z hz => ?_⟩
  · convert isOpen_setOf_sliceDomain c using 3 with x
    exact Set.ext_iff.1 (toLZeroChart_target H c x.1) x.2
  · have hx' : x.2 ∈ sliceDomain c x.1 := toLZeroChart_target H c x.1 ▸ hx
    have e : (fun x : Coord c.paramDim × Coord L.halfDim × Coord L.halfDim =>
        (toLZeroChart H c x.1).toChart.symm x.2) = liftMap c ι :=
      funext fun x => toChart_symm H c x.1 x.2
    rw [e]
    exact (contMDiffAt_liftMap H c hx'.1).contMDiffWithinAt
  · have hz' : (z.2, 0) ∈ sliceDomain c z.1 := toLZeroChart_target H c z.1 ▸ hz
    exact c.analyticOn_gen z hz'.1

/-- The base does not change. -/
theorem mem_base_iff {z : Coord c.paramDim × Coord L.halfDim} :
    z ∈ (toLZeroChartFamily H c).base ↔ z ∈ zeroSection c.domain := by
  show (z.2, 0) ∈ (toLZeroChart H c z.1).toChart.target ↔ _
  rw [toLZeroChart_target]
  exact and_self_iff

theorem comp_point_eq {x : Coord c.paramDim × Coord L.halfDim × Coord L.halfDim}
    (hx : x ∈ c.domain) : ι ((toLZeroChartFamily H c).point x) = c.map x :=
  (congrArg ι (toChart_symm H c x.1 x.2)).trans (apply_liftMap H c hx)

theorem fderiv_comp_point_eq {x : Coord c.paramDim × Coord L.halfDim × Coord L.halfDim}
    (hx : x ∈ c.domain) :
    fderiv ℂ (ι ∘ (toLZeroChartFamily H c).point) x = fderiv ℂ c.map x :=
  Filter.EventuallyEq.fderiv_eq
    (eventually_of_mem (c.isOpen_domain.mem_nhds hx) fun _ hy => comp_point_eq H c hy)

theorem projectionRatio_eq {z : Coord c.paramDim × Coord L.halfDim}
    (hz : z ∈ zeroSection c.domain) :
    projectionRatio L c.map c.gen z =
      projectionRatio L (ι ∘ (toLZeroChartFamily H c).point) c.gen z := by
  rw [projectionRatio, projectionRatio, fderiv_comp_point_eq H c hz,
    fderiv_comp_point_eq H c (c.graph_mem z hz), Function.comp_apply, Function.comp_apply,
    comp_point_eq H c hz, comp_point_eq H c (c.graph_mem z hz)]

variable {c} in
theorem isRestriction_toLZeroChart {c' : ChartFamily L} (g : ChartFamily.Hom c' c)
    (t : Coord c'.paramDim) :
    (toLZeroChart H c' t).IsRestriction (toLZeroChart H c (g.param t)) := by
  have h : ∀ y ∈ (toChart H c' t).source, y = (toChart H c (g.param t)).symm (toChart H c' t y) ∧
      toChart H c' t y ∈ (toChart H c (g.param t)).target := fun y hy => by
    have hy' := toChart_mem H c' t hy
    refine ⟨?_, toChart_target H c (g.param t) ▸ ⟨g.mem_domain _ hy'.1, g.mem_domain _ hy'.2⟩⟩
    refine H.isSmoothEmbedding.isEmbedding.injective ?_
    rw [toChart_symm, apply_liftMap H c (g.mem_domain _ hy'.1), ← map_toChart H c' t hy]
    exact g.map_eq _ hy'.1
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun q hq => ?_⟩
  · obtain ⟨e, he⟩ := h y (toLZeroChart_source H c' t ▸ hy)
    rw [toLZeroChart_source, e]
    exact (toChart H c (g.param t)).map_target he
  · obtain ⟨e, he⟩ := h y (toLZeroChart_source H c' t ▸ hy)
    exact ((toChart H c (g.param t)).right_inv he).symm.trans (congrArg _ e.symm)
  · have hq' : (q, 0) ∈ sliceDomain c' t := toLZeroChart_target H c' t ▸ hq
    exact g.gen_eq (t, q) hq'.1

variable {c} in
/-- The map of families of charts in the manifold of a map of families. -/
def toHom {c' : ChartFamily L} (g : ChartFamily.Hom c' c) :
    (toLZeroChartFamily H c').Hom (toLZeroChartFamily H c) := by
  refine ⟨g.param, fun t => ?_, isRestriction_toLZeroChart H g⟩
  rintro ⟨y, hy⟩
  exact AnalyticAt.comp (f := fun s => (s, toChart H c' t y)) (g := fun x => g.param x.1)
    (g.analyticOn_param _ (toChart_mem H c' t (toLZeroChart_source H c' t ▸ hy)).1)
    (analyticAt_id.prod analyticAt_const)

variable {j : L.intersection → A.ambient} (hj : IsIntersection A j) (hι : ∀ x, ι (j x) = x.1)

include hι in
/-- The functions of a family of charts do not change. -/
theorem embeddedDatum_eq : embeddedDatum L c =
    manifoldDatum hj s₀ s₁ ⟨c.paramDim, toLZeroChartFamily H c⟩ := by
  refine Datum.mk_eq (Set.ext fun z => (mem_base_iff H c).symm) (fun z h h' => ?_)
    (fun z h h' => rfl) (fun z h h' => ?_) fun z h h' k k' => ?_
  · exact (congrArg (· = 0) (differential_gen c h)).symm.to_iff
  · exact (projectionRatio_eq H c h).trans ((toLZeroChartFamily H c).ratio_eq H ⟨z, h'⟩).symm
  · refine Subtype.ext (Eq.trans ?_ (hι _))
    rw [(toLZeroChartFamily H c).apply_toIntersection hj]
    exact (comp_point_eq H c h).symm

end FurtherTheory.LagrangianFloer

end
