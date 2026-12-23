/-
The product of the line with a three-dimensional bifold.
-/
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Stabiliser

/-!
# The product cylinder of a bifold

For a three-dimensional bifold on `(M, S)` the products of its charts with the windows of time
`ℝ`, `t < 0` and `t > 1` make `(ℝ × M, ℝ × S)` a four-dimensional bifold, whose chart domains are
convex if those of the bifold are.  Near each point a change of its charts keeps time and is a
change of charts of the bifold in space, constant in time.

## Main definitions

* `GaugeAnalysis.WebProductCylinder.atlas`, `GaugeAnalysis.WebProductCylinder.metric`: the product bifold
  and the product metric.

## Main results

* `GaugeAnalysis.WebProductCylinder.exists_box`: changes of charts near a point.
* `GaugeAnalysis.WebProductCylinder.convex_domain`, `GaugeAnalysis.WebProductCylinder.isOriented`: what
  the product keeps.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel

noncomputable section

namespace GaugeAnalysis.WebProductCylinder

/-- The space part of time and place. -/
@[simp] theorem spaceProj_joinTime (t : ℝ) (x : Coord 3) : spaceProj (joinTime t x) = x :=
  coord_ext fun _ => rfl

/-- The time of time and place. -/
@[simp] theorem joinTime_time (t : ℝ) (x : Coord 3) : joinTime t x 0 = t := rfl

/-- A point is its time and its place. -/
theorem joinTime_spaceProj (z : Coord 4) : joinTime (z 0) (spaceProj z) = z :=
  splitTime.left_inv z

/-- The sign changes of axes of space: they keep time and are sign changes in space. -/
theorem mem_signGroup_map {T : Finset (Fin 3)} {s : Fin 4 → ℤˣ} :
    s ∈ signGroup (T.map (Fin.succEmb 3)) ↔ s 0 = 1 ∧ (fun k => s k.succ) ∈ signGroup T := by
  constructor
  · rintro ⟨h, hp⟩
    have h0 : s 0 = 1 := h 0 (by simp [Fin.succ_ne_zero])
    refine ⟨h0, fun k hk => h k.succ (by simpa using hk), ?_⟩
    rwa [Fin.prod_univ_succ, h0, one_mul] at hp
  · rintro ⟨h0, h, hp⟩
    refine ⟨fun k hk => ?_, by rwa [Fin.prod_univ_succ, h0, one_mul]⟩
    cases k using Fin.cases with
    | zero => exact h0
    | succ k => exact h k (by simpa using hk)

/-- A sign change acts on space by its space part. -/
theorem spaceProj_signAct (s : Fin 4 → ℤˣ) (z : Coord 4) :
    spaceProj (signAct s z) = signAct (fun k => s k.succ) (spaceProj z) :=
  coord_ext fun k => by simp [spaceProj_apply]

/-- A sign change fixes a point exactly when it fixes time and place. -/
theorem signAct_eq_iff {s : Fin 4 → ℤˣ} (h0 : s 0 = 1) {z y : Coord 4} :
    y = signAct s z ↔ y 0 = z 0 ∧ spaceProj y = signAct (fun k => s k.succ) (spaceProj z) := by
  constructor
  · rintro rfl
    exact ⟨by simp [h0], spaceProj_signAct s z⟩
  · rintro ⟨h, h'⟩
    rw [← joinTime_spaceProj y, ← joinTime_spaceProj (signAct s z), h, h', spaceProj_signAct]
    simp [h0]

/-- The free points of axes of space are those free in space. -/
theorem isFree_map {T : Finset (Fin 3)} {z : Coord 4} :
    IsFree (T.map (Fin.succEmb 3)) z ↔ IsFree T (spaceProj z) := by
  constructor
  · intro h s hs hfix
    have hs' : (Fin.cons 1 s : Fin 4 → ℤˣ) ∈ signGroup (T.map (Fin.succEmb 3)) :=
      mem_signGroup_map.2 ⟨rfl, by simpa using hs⟩
    have h1 := h _ hs' ((signAct_eq_iff (s := (Fin.cons 1 s : Fin 4 → ℤˣ)) rfl).2
      ⟨rfl, by simpa using hfix.symm⟩).symm
    funext k
    simpa using congrFun h1 k.succ
  · intro h s hs hfix
    obtain ⟨h0, hs'⟩ := mem_signGroup_map.1 hs
    have h1 := h _ hs' ((signAct_eq_iff h0).1 hfix.symm).2.symm
    funext k
    cases k using Fin.cases with
    | zero => exact h0
    | succ k => exact congrFun h1 k

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  (A : BifoldAtlas 3 I M S)

/-- A chart of the product: time, and the chart at the place. -/
def chartMap (i : A.Index) (z : Coord 4) : ℝ × M := (z 0, A.chart i (spaceProj z))

variable {A} in
/-- A product chart is smooth over the free points. -/
theorem contMDiffAt_chartMap {i : A.Index} {z : Coord 4} (hz : spaceProj z ∈ A.domain i)
    (hf : IsFree (A.axes i) (spaceProj z)) :
    ContMDiffAt 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod I) ∞ (chartMap A i) z :=
  ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ)).contMDiff z).prodMk
    ((A.contMDiffAt_chart i _ hz hf).comp z (spaceProj.contDiff.contMDiff z))

variable {A} in
/-- The derivative of a product chart is bijective over the free points. -/
theorem bijective_mfderiv_chartMap {i : A.Index} {z : Coord 4} (hz : spaceProj z ∈ A.domain i)
    (hf : IsFree (A.axes i) (spaceProj z)) :
    Function.Bijective (mfderiv 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod I) (chartMap A i) z) := by
  let τ : Coord 4 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  let L : Coord 3 →L[ℝ] E := mfderiv 𝓘(ℝ, Coord 3) I (A.chart i) (spaceProj z)
  have hL : Function.Bijective L := A.bijective_mfderiv i _ hz hf
  have hA : MDifferentiableAt 𝓘(ℝ, Coord 3) I (A.chart i) (spaceProj z) :=
    (A.contMDiffAt_chart i _ hz hf).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, Coord 3) spaceProj z :=
    spaceProj.contDiff.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hτ : MDifferentiableAt 𝓘(ℝ, Coord 4) 𝓘(ℝ, ℝ) τ z :=
    τ.contDiff.contMDiff.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have e : (mfderiv 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod I) (chartMap A i) z :
      Coord 4 →L[ℝ] ℝ × E) = τ.prod (L.comp spaceProj) := by
    change mfderiv 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod I)
      (fun y => (τ y, (A.chart i ∘ spaceProj) y)) z = _
    rw [hτ.mfderiv_prod (hA.comp z hp), mfderiv_comp z hA hp, mfderiv_eq_fderiv,
      mfderiv_eq_fderiv, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
    rfl
  constructor
  · intro (v : Coord 4) (v' : Coord 4) h
    have h' : (τ.prod (L.comp spaceProj)) v = (τ.prod (L.comp spaceProj)) v' := e ▸ h
    have h1 : v 0 = v' 0 := congrArg Prod.fst h'
    have h2 : spaceProj v = spaceProj v' := hL.1 (congrArg Prod.snd h')
    refine ((joinTime_spaceProj v).symm.trans ?_).trans (joinTime_spaceProj v')
    rw [h1, h2]
  · rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hL.2 b
    refine ⟨joinTime a x, (DFunLike.congr_fun e (joinTime a x)).trans ?_⟩
    exact Prod.ext rfl ((congrArg L (spaceProj_joinTime a x)).trans hx)

/-- The product of the line with a bifold: the charts over all times, over those before `0` and
over those after `1`. -/
def atlas : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) (univ ×ˢ S) where
  Index := Option Bool × A.Index
  axes p := (A.axes p.2).map (Fin.succEmb 3)
  card_axes p := by simpa using A.card_axes p.2
  domain p := {z | z 0 ∈ window p.1 ∧ spaceProj z ∈ A.domain p.2}
  isOpen_domain p := ((isOpen_window p.1).preimage (PiLp.continuous_apply 2 _ 0)).inter
    ((A.isOpen_domain p.2).preimage spaceProj.continuous)
  stable_domain p s hs z hz := by
    obtain ⟨h0, hs'⟩ := mem_signGroup_map.1 hs
    refine ⟨?_, ?_⟩
    · simpa [h0] using hz.1
    · rw [spaceProj_signAct]
      exact A.stable_domain p.2 _ hs' hz.2
  chart p := chartMap A p.2
  continuousOn_chart p := (PiLp.continuous_apply 2 _ 0).continuousOn.prodMk
    ((A.continuousOn_chart p.2).comp spaceProj.continuous.continuousOn fun _ hz => hz.2)
  isOpen_image p U hU hUd := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    have hW : IsOpen (splitTime '' U) := splitTime.isOpenMap U hU
    obtain ⟨J, V, hJ, hV, hzJ, hzV, hsub⟩ :=
      isOpen_prod_iff.1 hW (z 0) (spaceProj z) ⟨z, hz, rfl⟩
    have hVd : V ⊆ A.domain p.2 := fun y hy => by
      obtain ⟨q, hq, he⟩ := hsub (show (z 0, y) ∈ J ×ˢ V from ⟨hzJ, hy⟩)
      exact (show spaceProj q = y from congrArg Prod.snd he) ▸ (hUd hq).2
    refine mem_of_superset ((hJ.prod (A.isOpen_image p.2 V hV hVd)).mem_nhds
      ⟨hzJ, mem_image_of_mem _ hzV⟩) ?_
    rintro ⟨t, m⟩ ⟨ht, y, hy, hm⟩
    obtain ⟨q, hq, he⟩ := hsub (show (t, y) ∈ J ×ˢ V from ⟨ht, hy⟩)
    refine ⟨q, hq, Prod.ext (show q 0 = t from congrArg Prod.fst he) ?_⟩
    change A.chart p.2 (spaceProj q) = m
    rw [show spaceProj q = y from congrArg Prod.snd he]
    exact hm
  chart_eq_iff p x hx y hy := by
    constructor
    · intro h
      obtain ⟨s, hs, e⟩ := (A.chart_eq_iff p.2 _ hx.2 _ hy.2).1 (congrArg Prod.snd h)
      refine ⟨Fin.cons 1 s, mem_signGroup_map.2 ⟨rfl, by simpa using hs⟩, ?_⟩
      exact (signAct_eq_iff (s := (Fin.cons 1 s : Fin 4 → ℤˣ)) rfl).2
        ⟨(congrArg Prod.fst h).symm, by simpa using e⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨h0, hs'⟩ := mem_signGroup_map.1 hs
      refine Prod.ext (by simp [chartMap, h0]) ?_
      exact (A.chart_eq_iff p.2 _ hx.2 _ hy.2).2 ⟨_, hs', spaceProj_signAct s x⟩
  chart_mem_iff p x hx := by
    rw [isFree_map, ← A.chart_mem_iff p.2 _ hx.2]
    simp [chartMap]
  exists_chart q := by
    obtain ⟨i, x, hx, e⟩ := A.exists_chart q.2
    exact ⟨(none, i), joinTime q.1 x, ⟨trivial, by simpa using hx⟩,
      Prod.ext rfl (by simpa [chartMap] using e)⟩
  contMDiffAt_chart p z hz hf := contMDiffAt_chartMap hz.2 (isFree_map.1 hf)
  bijective_mfderiv p z hz hf := bijective_mfderiv_chartMap hz.2 (isFree_map.1 hf)
  exists_lift p q x hx y hy h := by
    obtain ⟨V, φ, hV, hxV, hVd, hφx, hm, hφ, hc⟩ :=
      A.exists_lift p.2 q.2 _ hx.2 _ hy.2 (congrArg Prod.snd h)
    have hxy : x 0 = y 0 := congrArg Prod.fst h
    refine ⟨{r | r 0 ∈ window p.1 ∧ r 0 ∈ window q.1 ∧ spaceProj r ∈ V},
      fun r => joinTime (r 0) (φ (spaceProj r)), ?_, ⟨hx.1, hxy ▸ hy.1, hxV⟩,
      fun r hr => ⟨hr.1, hVd hr.2.2⟩, ?_, fun r hr => ⟨hr.2.1, ?_⟩, ?_, fun r hr => ?_⟩
    · exact ((isOpen_window _).preimage (PiLp.continuous_apply 2 _ 0)).inter
        (((isOpen_window _).preimage (PiLp.continuous_apply 2 _ 0)).inter
          (hV.preimage spaceProj.continuous))
    · change joinTime (x 0) (φ (spaceProj x)) = y
      rw [hφx, hxy, joinTime_spaceProj]
    · rw [spaceProj_joinTime]
      exact hm hr.2.2
    · exact contDiff_joinTime.comp_contDiffOn ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2)
        (E := fun _ : Fin 4 => ℝ)).contDiffOn.prodMk
          (hφ.comp spaceProj.contDiff.contDiffOn fun r hr => hr.2.2))
    · refine Prod.ext rfl ?_
      change A.chart q.2 (spaceProj (joinTime (r 0) (φ (spaceProj r)))) = _
      rw [spaceProj_joinTime]
      exact hc _ hr.2.2

/-- The product has convex chart domains if the bifold has. -/
theorem convex_domain (h : ∀ i, Convex ℝ (A.domain i)) (p : (atlas A).Index) :
    Convex ℝ ((atlas A).domain p) := by
  have hw : Convex ℝ (window p.1) := by
    rcases p.1 with _ | (_ | _)
    exacts [convex_univ, convex_Iio 0, convex_Ioi 1]
  exact ((hw.linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap)).inter
    ((h p.2).linear_preimage spaceProj.toLinearMap)

variable {A}

/-- At each time a change of the product charts gives a change of the charts of space. -/
theorem isLift_slice {p q : (atlas A).Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (h : (atlas A).IsLift p q U ψ) (t : ℝ) :
    A.IsLift p.2 q.2 {y | joinTime t y ∈ U} fun y => spaceProj (ψ (joinTime t y)) := by
  have hj : ContDiff ℝ ∞ fun y : Coord 3 => joinTime t y :=
    contDiff_joinTime.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨h.1.preimage hj.continuous, fun y hy => ?_, fun y hy => (h.2.2.1 hy).2,
    spaceProj.contDiff.comp_contDiffOn (h.2.2.2.1.comp hj.contDiffOn fun _ hy => hy),
    fun y hy => ?_⟩
  · simpa using (h.2.1 hy).2
  · exact (congrArg Prod.snd (h.2.2.2.2 _ hy)).trans (by simp [atlas, chartMap])

/-- A change of the product charts keeps time. -/
theorem lift_time {p q : (atlas A).Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (h : (atlas A).IsLift p q U ψ) {r : Coord 4} (hr : r ∈ U) : ψ r 0 = r 0 :=
  congrArg Prod.fst (h.2.2.2.2 r hr)

/-- Near each point a change of the product charts is one of space, constant in time. -/
theorem exists_box {p q : (atlas A).Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (h : (atlas A).IsLift p q U ψ) {r : Coord 4} (hr : r ∈ U) :
    ∃ (J : Set ℝ) (V : Set (Coord 3)), IsOpen J ∧ IsOpen V ∧ r 0 ∈ J ∧ spaceProj r ∈ V ∧
      ∀ t ∈ J, ∀ y ∈ V, joinTime t y ∈ U ∧
        ψ (joinTime t y) = joinTime t (spaceProj (ψ (joinTime (r 0) y))) := by
  obtain ⟨J, V, hJ, hV, hrJ, hrV, hsub⟩ :=
    isOpen_prod_iff.1 (splitTime.isOpenMap U h.1) (r 0) (spaceProj r) ⟨r, hr, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ _ hrJ
  have hmem : ∀ t ∈ Metric.ball (r 0) ε, ∀ y ∈ V, joinTime t y ∈ U := fun t ht y hy => by
    obtain ⟨q', hq', he⟩ := hsub (show (t, y) ∈ J ×ˢ V from ⟨hball ht, hy⟩)
    obtain rfl := congrArg Prod.fst he
    obtain rfl := congrArg Prod.snd he
    exact (joinTime_spaceProj q').symm ▸ hq'
  refine ⟨Metric.ball (r 0) ε, V, Metric.isOpen_ball, hV, Metric.mem_ball_self hε, hrV,
    fun t ht y hy => ⟨hmem t ht y hy, ?_⟩⟩
  set f : ℝ → Coord 3 := fun s => spaceProj (ψ (joinTime s y)) with hf
  have hcont : ContinuousOn f (Metric.ball (r 0) ε) :=
    spaceProj.continuous.comp_continuousOn (h.2.2.2.1.continuousOn.comp
      (contDiff_joinTime.comp (contDiff_id.prodMk contDiff_const)).continuous.continuousOn
      fun s hs => hmem s hs y hy)
  let F : Set (Coord 3) := (fun s => signAct s (f (r 0))) '' signGroup (A.axes q.2)
  have hF : F.Finite := (Set.toFinite _).image _
  have hto : MapsTo f (Metric.ball (r 0) ε) F := fun s hs => by
    have e0 := (isLift_slice h (r 0)).2.2.2.2 y (hmem _ (Metric.mem_ball_self hε) y hy)
    have e1 := (isLift_slice h s).2.2.2.2 y (hmem s hs y hy)
    obtain ⟨σ, hσ, e⟩ := (A.chart_eq_iff q.2 _
      ((isLift_slice h (r 0)).2.2.1 (hmem _ (Metric.mem_ball_self hε) y hy)) _
      ((isLift_slice h s).2.2.1 (hmem s hs y hy))).1 (e0.trans e1.symm)
    exact ⟨σ, hσ, e.symm⟩
  have e : f t = f (r 0) :=
    (convex_ball (r 0) ε).isPreconnected.constant_of_mapsTo hF.isDiscrete hcont hto ht
      (Metric.mem_ball_self hε)
  calc ψ (joinTime t y) = joinTime (ψ (joinTime t y) 0) (f t) := (joinTime_spaceProj _).symm
    _ = joinTime t (f (r 0)) := by rw [lift_time h (hmem t ht y hy), joinTime_time, e]

/-- A map of space, constant in time: its Jacobian. -/
theorem jacobian_joinTime {φ : Coord 3 → Coord 3} {z : Coord 4}
    (h : DifferentiableAt ℝ φ (spaceProj z)) :
    jacobian (fun q => joinTime (q 0) (φ (spaceProj q))) z =
      blockOne (jacobian φ (spaceProj z)) := by
  have h0 : HasFDerivAt (fun q : Coord 4 => q 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) : Coord 4 →L[ℝ] ℝ) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
  have hs := h.hasFDerivAt.comp z spaceProj.hasFDerivAt
  have hψ : DifferentiableAt ℝ (fun q => joinTime (q 0) (φ (spaceProj q))) z :=
    (contDiff_joinTime.differentiable (by simp) _).comp z
      (h0.differentiableAt.prodMk hs.differentiableAt)
  ext ν μ
  have hν := (EuclideanSpace.proj (𝕜 := ℝ) ν).hasFDerivAt.comp z hψ.hasFDerivAt
  rw [jacobian, Matrix.of_apply]
  cases ν using Fin.cases with
  | zero =>
    refine (DFunLike.congr_fun (hν.unique h0) (EuclideanSpace.single μ (1 : ℝ))).trans ?_
    cases μ using Fin.cases <;> simp [blockOne]
  | succ k =>
    refine (DFunLike.congr_fun (hν.unique ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hs))
      (EuclideanSpace.single μ (1 : ℝ))).trans ?_
    cases μ using Fin.cases with
    | zero =>
      simp [show spaceProj (EuclideanSpace.single 0 (1 : ℝ)) = 0 from coord_ext fun l => by
        simp [spaceProj_apply], blockOne]
    | succ m =>
      simp [show spaceProj (EuclideanSpace.single m.succ (1 : ℝ)) = EuclideanSpace.single m 1 from
        coord_ext fun l => by simp [spaceProj_apply, Fin.succ_inj], blockOne, jacobian]

/-- The Jacobian of a change of product charts is that of space next to a unit of time. -/
theorem jacobian_lift {p q : (atlas A).Index} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (h : (atlas A).IsLift p q U ψ) {r : Coord 4} (hr : r ∈ U) :
    jacobian ψ r =
      blockOne (jacobian (fun y => spaceProj (ψ (joinTime (r 0) y))) (spaceProj r)) := by
  obtain ⟨J, V, hJ, hV, hrJ, hrV, hbox⟩ := exists_box h hr
  have hφ := isLift_slice h (r 0)
  have hd : DifferentiableAt ℝ (fun y => spaceProj (ψ (joinTime (r 0) y))) (spaceProj r) :=
    (hφ.2.2.2.1.contDiffAt (hφ.1.mem_nhds (hbox _ hrJ _ hrV).1)).differentiableAt (by simp)
  rw [← jacobian_joinTime hd]
  have e : ψ =ᶠ[𝓝 r] fun q => joinTime (q 0) (spaceProj (ψ (joinTime (r 0) (spaceProj q)))) := by
    filter_upwards [(hJ.preimage (PiLp.continuous_apply 2 _ (0 : Fin 4))).mem_nhds hrJ,
      (hV.preimage spaceProj.continuous).mem_nhds hrV] with z hz hz'
    have := (hbox _ hz _ hz').2
    rwa [joinTime_spaceProj] at this
  simp only [jacobian, e.fderiv_eq]

/-- The product of an oriented bifold with the line is oriented. -/
theorem isOriented (h : A.IsOriented) : (atlas A).IsOriented := fun p q U ψ hl r hr => by
  rw [jacobian_lift hl hr, det_blockOne]
  exact h _ _ _ _ (isLift_slice hl (r 0)) _ ((joinTime_spaceProj r).symm ▸ hr)

/-- A positive definite matrix of space next to a unit of time is positive definite. -/
theorem posDef_blockOne {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.PosDef) :
    (blockOne G).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, blockOne_transpose]
    exact congrArg blockOne hG.1
  · have e : star v ⬝ᵥ (blockOne G).mulVec v =
        v 0 ^ 2 + star (v ∘ Fin.succ) ⬝ᵥ G.mulVec (v ∘ Fin.succ) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ (n := 3), blockOne, sq]
    rw [e]
    by_cases h0 : v ∘ Fin.succ = 0
    · have : v 0 ≠ 0 := fun e0 => hv (funext fun k => by
        cases k using Fin.cases
        exacts [e0, congrFun h0 _])
      rw [h0]
      simpa using sq_pos_of_ne_zero this
    · have := hG.dotProduct_mulVec_pos h0
      positivity

/-- The product metric. -/
def metric (g : BifoldMetric A) : BifoldMetric (atlas A) where
  gram p z := blockOne (g.gram p.2 (spaceProj z))
  contDiffOn_gram p μ ν := by
    cases μ using Fin.cases <;> cases ν using Fin.cases <;>
      simp only [blockOne, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (g.contDiffOn_gram p.2 _ _).comp spaceProj.contDiff.contDiffOn fun _ hz => hz.2
  posDef_gram p z hz := posDef_blockOne (g.posDef_gram p.2 _ hz.2)
  gram_lift p q U ψ hl r hr := by
    have hr' : joinTime (r 0) (spaceProj r) ∈ U := (joinTime_spaceProj r).symm ▸ hr
    have key := g.gram_lift _ _ _ _ (isLift_slice hl (r 0)) (spaceProj r) hr'
    simp only [joinTime_spaceProj] at key
    rw [jacobian_lift hl hr, blockOne_transpose, blockOne_mul, blockOne_mul]
    exact congrArg blockOne key

end GaugeAnalysis.WebProductCylinder

end
