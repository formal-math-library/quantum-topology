/-
Flow atlases of co-oriented foliations.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.TautFoliation.Atlas.Box

/-!
# The flow atlas of a foliation

A co-oriented foliation of a closed oriented three-manifold with a continuous field of tangent
planes has a flow atlas: a smooth flow across the leaves gives the coordinates in the leaves, and
the foliation gives the transverse ones.

## Main results

* `FurtherProofs.TautFoliation.exists_isFlowAtlas`
-/

open Set Filter Topology.Pseudogroup
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {Θ : ℝ → M → M} {o : Manifold.Orientation (𝓡 3) M}
  {w : _root_.Orientation ℝ (Plane × ℝ) (Fin (Module.finrank ℝ (Plane × ℝ)))}
  {e e' : PartialDiffeomorph 𝓘(ℝ, Plane × ℝ) (𝓡 3) (Plane × ℝ) M ∞} {σ σ' : Plane → M}

/-- The determinant of a block triangular map of `E × ℝ` whose last block is one has the sign of the
determinant of the first block. -/
theorem det_pos_of_eq_prod {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {D : E × ℝ →ₗ[ℝ] E × ℝ} {A : E →ₗ[ℝ] E} {b : E →ₗ[ℝ] ℝ}
    (hD : ∀ v, D v = (A v.1, b v.1 + v.2)) (h : 0 < LinearMap.det D) : 0 < LinearMap.det A := by
  let S : E × ℝ →ₗ[ℝ] E × ℝ :=
    (LinearMap.fst ℝ E ℝ).prod (((1 / 2 : ℝ) • b) ∘ₗ LinearMap.fst ℝ E ℝ + LinearMap.snd ℝ E ℝ)
  have h1 : D = (A.prodMap LinearMap.id) ∘ₗ (S ∘ₗ S) := LinearMap.ext fun v => by
    rw [hD]
    refine Prod.ext rfl ?_
    change b v.1 + v.2 = (1 / 2 : ℝ) • b v.1 + ((1 / 2 : ℝ) • b v.1 + v.2)
    simp only [smul_eq_mul]
    ring
  rw [h1, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id,
    mul_one] at h
  exact pos_of_mul_pos_left h (mul_self_nonneg _)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The change between two flow boxes is the product of a map of the plane and shifts of the
lines. -/
theorem eventually_symm_eq (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (he : ∀ p ∈ e.source, e p = Θ p.2 (σ p.1)) (he' : ∀ p ∈ e'.source, e' p = Θ p.2 (σ' p.1))
    {p : Plane × ℝ} (hp : p ∈ e.source) (hp' : e p ∈ e'.target) :
    ∀ᶠ q in 𝓝 p, e'.symm (e q) =
      ((e'.symm (e (q.1, p.2))).1, (e'.symm (e (q.1, p.2))).2 + (q.2 - p.2)) := by
  have hκ : ContinuousAt (fun q : Plane × ℝ => (q.1, p.2)) p := by fun_prop
  have h1 : ContinuousAt (fun q : Plane × ℝ => e (q.1, p.2)) p :=
    ContinuousAt.comp (f := fun q : Plane × ℝ => (q.1, p.2))
      (e.contMDiffOn.continuousOn.continuousAt (e.open_source.mem_nhds hp)) hκ
  have h2 : ContinuousAt (fun q : Plane × ℝ => e'.symm (e (q.1, p.2))) p :=
    ContinuousAt.comp (f := fun q : Plane × ℝ => e (q.1, p.2))
      (e'.symm.contMDiffOn.continuousOn.continuousAt (e'.open_target.mem_nhds hp')) h1
  have h3 : ContinuousAt (fun q : Plane × ℝ => ((e'.symm (e (q.1, p.2))).1,
      (e'.symm (e (q.1, p.2))).2 + (q.2 - p.2))) p :=
    (continuousAt_fst.comp h2).prodMk ((continuousAt_snd.comp h2).add (by fun_prop))
  have h4 : e'.symm (e p) ∈ e'.source := e'.map_target hp'
  filter_upwards [e.open_source.eventually_mem hp, hκ.eventually (e.open_source.eventually_mem hp),
    h1.eventually (e'.open_target.eventually_mem hp'),
    h3.eventually (e'.open_source.eventually_mem (by simpa using h4))] with q hq hq1 hq2 hq3
  refine Eq.trans (congrArg e'.symm ?_) (e'.left_inv hq3)
  have h5 : e (q.1, p.2) = Θ (e'.symm (e (q.1, p.2))).2 (σ' (e'.symm (e (q.1, p.2))).1) :=
    (e'.right_inv hq2).symm.trans (he' _ (e'.map_target hq2))
  refine (he q hq).trans (Eq.trans ?_ (he' _ hq3).symm)
  rw [add_comm, hadd, ← h5, he _ hq1, ← hadd, sub_add_cancel]

/-- The leaf coordinates of two positive flow boxes are related by orientation preserving
diffeomorphisms of the plane. -/
theorem exists_eventually_fst_eq (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (he : ∀ p ∈ e.source, e p = Θ p.2 (σ p.1)) (he' : ∀ p ∈ e'.source, e' p = Θ p.2 (σ' p.1))
    {x : M} (hx : x ∈ e.target) (hx' : x ∈ e'.target)
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, Plane × ℝ) w).PreservesAt o e (e.symm x))
    (ho' : (Manifold.Orientation.ofModel 𝓘(ℝ, Plane × ℝ) w).PreservesAt o e' (e'.symm x)) :
    ∃ τ : Plane → Plane, ContDiffAt ℝ ∞ τ (e.symm x).1 ∧ 0 < (fderiv ℝ τ (e.symm x).1).det ∧
      ∀ᶠ y in 𝓝 x, (e'.symm y).1 = τ (e.symm y).1 := by
  set p := e.symm x with hp
  have hps : p ∈ e.source := e.map_target hx
  have hpx : e p = x := e.right_inv hx
  have hev := eventually_symm_eq hadd he he' hps (hpx.symm ▸ hx')
  have hed := e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hps)
  have hes := e'.symm.contMDiffOn.contMDiffAt (e'.open_target.mem_nhds (hpx.symm ▸ hx'))
  have hT : ContDiffAt ℝ ∞ (fun q => e'.symm (e q)) p := (hes.comp p hed).contDiffAt
  have hT' : ContDiffAt ℝ ∞ (fun u : Plane => e'.symm (e (u, p.2))) p.1 :=
    hT.comp (f := fun u : Plane => (u, p.2)) p.1 (by fun_prop)
  refine ⟨fun u => (e'.symm (e (u, p.2))).1, hT'.fst, ?_, ?_⟩
  · have h1 : (Manifold.Orientation.ofModel 𝓘(ℝ, Plane × ℝ) w).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, Plane × ℝ) w) (fun q => e'.symm (e q)) p := by
      refine Manifold.Orientation.PreservesAt.of_comp_left (g := e') (o'' := o) ?_
        (ho.congr_of_eventuallyEq ?_) ?_ (hT.differentiableAt (by simp)).mdifferentiableAt
      · rwa [hpx]
      · filter_upwards [hed.continuousAt.eventually (e'.open_target.eventually_mem
          (hpx.symm ▸ hx'))] with q hq
        exact (e'.right_inv hq).symm
      · exact e'.mdifferentiableAt (by simp) (e'.map_target (hpx.symm ▸ hx'))
    obtain ⟨(A : (Plane × ℝ) ≃ₗ[ℝ] Plane × ℝ), hA, hAw⟩ := h1
    have h3 := (hT'.differentiableAt (by simp)).hasFDerivAt
    have h4 := h3.comp p (hasFDerivAt_fst (𝕜 := ℝ) (E := Plane) (F := ℝ))
    have h5 := (h4.fst.prodMk
      (h4.snd.add (hasFDerivAt_snd.sub_const p.2))).congr_of_eventuallyEq hev
    refine det_pos_of_eq_prod (b := (ContinuousLinearMap.snd ℝ Plane ℝ ∘L
      fderiv ℝ (fun u : Plane => e'.symm (e (u, p.2))) p.1 : Plane →L[ℝ] ℝ)) (fun v => ?_)
      ((Manifold.Orientation.PreservesAt.reindex_map_eq_self_iff A rfl w).1 hAw)
    refine (hA v).trans ?_
    rw [mfderiv_eq_fderiv, h5.fderiv]
    exact Prod.ext (DFunLike.congr_fun h3.fst.fderiv v.1).symm rfl
  · filter_upwards [(e.symm.contMDiffOn.continuousOn.continuousAt
      (e.open_target.mem_nhds hx)).eventually hev, e.open_target.eventually_mem hx] with y hy hyt
    exact (congrArg (fun z => (e'.symm z).1) (e.right_inv hyt)).symm.trans
      (Prod.ext_iff.1 hy).1

/-- A continuous injective map of an open subset of a vector space into a vector space of the same
dimension is a homeomorphism onto an open subset. -/
theorem exists_openPartialHomeomorph_coe_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContinuousOn f U) (hinj : InjOn f U) :
    ∃ g : OpenPartialHomeomorph E F, g.source = U ∧ ⇑g = f := by
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f U) hf ?_ hU, rfl,
    rfl⟩
  intro (V : Set U) hV
  change IsOpen ((fun v : U => f v) '' V)
  rw [← image_image f Subtype.val]
  exact Brouwer.isOpen_image_of_injOn_of_finrank_eq hdim (hU.isOpenMap_subtype_val V hV)
    (hf.mono (Subtype.coe_image_subset U V)) (hinj.mono (Subtype.coe_image_subset U V))

/-- A chart onto a box whose leaf coordinates are those of a positive flow box of the flow `Θ`, and
whose transverse coordinate is that of a chart in `S`. -/
structure IsFlowChart (Θ : ℝ → M → M) (o : Manifold.Orientation (𝓡 3) M)
    (w : _root_.Orientation ℝ (Plane × ℝ) (Fin (Module.finrank ℝ (Plane × ℝ))))
    (S : Set (OpenPartialHomeomorph M (Plane × Line)))
    (φ : OpenPartialHomeomorph M (Plane × Line)) : Prop where
  /-- The image of the chart is a box. -/
  target_eq : ∃ a b, ∃ r > 0, φ.target = Metric.ball a r ×ˢ Metric.ball b r
  /-- The leaf coordinates are those of a flow box. -/
  exists_flowBox : ∃ (e : PartialDiffeomorph 𝓘(ℝ, Plane × ℝ) (𝓡 3) (Plane × ℝ) M ∞)
    (σ : Plane → M), (∀ p ∈ e.source, e p = Θ p.2 (σ p.1)) ∧ ∀ x ∈ φ.source, x ∈ e.target ∧
      (Manifold.Orientation.ofModel 𝓘(ℝ, Plane × ℝ) w).PreservesAt o e (e.symm x) ∧
      (φ x).1 = (e.symm x).1
  /-- The transverse coordinate is that of a chart in `S`. -/
  exists_chart : ∃ ψ ∈ S, ∀ x ∈ φ.source, x ∈ ψ.source ∧ (φ x).2 = (ψ x).2

variable {X : (x : M) → TangentSpace (𝓡 3) x} {S : Set (OpenPartialHomeomorph M (Plane × Line))}
  {F : CodimensionFoliation 3 1 M} {φ ψ : OpenPartialHomeomorph M (Plane × Line)}

/-- Charts of a flow are charts of the foliation. -/
theorem IsFlowChart.mem_charts (h : IsFlowChart Θ o w S φ) (hS : S ⊆ F.charts) : φ ∈ F.charts := by
  obtain ⟨ψ, hψ, hφ⟩ := h.exists_chart
  refine mem_charts_of_symm_trans_mem F fun χ hχ z hz => ?_
  obtain ⟨g, hg, hzg, he⟩ := F.symm_trans_mem hχ (hS hψ) z ⟨hz.1, (hφ _ hz.2).1⟩
  refine ⟨g, hg, hzg, ?_⟩
  filter_upwards [he, (χ.symm.trans φ).open_source.mem_nhds hz] with q hq hqs
  exact (hφ _ hqs.2).2.trans hq

/-- Every point at which a transverse coordinate rises along the field of a flow is in a chart of
the flow. -/
theorem exists_isFlowChart
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hX : ∀ x, IsMIntegralCurve (fun t => Θ t x) X)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) {x : M} (hψ : ψ ∈ S) (hx : x ∈ ψ.source)
    (hr : Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) (X x)) :
    ∃ φ, IsFlowChart Θ o w S φ ∧ x ∈ φ.source := by
  obtain ⟨e, σ, he0, hex, he, ho⟩ := exists_flowBox hΘ h0 hX hr.ne_zero o w
  obtain ⟨⟨N, δ⟩, ⟨hN, hδ⟩, hlt⟩ := (((nhds x).basis_sets.prod
    (nhdsGT_basis (0 : ℝ))).eventually_iff).1 (eventually_lt_flow hΘ h0 hX hr)
  have hec : ContinuousAt e 0 :=
    e.contMDiffOn.continuousOn.continuousAt (e.open_source.mem_nhds he0)
  -- an open set on which the coordinates are injective
  obtain ⟨U, hU, hUo, h0U⟩ := eventually_nhds_iff.1 ((e.open_source.eventually_mem he0).and
    ((ho.eventually ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds he0)).of_le (by simp))).and
      ((hec.eventually (by rw [hex]; exact (ψ.open_source.eventually_mem hx).and hN)).and
        (continuousAt_snd.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ))))))
  have hcont : ContinuousOn (fun p : Plane × ℝ => (p.1, (ψ (e p)).2)) U := fun p hp =>
    (continuousAt_fst.prodMk (continuousAt_snd.comp ((ψ.continuousAt (hU p hp).2.2.1.1).comp
      (e.contMDiffOn.continuousOn.continuousAt (e.open_source.mem_nhds (hU p hp).1)))))
        |>.continuousWithinAt
  have hinj : InjOn (fun p : Plane × ℝ => (p.1, (ψ (e p)).2)) U := by
    have key : ∀ p ∈ U, ∀ q ∈ U, p.1 = q.1 → p.2 < q.2 → (ψ (e p)).2 0 < (ψ (e q)).2 0 := by
      intro p hp q hq h1 h2
      have h3 := abs_lt.1 (mem_ball_zero_iff.1 (hU p hp).2.2.2)
      have h4 := abs_lt.1 (mem_ball_zero_iff.1 (hU q hq).2.2.2)
      have h5 := hlt (x := (e p, q.2 - p.2)) ⟨(hU p hp).2.2.1.2, by linarith, by linarith⟩
      rwa [he p (hU p hp).1, ← hadd, sub_add_cancel, ← he p (hU p hp).1, h1,
        ← he q (hU q hq).1] at h5
    intro p hp q hq h
    have h1 : p.1 = q.1 := (Prod.ext_iff.1 h).1
    have h2 : (ψ (e p)).2 = (ψ (e q)).2 := (Prod.ext_iff.1 h).2
    refine Prod.ext h1 ?_
    rcases lt_trichotomy p.2 q.2 with h3 | h3 | h3
    · exact absurd (key p hp q hq h1 h3) (by rw [h2]; exact lt_irrefl _)
    · exact h3
    · exact absurd (key q hq p hp h1.symm h3) (by rw [h2]; exact lt_irrefl _)
  obtain ⟨g, hgU, hg⟩ := exists_openPartialHomeomorph_coe_eq (by simp) hUo hcont hinj
  let φ₁ := e.toOpenPartialHomeomorph.symm.trans g
  have hφ₁ : ∀ y ∈ φ₁.source, y ∈ e.target ∧ e.symm y ∈ U := fun y hy => ⟨hy.1, hgU ▸ hy.2⟩
  have hφ₁' : ∀ y, φ₁ y = ((e.symm y).1, (ψ (e (e.symm y))).2) := fun y => congrFun hg (e.symm y)
  have hx₁ : x ∈ φ₁.source := by
    refine ⟨hex ▸ e.map_source he0, hgU.symm ▸ ?_⟩
    have h1 : e.symm x = 0 := by
      rw [← hex]
      exact e.left_inv he0
    exact (h1.symm ▸ h0U : e.symm x ∈ U)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (φ₁.open_target.mem_nhds (φ₁.map_source hx₁))
  let φ := (φ₁.symm.restrOpen _ (Metric.isOpen_ball (x := φ₁ x) (ε := r))).symm
  refine ⟨φ, ⟨⟨(φ₁ x).1, (φ₁ x).2, r, hr, ?_⟩, ⟨e, σ, he, fun y hy => ?_⟩, ψ, hψ, fun y hy => ?_⟩,
    ?_⟩
  · rw [ball_prod_same]
    exact inter_eq_right.2 hball
  · obtain ⟨h1, h2⟩ := hφ₁ y hy.1
    exact ⟨h1, (hU _ h2).2.1, (Prod.ext_iff.1 (hφ₁' y)).1⟩
  · obtain ⟨h1, h2⟩ := hφ₁ y hy.1
    have h3 : e (e.symm y) = y := e.right_inv h1
    exact ⟨h3 ▸ (hU _ h2).2.2.1.1, ((Prod.ext_iff.1 (hφ₁' y)).2).trans (by rw [h3])⟩
  · exact ⟨hx₁, Metric.mem_ball_self hr⟩

omit [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] in
/-- Between two charts of a co-orientation the transverse coordinate changes by an increasing
map. -/
theorem exists_increasing_transition (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts)
    (h : PreservesTransverseDirection φ ψ) {x : M} (hxφ : x ∈ φ.source) (hxψ : x ∈ ψ.source) :
    ∃ g : Line → Line, (∃ U ∈ 𝓝 (φ x).2, ∀ s ∈ U, ∀ t ∈ U, s 0 < t 0 → g s 0 < g t 0) ∧
      ∀ᶠ y in 𝓝 x, (ψ y).2 = g (φ y).2 := by
  obtain ⟨g, -, he⟩ := eventually_snd_transition hφ hψ hxφ hxψ
  obtain ⟨U, hU, hm⟩ := h (φ x)
    ⟨φ.map_source hxφ, show φ.symm (φ x) ∈ ψ.source by rwa [φ.left_inv hxφ]⟩
  refine ⟨g, ⟨{s | ((φ x).1, s) ∈ U ∧ (ψ (φ.symm ((φ x).1, s))).2 = g s}, ?_,
    fun s hs t ht hst => ?_⟩, he⟩
  · have h1 : ContinuousAt (fun s : Line => ((φ x).1, s)) (φ x).2 := by fun_prop
    have h2 : ∀ᶠ p in 𝓝 (φ x), p ∈ U ∧ (ψ (φ.symm p)).2 = g p.2 := by
      have h3 := φ.continuousAt_symm (φ.map_source hxφ)
      rw [ContinuousAt, φ.left_inv hxφ] at h3
      filter_upwards [hU, h3.eventually he, φ.open_target.mem_nhds (φ.map_source hxφ)]
        with p h4 h5 h6
      exact ⟨h4, h5.trans (by rw [φ.right_inv h6])⟩
    exact h1.eventually h2
  · have h3 := hm _ hs.1 _ ht.1 hst
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply] at h3
    rwa [hs.2, ht.2] at h3

/-- A co-oriented foliation of a closed oriented three-manifold with a continuous field of tangent
planes has a flow atlas. -/
theorem exists_isFlowAtlas [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (hF : HasContinuousTangentField (𝓡 3) F) (hco : IsCoorientable F) : ∃ S, IsFlowAtlas F S := by
  obtain ⟨S, hS, hcov, hpres⟩ := hco
  obtain ⟨X, hX, hr⟩ := exists_rising_field hF hS hcov hpres
  obtain ⟨Θ, hΘ, h0, hXΘ, hadd, -⟩ := Manifold.exists_contMDiff_flow hX isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  let w := (Module.finBasis ℝ (Plane × ℝ)).orientation
  refine ⟨{φ | IsFlowChart Θ o w S φ}, fun φ hφ => hφ.mem_charts hS, fun x => ?_,
    fun φ hφ => hφ.target_eq, fun φ hφ φ' hφ' z hz => ?_⟩
  · obtain ⟨ψ, hψ, hx⟩ := hcov x
    exact exists_isFlowChart hΘ h0 hXΘ hadd hψ hx (hr ψ hψ x hx)
  · obtain ⟨e, σ, he, hφe⟩ := hφ.exists_flowBox
    obtain ⟨e', σ', he', hφe'⟩ := hφ'.exists_flowBox
    obtain ⟨ψ, hψ, hφψ⟩ := hφ.exists_chart
    obtain ⟨ψ', hψ', hφψ'⟩ := hφ'.exists_chart
    have hy : φ.symm z ∈ φ.source := φ.map_target hz.1
    have hy' : φ.symm z ∈ φ'.source := hz.2
    obtain ⟨τ, hτ, hdet, hev⟩ := exists_eventually_fst_eq hadd he he' (hφe _ hy).1 (hφe' _ hy').1
      (hφe _ hy).2.1 (hφe' _ hy').2.1
    obtain ⟨g, hg, hev'⟩ := exists_increasing_transition (hS hψ) (hS hψ') (hpres ψ hψ ψ' hψ')
      (hφψ _ hy).1 (hφψ' _ hy').1
    have h1 : ∀ p ∈ φ.target, (e.symm (φ.symm p)).1 = p.1 := fun p hp => by
      rw [← (hφe _ (φ.map_target hp)).2.2, φ.right_inv hp]
    have h2 : ∀ p ∈ φ.target, (ψ (φ.symm p)).2 = p.2 := fun p hp => by
      rw [← (hφψ _ (φ.map_target hp)).2, φ.right_inv hp]
    rw [h1 z hz.1] at hτ hdet
    rw [h2 z hz.1] at hg
    refine ⟨τ, g, hτ, hdet, hg, ?_⟩
    filter_upwards [(φ.continuousAt_symm hz.1).eventually (hev.and hev'),
      (φ.symm.trans φ').open_source.mem_nhds hz] with p hp hps
    refine Prod.ext ((hφe' _ hps.2).2.2.trans (hp.1.trans ?_))
      ((hφψ' _ hps.2).2.trans (hp.2.trans ?_))
    · rw [h1 p hps.1]
    · rw [h2 p hps.1]

end FurtherProofs.TautFoliation
