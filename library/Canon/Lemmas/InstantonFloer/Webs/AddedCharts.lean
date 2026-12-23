/-
Charts that are added to the atlas of a bifold.
-/
import Canon.Lemmas.InstantonFloer.Webs.ProductEnds
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FreePoints

/-!
# Added charts

The charts of one Riemannian bifold may be added to the atlas of another one over an open set on
which the two are isometric.  So the metric of a four-dimensional bifold is a product over the times
in an open set exactly if the bifold has a product end there once the product charts are added to
its atlas.

## Main definitions

* `InstantonWeb.BifoldMetric.addedAtlas`, `InstantonWeb.BifoldMetric.added`: the bifold with the
  added charts and its metric.

## Main results

* `InstantonWeb.ProductEnd.exists_iff`: the metric is a product over `T` exactly if there is a
  product end over `T`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S S' O : Set M} {A : BifoldAtlas n I M S} {A' : BifoldAtlas n I M S'}
  {g : BifoldMetric A} {g' : BifoldMetric A'}

namespace BifoldMetric

/-- Charts of two isometric bifolds are joined by smooth changes. -/
theorem IsIsometryAt.exists_change {i : A.Index} {j : A'.Index} {x y : Coord n}
    (hx : x ∈ A.domain i) (hy : y ∈ A'.domain j) (h : g.IsIsometryAt g' id (A.chart i x))
    (e : A.chart i x = A'.chart j y) :
    ∃ (U : Set (Coord n)) (ψ : Coord n → Coord n), IsOpen U ∧ x ∈ U ∧ U ⊆ A.domain i ∧ ψ x = y ∧
      MapsTo ψ U (A'.domain j) ∧ ContDiffOn ℝ ∞ ψ U ∧ ∀ r ∈ U, A'.chart j (ψ r) = A.chart i r := by
  obtain ⟨ψ, rfl, hψ, hc⟩ := h.exists_lift hx rfl hy e.symm
  have h1 : ∀ᶠ r in 𝓝 x, ContDiffAt ℝ ∞ ψ r := by
    obtain ⟨Φ, hxΦ, hΦ⟩ := hψ
    filter_upwards [Φ.open_source.mem_nhds hxΦ] with r hr
    exact (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hr, hΦ⟩).contDiffAt
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
    (((A.isOpen_domain i).eventually_mem hx).and ((hψ.contMDiffAt.continuousAt.eventually
      ((A'.isOpen_domain j).eventually_mem hy)).and (h1.and hc)))
  exact ⟨U, ψ, hUo, hxU, fun r hr => (hU r hr).1, rfl, fun r hr => (hU r hr).2.1,
    fun r hr => (hU r hr).2.2.1.contDiffWithinAt, fun r hr => (hU r hr).2.2.2.1⟩

/-- Changes between charts of two isometric bifolds are isometries. -/
theorem IsIsometryAt.gram_eq {i : A.Index} {j : A'.Index} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (hU : IsOpen U) (hd : U ⊆ A.domain i) (hm : MapsTo ψ U (A'.domain j))
    (hψ : ContDiffOn ℝ ∞ ψ U) (hc : ∀ r ∈ U, A'.chart j (ψ r) = A.chart i r) {r : Coord n}
    (hr : r ∈ U) (h : g'.IsIsometryAt g id (A.chart i r)) :
    (jacobian ψ r)ᵀ * g'.gram j (ψ r) * jacobian ψ r = g.gram i r := by
  obtain ⟨θ, hθr, hθ, he⟩ := h.exists_lift (hm hr) (hc r hr) (hd hr) rfl
  have h1 : ∀ᶠ q in 𝓝 (ψ r), ContDiffAt ℝ ∞ θ q := by
    obtain ⟨Φ, hxΦ, hΦ⟩ := hθ
    filter_upwards [Φ.open_source.mem_nhds hxΦ] with q hq
    exact (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hq, hΦ⟩).contDiffAt
  have hψr : ContDiffAt ℝ ∞ ψ r := hψ.contDiffAt (hU.mem_nhds hr)
  obtain ⟨V, hV, hVo, hrV⟩ := eventually_nhds_iff.1 ((hU.eventually_mem hr).and
    (hψr.continuousAt.eventually (h1.and ((hθ.contMDiffAt.continuousAt.eventually
      ((A.isOpen_domain i).eventually_mem (by rw [hθr]; exact hd hr))).and he))))
  have hl : A.IsLift i i V (θ ∘ ψ) := ⟨hVo, fun q hq => hd (hV q hq).1, fun q hq => (hV q hq).2.2.1,
    fun q hq => ((hV q hq).2.1.comp q (hψ.contDiffAt (hU.mem_nhds (hV q hq).1))).contDiffWithinAt,
    fun q hq => (hV q hq).2.2.2.1.trans (hc q (hV q hq).1)⟩
  have h2 := g.gram_lift i i V _ hl r hrV
  rw [GaugeAnalysis.jacobian_comp (h1.self_of_nhds.differentiableAt (by simp))
    (hψr.differentiableAt (by simp)), Matrix.transpose_mul] at h2
  rw [← h2, ← he.self_of_nhds.2]
  simp only [Matrix.mul_assoc, Function.comp_apply]

variable (hO : IsOpen O) (h : ∀ p ∈ O, g'.IsIsometryAt g id p)

include h in
/-- Isometries in the other direction. -/
private theorem symm_of_mem {p : M} (hp : p ∈ O) : g.IsIsometryAt g' id p :=
  (h p hp).symm (k := id) (.of_forall fun _ => rfl)

include hO h in
/-- **Added charts**: the charts of the bifold `A` and, over the open set `O`, those of the bifold
`A'`, which is isometric to `A` there. -/
def addedAtlas : BifoldAtlas n I M S where
  Index := A.Index ⊕ A'.Index
  axes := Sum.elim A.axes A'.axes
  card_axes := Sum.rec A.card_axes A'.card_axes
  domain := Sum.elim A.domain fun i => A'.domain i ∩ A'.chart i ⁻¹' O
  isOpen_domain := Sum.rec A.isOpen_domain fun i =>
    (A'.continuousOn_chart i).isOpen_inter_preimage (A'.isOpen_domain i) hO
  stable_domain := Sum.rec A.stable_domain fun i s hs x hx => by
    have h1 := A'.stable_domain i s hs hx.1
    refine ⟨h1, ?_⟩
    rw [mem_preimage, ← (A'.chart_eq_iff i x hx.1 _ h1).2 ⟨s, hs, rfl⟩]
    exact hx.2
  chart := Sum.elim A.chart A'.chart
  continuousOn_chart := Sum.rec A.continuousOn_chart fun i =>
    (A'.continuousOn_chart i).mono inter_subset_left
  isOpen_image := Sum.rec A.isOpen_image fun i U hU hd =>
    A'.isOpen_image i U hU (hd.trans inter_subset_left)
  chart_eq_iff := Sum.rec A.chart_eq_iff fun i x hx y hy => A'.chart_eq_iff i x hx.1 y hy.1
  chart_mem_iff := Sum.rec A.chart_mem_iff fun i x hx =>
    ((h _ hx.2).isIsoAt.mem_iff univ_mem (injOn_id _)).trans (A'.chart_mem_iff i x hx.1)
  exists_chart p := (A.exists_chart p).imp' Sum.inl fun _ h => h
  contMDiffAt_chart := Sum.rec A.contMDiffAt_chart fun i x hx => A'.contMDiffAt_chart i x hx.1
  bijective_mfderiv := Sum.rec A.bijective_mfderiv fun i x hx => A'.bijective_mfderiv i x hx.1
  exists_lift := by
    rintro (i | i) (j | j) x hx y hy e
    · exact A.exists_lift i j x hx y hy e
    · have h1 : A.chart i x ∈ O := (congrArg (· ∈ O) e).mpr hy.2
      obtain ⟨U, ψ, hU, hxU, hd, hψ, hm, hs, hc⟩ :=
        (symm_of_mem h h1).exists_change hx hy.1 e
      refine ⟨U ∩ A.chart i ⁻¹' O, ψ,
        ((A.continuousOn_chart i).mono hd).isOpen_inter_preimage hU hO, ⟨hxU, h1⟩,
        fun r hr => hd hr.1, hψ, fun r hr => ⟨hm hr.1, ?_⟩, hs.mono inter_subset_left,
        fun r hr => hc r hr.1⟩
      exact (congrArg (· ∈ O) (hc r hr.1)).mpr hr.2
    · obtain ⟨U, ψ, hU, hxU, hd, hψ, hm, hs, hc⟩ := (h _ hx.2).exists_change hx.1 hy e
      exact ⟨U ∩ A'.chart i ⁻¹' O, ψ,
        ((A'.continuousOn_chart i).mono hd).isOpen_inter_preimage hU hO, ⟨hxU, hx.2⟩,
        fun r hr => ⟨hd hr.1, hr.2⟩, hψ, fun r hr => hm hr.1, hs.mono inter_subset_left,
        fun r hr => hc r hr.1⟩
    · obtain ⟨U, ψ, hU, hxU, hd, hψ, hm, hs, hc⟩ := A'.exists_lift i j x hx.1 y hy.1 e
      exact ⟨U ∩ A'.chart i ⁻¹' O, ψ,
        ((A'.continuousOn_chart i).mono hd).isOpen_inter_preimage hU hO, ⟨hxU, hx.2⟩,
        fun r hr => ⟨hd hr.1, hr.2⟩, hψ,
        fun r hr => ⟨hm hr.1, (congrArg (· ∈ O) (hc r hr.1)).mpr hr.2⟩, hs.mono inter_subset_left,
        fun r hr => hc r hr.1⟩

/-- The metric in all charts. -/
def added : BifoldMetric (addedAtlas hO h) where
  gram := Sum.elim g.gram g'.gram
  contDiffOn_gram := Sum.rec g.contDiffOn_gram fun i μ ν =>
    (g'.contDiffOn_gram i μ ν).mono inter_subset_left
  posDef_gram := Sum.rec g.posDef_gram fun i x hx => g'.posDef_gram i x hx.1
  gram_lift := by
    rintro (i | i) (j | j) U ψ ⟨hU, hd, hm, hs, hc⟩ r hr
    · exact g.gram_lift i j U ψ ⟨hU, hd, hm, hs, hc⟩ r hr
    · exact IsIsometryAt.gram_eq (A := A) (A' := A') (i := i) (j := j) hU hd
        (fun q hq => (hm hq).1) hs hc hr (h _ ((congrArg (· ∈ O) (hc r hr)).mp (hm hr).2))
    · exact IsIsometryAt.gram_eq (A := A') (A' := A) (i := i) (j := j) hU
        (fun q hq => (hd hq).1) hm hs hc hr (symm_of_mem h (hd hr).2)
    · exact g'.gram_lift i j U ψ
        ⟨hU, fun q hq => (hd hq).1, fun q hq => (hm hq).1, hs, hc⟩ r hr

end BifoldMetric

open GaugeAnalysis.WebProductCylinder in
/-- **Product metrics and product ends**: over the times in the open set `T` the Riemannian bifold
`A` is isometric to the product of the line with a three-dimensional one exactly if it has a product
end there, after charts have been added to its atlas. -/
theorem ProductEnd.exists_iff {S₄ : Set (ℝ × M)}
    {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄} {A₃ : BifoldAtlas 3 I M S}
    {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T : Set ℝ} (hT : IsOpen T) :
    (∃ (B : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄) (f : A.Index → B.Index)
      (h : BifoldMetric B), (∀ i, B.axes (f i) = A.axes i ∧ B.domain (f i) = A.domain i ∧
        B.chart (f i) = A.chart i ∧ h.gram (f i) = g.gram i) ∧ Nonempty (ProductEnd h g₃ T)) ↔
      ∀ p : ℝ × M, p.1 ∈ T → (metric g₃).IsIsometryAt g id p := by
  constructor
  · rintro ⟨B, f, h, hf, ⟨e⟩⟩ p hp
    have h1 : h.IsIsometryAt g id p := by
      obtain ⟨i, x, hx, hxp⟩ := A.exists_chart p
      refine ⟨f i, i, id, x, (hf i).2.1 ▸ hx, by rw [(hf i).2.2.1, hxp], hx,
        (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, .of_forall fun y => ⟨?_, ?_⟩⟩
      · rw [(hf i).2.2.1]; rfl
      · rw [(hf i).2.2.2, GaugeAnalysis.jacobian_id, Matrix.transpose_one, one_mul, mul_one]; rfl
    exact (e.isIsometryAt_product hT hp).trans h1
  · intro h
    have hO : IsOpen {p : ℝ × M | p.1 ∈ T} := hT.preimage continuous_fst
    refine ⟨BifoldMetric.addedAtlas hO h, Sum.inl, BifoldMetric.added hO h,
      fun i => ⟨rfl, rfl, rfl, rfl⟩, ⟨?_⟩⟩
    exact
      { index := fun i => Sum.inr (none, i)
        axes_index := fun i => rfl
        domain_index := fun i => by
          ext z
          exact ⟨fun hz => ⟨hz.2, hz.1.2⟩, fun hz => ⟨⟨trivial, hz.2⟩, hz.1⟩⟩
        chart_index := fun i t _ x _ => rfl
        gram_index := fun i t _ x _ => rfl }

end InstantonWeb
