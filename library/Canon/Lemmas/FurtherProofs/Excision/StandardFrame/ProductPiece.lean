/-
Parts of the product of the line with a bifold as orbifold charts of a 4-manifold.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.GaugeAnalysis.WebAtlas.LocalCharts
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.Pieces
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.Timed

/-!
# Product charts

Let a map embed an open part of the line times a 3-manifold with a link in a 4-manifold with a
surface.  A convex part of an orbifold chart of the link, times an interval, is an orbifold chart of
the surface, with the product metric and the almost complex structure of a unit field.

## Main definitions

* `FarTopology.Excision.Patch`: convex parts of the charts of a bifold.
* `FarTopology.Excision.IsProductPart`: a part of the line times a 3-manifold in a 4-manifold.
* `FarTopology.Excision.Patch.piece`: the product chart.

## Main results

* `FarTopology.Excision.Patch.exists_small`: small balls are convex parts of charts.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis
open GaugeAnalysis.ExcisionCylinderDatum
open InstantonWeb.FlatModel (coord_ext)
open GaugeAnalysis.WebProductCylinder hiding atlas metric isOriented

noncomputable section

namespace FarTopology.Excision

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Set M}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S : Set W}

/-- The map `E` embeds the part `Ω` of the line times a 3-manifold, where the surface `S` is the
line times the link `K`. -/
structure IsProductPart (E : ℝ × M → W) (Ω : Set (ℝ × M)) (K : Set M) (S : Set W) : Prop where
  injOn : InjOn E Ω
  isLocalDiffeomorphAt : ∀ q ∈ Ω, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ E q
  mem_iff : ∀ q ∈ Ω, E q ∈ S ↔ q.2 ∈ K

variable (A : BifoldAtlas 3 (𝓡 3) M K)

/-- A convex part of a chart of a bifold on which the sign changes of some of its axes identify the
points over the same point. -/
structure Patch where
  /-- The chart. -/
  index : A.Index
  /-- The axes. -/
  axes : Finset (Fin 3)
  /-- The part. -/
  domain : Set (Coord 3)
  isOpen_domain : IsOpen domain
  convex_domain : Convex ℝ domain
  domain_subset : domain ⊆ A.domain index
  axes_subset : axes ⊆ A.axes index
  stable_domain : ∀ s ∈ signGroup axes, MapsTo (signAct s) domain domain
  separated : ∀ s ∈ signGroup (A.axes index), ∀ x ∈ domain, signAct s x ∈ domain →
    s ∈ signGroup axes

variable {A}

namespace Patch

/-- A convex chart. -/
def full (i : A.Index) (h : Convex ℝ (A.domain i)) : Patch A where
  index := i
  axes := A.axes i
  domain := A.domain i
  isOpen_domain := A.isOpen_domain i
  convex_domain := h
  domain_subset := subset_rfl
  axes_subset := subset_rfl
  stable_domain := A.stable_domain i
  separated _ hs _ _ _ := hs

/-- Small balls in a chart are parts of it. -/
theorem exists_small (i : A.Index) {x : Coord 3} (hx : x ∈ A.domain i) {V : Set (Coord 3)}
    (hV : V ∈ 𝓝 x) : ∃ P : Patch A, P.index = i ∧ P.axes = {k ∈ A.axes i | x k = 0} ∧
      x ∈ P.domain ∧ P.domain ⊆ V := by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (inter_mem hV ((A.isOpen_domain i).mem_nhds hx))
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k, x k ≠ 0 → r < |x k| := eventually_all.2 fun k => by
    by_cases hk : x k = 0
    · simp [hk]
    · exact Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds (abs_pos.2 hk)))
        fun r hr _ => hr
  obtain ⟨r, ⟨hr, hrε⟩, hr0⟩ := (h1.and (nhdsWithin_le_nhds (Iio_mem_nhds hε))).and
    self_mem_nhdsWithin |>.exists
  have hfix : ∀ s ∈ signGroup {k ∈ A.axes i | x k = 0}, signAct s x = x := fun s hs =>
    coord_ext fun k => by
      by_cases hk : k ∈ A.axes i ∧ x k = 0
      · simp [hk.2]
      · simp [hs.1 k (by simpa using hk)]
  refine ⟨⟨i, {k ∈ A.axes i | x k = 0}, Metric.ball x r, Metric.isOpen_ball, convex_ball x r,
    fun y hy => (hεV (Metric.ball_subset_ball hrε.le hy)).2, Finset.filter_subset _ _,
    fun s hs y hy => ?_, fun s hs y hy hy' => ?_⟩, rfl, rfl, Metric.mem_ball_self hr0,
    fun y hy => (hεV (Metric.ball_subset_ball hrε.le hy)).1⟩
  · exact WebAtlas.mapsTo_ball (hfix s hs) r hy
  · refine ⟨fun k hk => ?_, hs.2⟩
    by_cases hka : k ∈ A.axes i
    · have hx0 : x k ≠ 0 := fun h => hk (by simp [hka, h])
      rcases Int.units_eq_one_or (s k) with h | h
      · exact h
      · exfalso
        have h2 := (PiLp.norm_apply_le (y - x) k).trans_lt (mem_ball_iff_norm.1 hy)
        have h3 := (PiLp.norm_apply_le (signAct s y - x) k).trans_lt (mem_ball_iff_norm.1 hy')
        simp only [PiLp.sub_apply, Real.norm_eq_abs, FlatModel.signAct_apply, h] at h2 h3
        have h4 := hr k hx0
        push_cast at h3
        rw [abs_lt] at h2 h3
        rcases abs_cases (x k) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> linarith
    · exact hs.1 k hka

variable (P : Patch A)

theorem signGroup_subset : signGroup P.axes ⊆ signGroup (A.axes P.index) := fun _ hs =>
  ⟨fun k hk => hs.1 k fun h => hk (P.axes_subset h), hs.2⟩

theorem isFree_iff {x : Coord 3} (hx : x ∈ P.domain) :
    IsFree P.axes x ↔ IsFree (A.axes P.index) x :=
  ⟨fun h s hs hsx => h s (P.separated s hs x hx (hsx.symm ▸ hx)) hsx,
    fun h s hs hsx => h s (P.signGroup_subset hs) hsx⟩

end Patch

/-- The chart `i` of a bifold with its metric and field. -/
def SpaceChart.ofField {g : BifoldMetric A} (ξ : OrbifoldField g) (i : A.Index) : SpaceChart M :=
  ⟨A.chart i, g.gram i, ξ.toFun i⟩

section Piece

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

variable (P : Patch A) {g : BifoldMetric A} (ξ : OrbifoldField g)
  {E : ℝ × M → W} {Ω : Set (ℝ × M)} (hE : IsProductPart E Ω K S) {T : Set ℝ} (hT : IsOpen T)
  (hTc : Convex ℝ T) (hP : ∀ t ∈ T, ∀ x ∈ P.domain, (t, A.chart P.index x) ∈ Ω)

/-- The product of a part of a chart with an interval. -/
def Patch.piece : FramedPiece S where
  toFramedChart := (SpaceChart.ofField ξ P.index).timed E
  axes := P.axes.map (Fin.succEmb 3)
  domain := {z | z 0 ∈ T ∧ spaceProj z ∈ P.domain}
  isOpen_domain := (hT.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (P.isOpen_domain.preimage spaceProj.continuous)
  convex_domain :=
    (hTc.linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap).inter
      (P.convex_domain.linear_preimage spaceProj.toLinearMap)
  stable_domain s hs z hz := by
    obtain ⟨h0, hs'⟩ := mem_signGroup_map.1 hs
    refine ⟨?_, ?_⟩
    · simpa [h0] using hz.1
    · rw [spaceProj_signAct]
      exact P.stable_domain _ hs' hz.2
  continuousOn_chart z hz :=
    ContinuousAt.comp_continuousWithinAt (g := E) (f := chartMap A P.index)
      (hE.isLocalDiffeomorphAt _ (hP _ hz.1 _ hz.2)).contMDiffAt.continuousAt
      (((WebProductCylinder.atlas A).continuousOn_chart (none, P.index)).mono
        (fun z hz => ⟨trivial, P.domain_subset hz.2⟩) z hz)
  isOpen_image U hU hUd := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hV := (WebProductCylinder.atlas A).isOpen_image (none, P.index) U hU
      fun z hz => ⟨trivial, P.domain_subset (hUd hz).2⟩
    have h := image_mem_map (m := E) (hV.mem_nhds ⟨z, hz, rfl⟩)
    rw [← image_comp] at h
    exact (hE.isLocalDiffeomorphAt _ (hP _ (hUd hz).1 _ (hUd hz).2)).map_nhds_eq' ▸ h
  chart_eq_iff z hz y hy := by
    refine (hE.injOn.eq_iff (hP _ hz.1 _ hz.2) (hP _ hy.1 _ hy.2)).trans
      (((WebProductCylinder.atlas A).chart_eq_iff (none, P.index) z ⟨trivial, P.domain_subset hz.2⟩
        y ⟨trivial, P.domain_subset hy.2⟩).trans ⟨?_, ?_⟩)
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨h0, hs'⟩ := mem_signGroup_map.1 hs
      exact ⟨s, mem_signGroup_map.2 ⟨h0, P.separated _ hs' _ hz.2
        (spaceProj_signAct s z ▸ hy.2)⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨h0, hs'⟩ := mem_signGroup_map.1 hs
      exact ⟨s, mem_signGroup_map.2 ⟨h0, P.signGroup_subset hs'⟩, rfl⟩
  chart_mem_iff z hz := (hE.mem_iff _ (hP _ hz.1 _ hz.2)).trans <| by
    rw [isFree_map, P.isFree_iff hz.2]
    exact A.chart_mem_iff _ _ (P.domain_subset hz.2)
  contMDiffAt_chart z hz hf :=
    ContMDiffAt.comp (g := E) (f := chartMap A P.index) z
      (hE.isLocalDiffeomorphAt _ (hP _ hz.1 _ hz.2)).contMDiffAt
      (contMDiffAt_chartMap (P.domain_subset hz.2) ((P.isFree_iff hz.2).1 (isFree_map.1 hf)))
  bijective_mfderiv z hz hf := by
    have hf' := (P.isFree_iff hz.2).1 (isFree_map.1 hf)
    have he := hE.isLocalDiffeomorphAt _ (hP _ hz.1 _ hz.2)
    show Function.Bijective (mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (E ∘ chartMap A P.index) z)
    rw [mfderiv_comp z (he.mdifferentiableAt (by simp))
      ((contMDiffAt_chartMap (P.domain_subset hz.2) hf').mdifferentiableAt (by simp))]
    exact (he.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (bijective_mfderiv_chartMap (P.domain_subset hz.2) hf')
  contDiffOn_gram μ ν := ((WebProductCylinder.metric g).contDiffOn_gram (none, P.index) μ ν).mono
    fun z hz => ⟨trivial, P.domain_subset hz.2⟩
  posDef_gram z hz := posDef_blockOne (g.posDef_gram _ _ (P.domain_subset hz.2))
  contDiffOn_field := by
    have hs : MapsTo spaceProj {z : Coord 4 | z 0 ∈ T ∧ spaceProj z ∈ P.domain}
      (A.domain P.index) := fun z hz => P.domain_subset hz.2
    exact contDiffOn_structureOf
      (fun a b => (g.contDiffOn_gram P.index a b).comp spaceProj.contDiff.contDiffOn hs)
      (fun z hz => g.posDef_gram _ _ (hs hz))
      fun k => (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := k)).comp_contDiffOn
        ((ξ.contDiffOn_toFun P.index).comp spaceProj.contDiff.contDiffOn hs)
  square z hz := structureOf_sq (g.posDef_gram _ _ (P.domain_subset hz.2))
    (field_length ξ (P.domain_subset hz.2))
  orthogonal z hz := structureOf_orthogonal (g.posDef_gram _ _ (P.domain_subset hz.2))
    (field_length ξ (P.domain_subset hz.2))
  positive z hz := structureOf_positive (g.posDef_gram _ _ (P.domain_subset hz.2)) _

end Piece

end FarTopology.Excision
