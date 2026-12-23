/-
Smooth frames of a bundle over the orbifold of a bifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ImTurn
import Canon.Lemmas.FurtherProofs.Orbifold.LocalMove
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ConvexFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OverCharts

/-!
# Frames of bundles over the orbifold of a bifold

The gauges of a bundle of quaternion algebras over the orbifold of a bifold are read along changes
of charts to the manifold over the bifold.  At the free points two of them differ by smooth factors,
which extend to the singular points.  So the bundle has a smooth frame in each chart on a convex
domain.

## Main definitions

* `FurtherProofs.Orbifold.Official.gaugeAlong F k j ψ`: gauges along changes of charts.
* `FurtherProofs.Orbifold.Official.IsChartFrame F i V`: smooth frames in a chart.

## Main results

* `FurtherProofs.Orbifold.Official.isSmoothChange_gaugeAlong`: changes of gauges.
* `FurtherProofs.Orbifold.Official.exists_isChartFrame`: frames.
* `FurtherProofs.Orbifold.Official.IsChartFrame.exists_factor`: changes of frames.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis
open GaugeAnalysis.BifoldConnection (dense_setOf_isFree)
open FurtherProofs.InstantonKnot.Official (contDiff_imTurn imTurn imTurn_trans isRotation_imTurn)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  {T : MetricFrame 𝓘(ℝ, Coord n) (Bifold A) n} (F : QuaternionBundle T)

/-- The gauge `k` of the bundle along the change of charts `ψ` to a chart of the manifold over the
bifold. -/
def gaugeAlong (k : T.cover.Index) (j : charts A) (ψ : Coord n → Coord n) (y : Coord n) : End3 :=
  imTurn (F.cover.turn k (Over.mk j (ψ y)))

/-- The rotations `V` are a smooth frame of the bundle in the chart `i`: at the free points they
turn the fibre to `ℝ³`, and near each point they differ by a smooth factor from the gauges. -/
structure IsChartFrame (i : A.Index) (V : Coord n → End3) : Prop where
  isRotation (x : Coord n) : IsRotation (V x)
  isSmoothChange {j : charts A} {U : Set (Coord n)} {ψ : Coord n → Coord n} {x : Coord n}
    {k : T.cover.Index} : A.IsLift i j U ψ → x ∈ U → Over.mk j (ψ x) ∈ T.cover.source k →
      IsSmoothChange {y | IsFree (A.axes i) y} x (gaugeAlong F k j ψ) V

variable {F}

/-- **The gauges along two changes of charts** differ by smooth factors, also at singular points. -/
theorem isSmoothChange_gaugeAlong {i : A.Index} {j j' : charts A} {U U' : Set (Coord n)}
    {ψ ψ' : Coord n → Coord n} (h : A.IsLift i j U ψ) (h' : A.IsLift i j' U' ψ') {x : Coord n}
    (hx : x ∈ U) (hx' : x ∈ U') {k k' : T.cover.Index} (hk : Over.mk j (ψ x) ∈ T.cover.source k)
    (hk' : Over.mk j' (ψ' x) ∈ T.cover.source k') :
    IsSmoothChange {y | IsFree (A.axes i) y} x (gaugeAlong F k j ψ) (gaugeAlong F k' j' ψ') := by
  obtain ⟨e, he, hxe, heU, hea⟩ := exists_isChartOver h hx
  obtain ⟨e', he', hxe', -, hea'⟩ := exists_isChartOver h' hx'
  obtain ⟨φ, hφ, hφe⟩ := he.exists_isMove he'
  obtain ⟨W, hW, hW1⟩ := (F.toMetricBundle.isIdentificationOn_of_isMove hφ).exists_isCovered
  refine ⟨(e.source ∩ e ⁻¹' T.cover.source k) ∩ (e'.source ∩ e' ⁻¹' T.cover.source k'), fun y =>
    imTurn (F.cover.readMap F.cover φ W k' k (e y)),
    (e.isOpen_inter_preimage (T.cover.isOpen_source k)).inter
      (e'.isOpen_inter_preimage (T.cover.isOpen_source k')),
    ⟨⟨hxe, by rwa [mem_preimage, hea]⟩, hxe', by rwa [mem_preimage, hea']⟩, fun y hy => ?_,
    fun y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := hφe hy.1.1 hy.2.1
    have h3 := (hW k' k (e y) h1 (by rw [h2]; exact hy.2.2) hy.1.2).comp y
      (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hy.1.1))
    exact (contDiff_imTurn.contDiffAt.comp y h3.contDiffAt).contDiffWithinAt
  · obtain ⟨h1, h2⟩ := hφe hy.1.1.1 hy.1.2.1
    have h3 := hW1 _ ⟨h1, he.mem_regular hy.1.1.1 (h.2.1 (heU hy.1.1.1)) hy.2⟩
    have h4 : F.cover.turn k' (e' y) = (F.cover.turn k (e y)).trans
        ((F.cover.turn k (e y)).symm.trans ((W (e y)).trans (F.cover.turn k' (φ (e y))))) := by
      rw [h2, h3]
      exact LinearIsometryEquiv.ext fun p => by simp
    rw [gaugeAlong, gaugeAlong, ← hea, ← hea', h4, imTurn_trans (F.turn_mul k _)]
    rfl

theorem isRotation_gaugeAlong (F : QuaternionBundle T) (k : T.cover.Index) (j : charts A)
    (ψ : Coord n → Coord n) (y : Coord n) : IsRotation (gaugeAlong F k j ψ y) :=
  isRotation_imTurn (F.turn_mul k _)

/-- **Smooth frames** in a chart on a convex domain. -/
theorem exists_isChartFrame (F : QuaternionBundle T) {i : A.Index} (hi : Convex ℝ (A.domain i)) :
    ∃ V, IsChartFrame F i V := by
  let k (x : Coord n) := T.cover.index (chosen i x)
  have key {x} (hx : x ∈ A.domain i) : ∃ U, A.IsLift i (chosen i x).index U (toChosen i x) ∧
      x ∈ U ∧ Over.mk (chosen i x).index (toChosen i x x) ∈ T.cover.source (k x) := by
    obtain ⟨e, -, hxe, hex, hl, hea⟩ := exists_chosenChart hx
    refine ⟨_, hl, hxe, ?_⟩
    rw [← hea, hex]
    exact T.cover.mem_source_index _
  have h0 (x) (hx : x ∈ A.domain i) : ∀ᶠ y in 𝓝 x, IsSmoothChange {y | IsFree (A.axes i) y} y
      (gaugeAlong F (k x) (chosen i x).index (toChosen i x))
      (gaugeAlong F (k y) (chosen i y).index (toChosen i y)) := by
    obtain ⟨U, h, hxU, hk⟩ := key hx
    have h1 : ContinuousOn (fun y => Over.mk (chosen i x).index (toChosen i x y)) U :=
      (Over.contMDiffOn_mk _).continuousOn.comp h.2.2.2.1.continuousOn h.2.2.1
    filter_upwards [h.1.mem_nhds hxU, (h1.continuousAt (h.1.mem_nhds hxU)).preimage_mem_nhds
      ((T.cover.isOpen_source _).mem_nhds hk)] with y hy hy'
    obtain ⟨U', h', hy'', hk'⟩ := key (h.2.1 hy)
    exact isSmoothChange_gaugeAlong h h' hy hy'' hy' hk'
  obtain ⟨V, hV, hV'⟩ := exists_isFrameOn (dense_setOf_isFree (A.axes i))
    (fun x => isRotation_gaugeAlong F _ _ _) h0 (A.isOpen_domain i) hi
  refine ⟨V, hV, fun {j U ψ x l} h hx hl => ?_⟩
  obtain ⟨U', h', hx', hk'⟩ := key (h.2.1 hx)
  exact (isSmoothChange_gaugeAlong h h' hx hx' hl hk').trans (hV' x (h.2.1 hx))

/-- Smooth frames in two charts differ by smooth factors along changes of charts. -/
theorem IsChartFrame.exists_factor {i j : A.Index} {V V' : Coord n → End3} (h : IsChartFrame F i V)
    (h' : IsChartFrame F j V') {U : Set (Coord n)} {ψ : Coord n → Coord n} (hψ : A.IsLift i j U ψ) :
    ∃ k : Coord n → End3, ContDiffOn ℝ ∞ k U ∧ (∀ y, IsRotation (k y)) ∧
      ∀ y ∈ U, IsFree (A.axes i) y → k y * V y = V' (ψ y) := by
  have key (x) (hx : x ∈ U) :
      IsSmoothChange {y | IsFree (A.axes i) y} x V fun y => V' (ψ y) := by
    -- read both frames in a gauge along a change of charts from `j`
    obtain ⟨W, φ, hφ, hW, -, -⟩ := exists_toChosen (hψ.2.2.1 hx)
    set l := (chosen j (ψ x)).index
    have h1 := T.cover.mem_source_index (Over.mk l (φ (ψ x)))
    obtain ⟨O, c, hO, hxO, hc, hcV⟩ := h'.isSmoothChange hφ hW h1
    refine ((h.isSmoothChange (isLift_comp hψ hφ) ⟨hx, hW⟩ h1).symm (isRotation_gaugeAlong F _ _ _)
      h.isRotation).trans ⟨U ∩ ψ ⁻¹' O, c ∘ ψ,
        hψ.2.2.2.1.continuousOn.isOpen_inter_preimage hψ.1 hO,
        ⟨hx, hxO⟩, hc.comp (hψ.2.2.2.1.mono inter_subset_left) fun _ hr => hr.2, fun y hy => ?_⟩
    exact hcV (ψ y) ⟨hy.1.2, (isFree_iff_of_isLift hψ hy.1.1).2 hy.2⟩
  obtain ⟨k, hk, hk', he⟩ := exists_smoothFactor h.isRotation (fun y => h'.isRotation (ψ y))
    (dense_setOf_isFree (A.axes i)) hψ.1 key
  exact ⟨k, hk, hk', fun y hy hf => he y ⟨hy, hf⟩⟩

end FurtherProofs.Orbifold.Official
