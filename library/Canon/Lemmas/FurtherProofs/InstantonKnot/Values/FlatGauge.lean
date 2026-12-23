/-
A flat connection is trivial along a simply connected space.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocallyConstantCocycle
import Canon.Lemmas.GaugeAnalysis.Irreducible.Frames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PairFrame

/-!
# Flat connections along simply connected spaces

A flat connection of a bundle with structure group `SO(3)` has parallel frames near each point.
Two of them differ by a locally constant rotation, so along a map of a simply connected space they
can be turned to one parallel frame.

## Main definitions

* `FurtherProofs.InstantonKnot.FlatGauge`: a section of a chart with a parallel gauge.
* `FurtherProofs.InstantonKnot.FlatGauge.change`: the rotation between two of them.
* `FurtherProofs.InstantonKnot.IsParallelAlong`: rotations which turn them to one frame.

## Main result

* `FurtherProofs.InstantonKnot.exists_isParallelAlong`: they exist on simply connected spaces.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.Excision.ParallelFrame FarTopology.Excision.FrameHolonomy
open InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The group of the rotations of three-space. -/
def rotations : Subgroup (unitary End3) where
  carrier := {u | IsRotation (u : End3)}
  mul_mem' := isRotation_mul
  one_mem' := isRotation_one
  inv_mem' := isRotation_star

open Classical in
/-- A rotation as an element of this group. -/
def toRotations (h : End3) : rotations :=
  if hh : IsRotation h then ⟨⟨h, Unitary.mem_iff.2 ⟨hh.1, mul_star_of_isRotation hh⟩⟩, hh⟩ else 1

/-- The element of the group is the rotation. -/
theorem coe_toRotations {h : End3} (hh : IsRotation h) :
    ((toRotations h : unitary End3) : End3) = h := by
  rw [toRotations, dif_pos hh]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A} {B : FrameOneForm A}

/-- A section of a chart and a gauge on its values which carries the connection to zero. -/
structure FlatGauge (B : FrameOneForm A) extends ChartSection A where
  /-- The gauge. -/
  gauge : Coord 3 → ℍ[ℝ]
  isFlatGauge : IsFlatGauge B index (toFun '' baseSet) gauge

namespace FlatGauge

variable (k l o : FlatGauge B) {m : M}

/-- The gauge as a function on the manifold. -/
def turn (m : M) : ℍ[ℝ] := k.gauge (k.toFun m)

variable {k l o}

/-- The gauge has length one. -/
theorem norm_turn (hm : m ∈ k.baseSet) : ‖k.turn m‖ = 1 :=
  (k.isFlatGauge _ (mem_image_of_mem _ hm)).1

/-- The gauge is continuous. -/
theorem continuousAt_turn (hm : m ∈ k.baseSet) : ContinuousAt k.turn m :=
  ContinuousAt.comp (g := k.gauge) (k.isFlatGauge _ (mem_image_of_mem _ hm)).2.continuousAt
    (k.continuousAt_toFun hm)

/-- The parallel frames of two gauges differ by this rotation. -/
def change (P : BifoldBundle A) (k l : FlatGauge B) (m : M) : End3 :=
  conjTurn (l.turn m) * cocycle P l.toChartSection k.toChartSection m * star (conjTurn (k.turn m))

/-- The rotation of a gauge. -/
theorem isRotation_turn (hm : m ∈ k.baseSet) : IsRotation (conjTurn (k.turn m)) :=
  Official.isRotation_of_lifts (liftsRotation_conjTurn (norm_turn hm))

/-- The changes of parallel frames are rotations. -/
theorem isRotation_change (hk : m ∈ k.baseSet) (hl : m ∈ l.baseSet) :
    IsRotation (change P k l m) :=
  isRotation_mul (isRotation_mul (isRotation_turn hl) (isRotation_cocycle hl hk))
    (isRotation_star (isRotation_turn hk))

/-- The changes of parallel frames compose. -/
theorem change_mul_change (hk : m ∈ k.baseSet) (hl : m ∈ l.baseSet) (ho : m ∈ o.baseSet) :
    change P l o m * change P k l m = change P k o m := by
  have h := (isRotation_turn hl).1
  simp only [change, mul_assoc]
  rw [← mul_assoc (star (conjTurn (l.turn m))), h, one_mul, ← mul_assoc (cocycle P _ _ m),
    cocycle_mul ho hl hk]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **The changes of parallel frames are locally constant.** -/
theorem eventually_change_eq (hB : P.IsConnection B) (hk : m ∈ k.baseSet) (hl : m ∈ l.baseSet) :
    ∀ᶠ z in 𝓝 m, change P k l z = change P k l m := by
  have hlift := l.toChartSection.isLift k.index
  have hkm := k.chart_toFun m hk
  have hopen : k.toFun '' k.baseSet ∩ (A.domain k.index ∩ A.chart k.index ⁻¹' l.baseSet) ∈
      𝓝 (k.toFun m) :=
    inter_mem ((Official.isOpen_image_section k.toChartSection).mem_nhds (mem_image_of_mem _ hk))
      (hlift.1.mem_nhds ⟨k.mapsTo hk, by rwa [mem_preimage, hkm]⟩)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hopen
  choose! q hq using fun (z : M) (hz : z ∈ k.baseSet ∩ l.baseSet) =>
    exists_lifts (isRotation_cocycle (P := P) hz.2 hz.1)
  have hcc : ∀ t ∈ Metric.ball (k.toFun m) r, A.chart k.index t ∈ k.baseSet ∩ l.baseSet ∧
      k.toFun (A.chart k.index t) = t := fun t ht => by
    obtain ⟨⟨z, hz, rfl⟩, -, hzl⟩ := hball ht
    rw [mem_preimage, k.chart_toFun z hz] at hzl
    rw [k.chart_toFun z hz]
    exact ⟨⟨hz, hzl⟩, rfl⟩
  have key := fun t (ht : t ∈ Metric.ball (k.toFun m) r) v =>
    conj_change_const (P := P) hB hlift k.isFlatGauge l.isFlatGauge Metric.isOpen_ball
      (convex_ball (k.toFun m) r).isPreconnected (fun t ht => ⟨(hball ht).2, (hball ht).1,
        mem_image_of_mem _ (hball ht).2.2, isFree_of_mem_domain (hball ht).2.1⟩)
      (q := fun t => q (A.chart k.index t)) (fun t ht => by
        have h := hq _ (hcc t ht).1
        rwa [cocycle, (hcc t ht).2] at h) ht (Metric.mem_ball_self hr) v
  have hL : ∀ z ∈ k.baseSet ∩ l.baseSet, LiftsRotation (l.turn z * q z * star (k.turn z))
      (change P k l z) := fun z hz =>
    lifts_mul (lifts_mul (liftsRotation_conjTurn (norm_turn hz.2)) (hq z hz))
      (lifts_star (liftsRotation_conjTurn (norm_turn hz.1))).1
  filter_upwards [k.isOpen_baseSet.mem_nhds hk, l.isOpen_baseSet.mem_nhds hl,
    (k.continuousAt_toFun hk).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)] with z hzk hzl hzr
  refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
  rw [(hL z ⟨hzk, hzl⟩).2, (hL m ⟨hk, hl⟩).2]
  have h := key _ hzr v
  simp only [Function.comp_apply, k.chart_toFun z hzk, hkm] at h
  exact h

/-- A flat connection has a parallel frame near each point. -/
theorem exists_mem_baseSet (hB : P.IsConnection B)
    (hflat : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0) (m : M) :
    ∃ k : FlatGauge B, m ∈ k.baseSet := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
  obtain ⟨r, hr, g, hsub, hg, -⟩ := exists_flatGauge hB (hflat i) (univ_mem (f := 𝓝 x)) hx
  obtain ⟨σ, rfl, hmσ, hσx⟩ := exists_chartSection i hx
  have hN : IsOpen (σ.baseSet ∩ σ.toFun ⁻¹' Metric.ball x r) :=
    σ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage σ.isOpen_baseSet Metric.isOpen_ball
  refine ⟨⟨Official.restrictSection σ hN, g, ?_⟩, hmσ, hmσ, by
    rw [mem_preimage, hσx]
    exact Metric.mem_ball_self hr⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hg _ hz.2.2

/-- A gauge on a smaller set. -/
def restrict (k : FlatGauge B) {N : Set M} (hN : IsOpen N) : FlatGauge B where
  toChartSection := Official.restrictSection k.toChartSection hN
  gauge := k.gauge
  isFlatGauge := fun _ hx => k.isFlatGauge _ (image_mono inter_subset_left hx)

end FlatGauge

/-- The rotations `r` turn the parallel frames along the map `f` to one frame. -/
structure IsParallelAlong {X : Type*} [TopologicalSpace X] (P : BifoldBundle A) (f : X → M)
    (r : FlatGauge B → X → End3) : Prop where
  isRotation : ∀ k x, IsRotation (r k x)
  eventually_eq : ∀ k x, f x ∈ k.baseSet → ∀ᶠ y in 𝓝 x, r k y = r k x
  change_mul : ∀ k l x, f x ∈ k.baseSet → f x ∈ l.baseSet →
    FlatGauge.change P k l (f x) * r k x = r l x

/-- Parallel frames are carried along maps of the source. -/
theorem IsParallelAlong.comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → M}
    {r : FlatGauge B → X → End3} (h : IsParallelAlong P f r) {g : Y → X} (hg : Continuous g) :
    IsParallelAlong P (f ∘ g) fun k y => r k (g y) :=
  ⟨fun k y => h.isRotation k (g y), fun k y hy =>
    hg.continuousAt.eventually (h.eventually_eq k (g y) hy), fun k l y => h.change_mul k l (g y)⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **Parallel frames along simply connected spaces.** -/
theorem exists_isParallelAlong (hB : P.IsConnection B)
    (hflat : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature B i x μ ν = 0) {X : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {f : X → M}
    (hf : Continuous f) : ∃ r : FlatGauge B → X → End3, IsParallelAlong P f r := by
  obtain ⟨r, h1, h2⟩ := FurtherTheory.FloerNaturality.exists_mul_eq_of_cocycle
    (U := fun k : FlatGauge B => f ⁻¹' k.baseSet) (fun k => k.isOpen_baseSet.preimage hf)
    (fun x => FlatGauge.exists_mem_baseSet hB hflat (f x))
    (g := fun k l x => toRotations (FlatGauge.change P k l (f x)))
    (fun k l x hx => by
      filter_upwards [hf.continuousAt.eventually (FlatGauge.eventually_change_eq hB hx.1 hx.2)]
        with y hy
      rw [hy])
    fun k l o x hx => Subtype.ext (Subtype.ext (by
      show ((toRotations _ : unitary End3) : End3) * ((toRotations _ : unitary End3) : End3) = _
      rw [coe_toRotations (FlatGauge.isRotation_change hx.1.2 hx.2),
        coe_toRotations (FlatGauge.isRotation_change hx.1.1 hx.1.2),
        coe_toRotations (FlatGauge.isRotation_change hx.1.1 hx.2),
        FlatGauge.change_mul_change hx.1.1 hx.1.2 hx.2]))
  refine ⟨fun k x => ((r k x : unitary End3) : End3), fun k x => (r k x).2, fun k x hx => ?_,
    fun k l x hk hl => ?_⟩
  · filter_upwards [h1 k x hx] with y hy
    rw [hy]
  · show _ = ((r l x : unitary End3) : End3)
    rw [← h2 k l x ⟨hk, hl⟩]
    show _ = ((toRotations _ : unitary End3) : End3) * _
    rw [coe_toRotations (FlatGauge.isRotation_change hk hl)]

end FurtherProofs.InstantonKnot
