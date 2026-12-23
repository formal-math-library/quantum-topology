/-
The Maslov indices of corresponding classes of a diagram and of its model.
-/
import Canon.Lemmas.FloerAnalysis.BP.CrossingMeasure
import Canon.Lemmas.FloerAnalysis.Stab.ModelSection
import Canon.Lemmas.FloerAnalysis.Stab.ModelSplit
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.IndexShift
import Mathlib.Order.CompletePartialOrder

/-!
# The index of the corresponding class of the model

Let a domain of the model be that of a class of the diagram on the old piece and its value `n` at
the point of the connected sum on the torus.  A quartic section of the model has the signed sum
of the old one less `8 n`, so the Euler measure drops by `2 n`.  The point measures at the old
crossings are unchanged and that at the new crossing is `n`, once for each end.  Hence the two
Maslov indices are equal.

## Main results

* `FloerAnalysis.Stab.pointMeasureAt_oldMap`: the point measures at the old crossings.
* `FloerAnalysis.Stab.pointMeasureAt_newMap`: the point measure at the new crossing.
* `FloerAnalysis.Stab.maslovIndex_model_eq`: equal indices.
-/

open Set Metric HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = Metric.ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {f : D.Surface → ℤ} {g : ModelSurface c → ℤ}

/-- The middle of a quarter of a chart onto the unit disc is in its source. -/
theorem quadrantPoint_onUniv_mem_source {S : Type*} [TopologicalSpace S]
    {e : OpenPartialHomeomorph S ℂ} (ht : e.target = ball 0 1) (j : ZMod 4) :
    quadrantPoint (CornerChart.onUniv e) j ∈ e.source := by
  refine e.map_target ?_
  rw [ht, mem_ball_zero_iff]
  exact (CornerChart.middle_mem_sector j).1

/-- A domain is constant on the coordinate disc. -/
theorem eq_point_of_mem_coord_source {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hc : (c.coord 0).target = Metric.ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    {z : D.Surface} (hz : z ∈ (c.coord 0).source) : f z = f (c.point 0) := by
  have h := coord_source_subset_component (hc := hc) (hdis := hdis) hz
  rw [iUnion_union_distrib] at h
  exact hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
    (fun k => (D.isClosed_circles k).2)
    (fun hp => Set.disjoint_left.1 hdis (c.point_mem 0) (Or.inl hp)) h

/-- **The point measures at the old crossings** are those of the diagram. -/
theorem pointMeasureAt_oldMap {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1}
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hg : FloerAnalysis.IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ g)
    (hold : ∀ p ∈ (oldMap c).source,
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) → g (oldMap c p) = f p)
    {p : D.Surface} (hp : p ∈ Manifold3.circleSet D.lower ∩ Manifold3.circleSet D.upper) :
    pointMeasureAt (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) g (oldMap c p) =
      pointMeasureAt (range ∘ D.lower) (range ∘ D.upper) f p := by
  obtain ⟨hl, hu, -⟩ := notMem_coord_source D c hdis
  have hls : Manifold3.circleSet D.lower ⊆ (oldMap c).source := by
    intro q hq
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    rw [oldMap_source]; exact notMem_small_disc c (hl i t)
  have hus : Manifold3.circleSet D.upper ⊆ (oldMap c).source := by
    intro q hq
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
    rw [oldMap_source]; exact notMem_small_disc c (hu i t)
  obtain ⟨e, ht, hps, he0, hsub, hax⟩ :=
    BP.exists_crossing_chart D hp ((oldMap c).open_source.mem_nhds (hls hp.1))
  have hce := CornerChart.isCrossingChart_onUniv ht hps he0 hax
  set e' := (oldMap c).symm ≫ₕ e with he'
  have ht' : e'.target = ball 0 1 := by
    rw [he', OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, ht]
    exact inter_eq_left.2 fun z hz => hsub (e.map_target (ht ▸ hz))
  have hax' : ∀ q ∈ e'.source,
      (q ∈ curveUnion (range ∘ (modelDiagram D c hc hdis).lower) ↔ (e' q).im = 0) ∧
        (q ∈ curveUnion (range ∘ (modelDiagram D c hc hdis).upper) ↔ (e' q).re = 0) := by
    intro q hq
    obtain ⟨hqt, hqe⟩ := hq
    change q ∈ (oldMap c).target at hqt
    obtain ⟨z, hzs, rfl⟩ : ∃ z ∈ (oldMap c).source, oldMap c z = q :=
      ⟨_, (oldMap c).map_target hqt, (oldMap c).right_inv hqt⟩
    change (oldMap c).symm (oldMap c z) ∈ e.source at hqe
    rw [(oldMap c).left_inv hzs] at hqe
    have key : ∀ {γ : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus},
        (⋃ i, range (γ i)) ⊆ (oldMap c).source → range δ ⊆ range torusLower ∪ range torusUpper →
        (oldMap c z ∈ ⋃ i, range (modelCircles D c γ δ i) ↔ z ∈ ⋃ i, range (γ i)) := by
      intro γ δ hγ hδ
      rw [iUnion_range_modelCircles, mem_union, or_iff_left fun h =>
        oldMap_notMem_newMap_image c hzs
          (Set.disjoint_union_right.2 disjoint_torusCoord_source) hc (image_mono hδ h)]
      exact (oldMap c).injOn.mem_image_iff hγ hzs
    change (oldMap c z ∈ ⋃ i, range (modelCircles D c D.lower torusLower i) ↔ _) ∧
      (oldMap c z ∈ ⋃ i, range (modelCircles D c D.upper torusUpper i) ↔ _)
    rw [key hls subset_union_left, key hus subset_union_right]
    simpa [he', (oldMap c).left_inv hzs, Manifold3.circleSet] using hax z hqe
  have hce' := CornerChart.isCrossingChart_onUniv (A := curveUnion _) (B := curveUnion _) ht'
    (p := oldMap c p) ⟨(oldMap c).map_source (hls hp.1),
      show (oldMap c).symm (oldMap c p) ∈ e.source by rwa [(oldMap c).left_inv (hls hp.1)]⟩
    (by rw [he', OpenPartialHomeomorph.trans_apply, (oldMap c).left_inv (hls hp.1), he0]) hax'
  refine (BP.pointMeasureAt_eq_of_chart (a := range ∘ (modelDiagram D c hc hdis).lower)
    (b := range ∘ (modelDiagram D c hc hdis).upper) (fun q hq r hr =>
      hg.eq_of_mem_connectedComponentIn (fun k => ((modelDiagram D c hc hdis).isClosed_circles k).1)
        (fun k => ((modelDiagram D c hc hdis).isClosed_circles k).2) hq hr) hce').trans ?_
  rw [BP.pointMeasureAt_eq_of_chart (a := range ∘ D.lower) (b := range ∘ D.upper)
      (fun q hq r hr => hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
        (fun k => (D.isClosed_circles k).2) hq hr) hce]
  congr 1
  refine Finset.sum_congr rfl fun j _ => congrArg Int.cast ?_
  exact hold _ (hsub (quadrantPoint_onUniv_mem_source ht j)) (quadrantPoint_mem_offCurves hce j)

/-- **The point measure at the new crossing** is the value at the point of the connected sum. -/
theorem pointMeasureAt_newMap {x y : (modelDiagram D c hc hdis).Generator}
    {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1} {n : ℤ}
    (hg : FloerAnalysis.IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ g)
    (hnew : ∀ t ∈ (newMap c).source, t ∉ range torusLower ∪ range torusUpper →
      g (newMap c t) = n) :
    pointMeasureAt (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) g (newMap c (AngleTorus.mk 1 1)) = n := by
  have hs : AngleTorus.mk 1 1 ∈ (newMap c).source :=
    torusCircles_subset_source c hc (Or.inl ⟨1, rfl⟩)
  have hp : newMap c (AngleTorus.mk 1 1) ∈ Manifold3.circleSet (modelDiagram D c hc hdis).lower ∩
      Manifold3.circleSet (modelDiagram D c hc hdis).upper := by
    constructor
    · change _ ∈ ⋃ i, range (modelCircles D c D.lower torusLower i)
      rw [iUnion_range_modelCircles]
      exact Or.inr (mem_image_of_mem _ ⟨1, rfl⟩)
    · change _ ∈ ⋃ i, range (modelCircles D c D.upper torusUpper i)
      rw [iUnion_range_modelCircles]
      exact Or.inr (mem_image_of_mem _ ⟨1, rfl⟩)
  obtain ⟨e, ht, hps, he0, hsub, hax⟩ := BP.exists_crossing_chart (modelDiagram D c hc hdis) hp
    ((newMap c).open_target.mem_nhds ((newMap c).map_source hs))
  have hce := CornerChart.isCrossingChart_onUniv ht hps he0 hax
  rw [BP.pointMeasureAt_eq_of_chart (a := range ∘ (modelDiagram D c hc hdis).lower)
    (b := range ∘ (modelDiagram D c hc hdis).upper)
    (fun q hq r hr => hg.eq_of_mem_connectedComponentIn
      (fun k => ((modelDiagram D c hc hdis).isClosed_circles k).1)
      (fun k => ((modelDiagram D c hc hdis).isClosed_circles k).2) hq hr) hce]
  have hval : ∀ j, g (quadrantPoint (CornerChart.onUniv e) j) = n := by
    intro j
    have hqt : (quadrantPoint (CornerChart.onUniv e) j : ModelSurface c) ∈ (newMap c).target :=
      hsub (quadrantPoint_onUniv_mem_source ht j)
    have hoff := quadrantPoint_mem_offCurves (a := range ∘ (modelDiagram D c hc hdis).lower)
      (b := range ∘ (modelDiagram D c hc hdis).upper) hce j
    refine (congrArg g ((newMap c).right_inv hqt).symm).trans
      (hnew _ ((newMap c).map_target hqt) fun hm => ?_)
    suffices h : newMap c ((newMap c).symm (quadrantPoint (CornerChart.onUniv e) j)) ∈
        curveUnion (range ∘ (modelDiagram D c hc hdis).lower) ∪
          curveUnion (range ∘ (modelDiagram D c hc hdis).upper) from
      hoff (mem_of_eq_of_mem ((newMap c).right_inv hqt).symm h)
    rcases hm with hm | hm
    · refine Or.inl ?_
      change _ ∈ ⋃ i, range (modelCircles D c D.lower torusLower i)
      rw [iUnion_range_modelCircles]
      exact Or.inr (mem_image_of_mem _ hm)
    · refine Or.inr ?_
      change _ ∈ ⋃ i, range (modelCircles D c D.upper torusUpper i)
      rw [iUnion_range_modelCircles]
      exact Or.inr (mem_image_of_mem _ hm)
  refine (congrArg (· / 4) (Finset.sum_congr rfl fun j _ => congrArg Int.cast (hval j))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, ZMod.card]
  simp

/-- **Corresponding classes have equal indices.** -/
theorem maslovIndex_model_eq (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    (ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1)
    (f : D.Surface → ℤ) (g : ModelSurface c → ℤ) (μ ν : ℤ)
    (hold : ∀ p ∈ (oldMap c).source,
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) → g (oldMap c p) = f p)
    (hnew : ∀ t ∈ (newMap c).source, t ∉ range torusLower ∪ range torusUpper →
      g (newMap c t) = f (c.point 0))
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hg : FloerAnalysis.IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ g)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hν : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ ν) :
    ν = μ := by
  obtain ⟨σ, Z, sgn, ψ₀, hσ, hzero, hsgn, hσa, hψ, hσb, hψX, -⟩ :=
    RegionIndex.exists_quarticSection D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      D.contMDiff_lower D.contMDiff_upper
  have hψ' : ∀ k, Continuous fun t => ψ₀ (D.upper k t) := fun k =>
    hψ.comp (D.isCurveFamily_upper.continuous k)
  obtain ⟨σ', Z', sgn', ψ', hσ', hzero', hsgn', hσa', hψc', hσb', hψX', hsum⟩ :=
    exists_modelSection D c hc hdis hσ hzero hsgn hσa hψ' hσb hψX
  have hD := IND.index_eq_sum_of_section D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    hσ hzero hsgn hσa hψ' hσb hψX x.2 y.2 hμ hf
  have hM := IND.index_eq_sum_of_section (modelDiagram D c hc hdis).isCurveFamily_lower
    (modelDiagram D c hc hdis).isCurveFamily_upper (modelDiagram D c hc hdis).crosses
    hσ' hzero' hsgn' hσa' hψc' hσb' hψX' (modelGenerator hc hdis x).2
    (modelGenerator hc hdis y).2 hν hg
  have hS := congrArg (Int.cast : ℤ → ℚ)
    (hsum f g (fun z hz => eq_point_of_mem_coord_source hf hc hdis hz) hold)
  have hP : ∀ z : D.Generator,
      pointMeasure (range ∘ (modelDiagram D c hc hdis).lower)
          (range ∘ (modelDiagram D c hc hdis).upper) g (modelGenerator hc hdis z).1 =
        (f (c.point 0) : ℚ) + pointMeasure (range ∘ D.lower) (range ∘ D.upper) f z.1 := by
    intro z
    simp only [pointMeasure]
    rw [show points (modelGenerator hc hdis z).1 = _ from
      (congrArg points (coe_modelGenerator z)).trans (points_gluePoint _),
      Multiset.map_cons, Multiset.sum_cons, Multiset.map_map]
    refine congrArg₂ (· + ·) (pointMeasureAt_newMap hg hnew)
      (congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_))
    exact pointMeasureAt_oldMap hf hg hold
      ((BP.isCrossing_iff D).1 (D.isCrossing_of_mem_points z hp))
  rw [hP, hP] at hM
  rw [Int.cast_sub, Int.cast_mul] at hS
  have hM' : (ν : ℚ) = ((∑ q ∈ Z', sgn' q * g q : ℤ) : ℚ) / 4 +
      ((f (c.point 0) : ℚ) + pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1) +
      ((f (c.point 0) : ℚ) + pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1) := hM
  have : (ν : ℚ) = μ := by
    rw [hM', hS, hD]
    push_cast
    ring
  exact_mod_cast this

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab
