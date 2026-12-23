/-
Metrics on the manifold over an orbifold which the moves keep.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CompositeIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OtherGauges
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Space

/-!
# Invariant metrics

A Riemannian metric on the manifold over an orbifold for which the moves are isometries is a metric
on the orbifold.  Its frame at a point is carried from the chosen point of the fibre, and its gauges
are carried by composites of moves.

## Main definitions

* `FurtherProofs.Orbifold.OrbifoldSpace.word`: composites of moves.
* `FurtherProofs.Orbifold.InvariantMetric.metricFrame`: the metric on the orbifold.
-/

open scoped Manifold ContDiff Topology Matrix MeasureTheory
open Set Manifold Filter
open FurtherProofs.InstantonKnot (sum_mul_smul transpose_mul_of_mem transpose_mem
  isLocalFrameOn_push push push_apply)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

namespace OrbifoldSpace

/-- Composites of moves. -/
def word : List (Move I X) → OpenPartialHomeomorph (Cover I X) (Cover I X)
  | [] => .refl _
  | m :: w => (word w).trans (move m)

/-- Maps over the same map which agree at a point with a regular value agree near it. -/
theorem eventuallyEq_of_proj {Z : Type*} [TopologicalSpace Z] {z : Z} {f g : Z → Cover I X}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z) (hz : f z ∈ regular) (h : f z = g z)
    (hp : ∀ᶠ w in 𝓝 z, proj (f w) = proj (g w)) : f =ᶠ[𝓝 z] g := by
  obtain ⟨W, hW, hzW, -, hi⟩ := exists_injOn_proj hz
  filter_upwards [hf (hW.mem_nhds hzW), hg (hW.mem_nhds (h ▸ hzW)), hp] with w h1 h2 h3
    using hi h1 h2 h3

/-- At matched points the composite of the chosen move with another one is the chosen move. -/
theorem IsMatched.comp_eventuallyEq {m : Move I X} {y : Cover I X} (h : IsMatched m y) :
    move m ∘ move (base y) =ᶠ[𝓝 (lift (proj y))] move (base (move m y)) := by
  have hp := proj_move m h.1
  obtain hy | ⟨hy, hb⟩ := h.2
  · have h1 := lift_mem_source y
    have h2 := lift_mem_source (move m y)
    rw [hp] at h2
    have h3 := move_base (move m y)
    rw [hp] at h3
    refine eventuallyEq_of_proj ?_ ((move _).continuousAt h2) ?_ ?_ ?_
    · refine ContinuousAt.comp ?_ ((move _).continuousAt h1)
      rw [move_base]
      exact (move m).continuousAt h.1
    · rw [Function.comp_apply, move_base]
      exact (move_mem_regular_iff m h.1).2 hy
    · rw [Function.comp_apply, move_base, h3]
    · have h4 : Tendsto (move (base y)) (𝓝 (lift (proj y))) (𝓝 y) := by
        have := ((move (base y)).continuousAt h1).tendsto
        rwa [move_base] at this
      filter_upwards [(move (base y)).open_source.mem_nhds h1,
        (move (base (move m y))).open_source.mem_nhds h2,
        h4.eventually ((move m).open_source.mem_nhds h.1)] with z hz hz' hz''
      rw [Function.comp_apply, proj_move m hz'', proj_move _ hz, proj_move _ hz']
  · rw [hb]
    have h1 := base_lift (I := I) (proj y)
    rw [← hy] at h1 ⊢
    exact h1.mono fun z hz => congrArg (move m) hz

end OrbifoldSpace

namespace InvariantMetric

variable {n : ℕ} {T : InstantonKnot.MetricFrame I (Cover I X) n}
  (hT : ∀ m : Move I X, T.IsIsometry T (move m))

/-- The rotation from the frame to the frame which a move carries. -/
def spin (m : Move I X) : Cover I X → Matrix (Fin n) (Fin n) ℝ := (hT m).exists_regauge.choose

theorem spin_mem (m : Move I X) (y : Cover I X) :
    spin hT m y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  (hT m).exists_regauge.choose_spec.choose y

theorem measurable_spin (m : Move I X) (i l : Fin n) :
    Measurable[borel (Cover I X)] fun y => spin hT m y i l :=
  (hT m).exists_regauge.choose_spec.choose_spec.choose i l

theorem mfderiv_move_frame {m : Move I X} {y : Cover I X} (hy : y ∈ (move m).source) (i : Fin n) :
    mfderiv I I (move m) y (T.frame i y) = ∑ l, spin hT m (move m y) i l • T.frame l (move m y) :=
  (hT m).exists_regauge.choose_spec.choose_spec.choose_spec.1.mfderiv_frame i y hy

/-- A function which is measurable for each choice of the move is measurable for the chosen one. -/
theorem _root_.FurtherProofs.Orbifold.OrbifoldSpace.measurable_comp_base {β : Type*}
    [MeasurableSpace β] {f : Move I X → Cover I X → β} (hf : ∀ m, Measurable (f m)) :
    Measurable fun y => f (base y) y := by
  let _ : MeasurableSpace (Move I X) := ⊤
  exact (measurable_from_prod_countable_right (f := fun q : Move I X × Cover I X => f q.1 q.2)
    hf).comp ((measurable_to_countable' fun m => measurableSet_base m).prodMk measurable_id)

/-- The frame which is carried from the chosen point of each fibre. -/
def carried : InstantonKnot.MetricFrame I (Cover I X) n :=
  T.regauge (fun y => spin hT (base y) y) (fun y => spin_mem hT _ y) fun i l => by
    rw [← BorelSpace.measurable_eq (α := Cover I X)]
    refine measurable_comp_base (f := fun m y => spin hT m y i l) fun m => ?_
    rw [BorelSpace.measurable_eq (α := Cover I X)]
    exact measurable_spin hT m i l

theorem frame_carried (i : Fin n) (y : Cover I X) : ((carried hT).frame i y : E) =
    mfderiv I I (move (base y)) (lift (proj y)) (T.frame i (lift (proj y))) := by
  have h1 := mfderiv_move_frame hT (lift_mem_source y) i
  rw [h1, move_base]
  rfl

/-- At matched points the moves carry the frame to the frame. -/
theorem mfderiv_frame_carried {m : Move I X} {y : Cover I X} (h : IsMatched m y) (i : Fin n) :
    mfderiv I I (move m) y ((carried hT).frame i y) = (carried hT).frame i (move m y) := by
  have hd {m : Move I X} {z : Cover I X} (hz : z ∈ (move m).source) :
      MDifferentiableAt I I (move m) z :=
    ((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have h1 := lift_mem_source y
  have h2 := mfderiv_comp (lift (proj y)) (g := move m) (by rw [move_base]; exact hd h.1) (hd h1)
  rw [h.comp_eventuallyEq.mfderiv_eq] at h2
  have h3 := frame_carried hT i (move m y)
  rw [proj_move m h.1] at h3
  refine Eq.trans ?_ h3.symm
  refine Eq.trans ?_ (congrArg (fun L : TangentSpace I (lift (proj y)) →L[ℝ] E =>
    L (T.frame i (lift (proj y)))) h2).symm
  exact (congrArg (mfderiv I I (move m) y) (frame_carried hT i y)).trans
    (congrArg (fun z => (mfderiv I I (move m) z (mfderiv I I (move (base y)) (lift (proj y))
      (T.frame i (lift (proj y))) : E) : E)) (move_base y).symm)

/-- At matched points the rotations of the frames compose. -/
theorem spin_base {m : Move I X} {y : Cover I X} (h : IsMatched m y) :
    spin hT (base (move m y)) (move m y) = spin hT (base y) y * spin hT m (move m y) := by
  refine T.eq_of_sum_smul_frame_eq (x := move m y) fun i => ?_
  refine (mfderiv_frame_carried hT h i).symm.trans ?_
  show mfderiv I I (move m) y (∑ j, spin hT (base y) y i j • T.frame j y) = _
  rw [map_sum, sum_mul_smul]
  exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
    (congrArg (_ • ·) (mfderiv_move_frame hT h.1 j))

/-- The frame at a chosen point is not turned. -/
theorem spin_base_lift (x : X) : spin hT (base (lift x : Cover I X)) (lift x) = 1 := by
  refine T.eq_of_sum_smul_frame_eq (x := lift x) fun i => ?_
  have h1 := frame_carried hT i (lift x)
  have h2 : move (base (lift x : Cover I X)) =ᶠ[𝓝 (lift x)] id := base_lift x
  rw [proj_lift, h2.mfderiv_eq, mfderiv_id] at h1
  refine Eq.trans h1 (Eq.trans (b := T.frame i (lift x)) rfl ?_)
  simp [Matrix.one_apply]

include hT in
theorem isIsometry_word : ∀ w : List (Move I X), T.IsIsometry T (word w)
  | [] => (InstantonKnot.MetricFrame.isIdentification_refl_iff.2 rfl).isIsometry
  | m :: w => (isIsometry_word w).trans (hT m)

include hT in
/-- The gauges which composites of moves carry are turned against the frame. -/
private theorem exists_push_eq_sum (k : T.Index) (w : List (Move I X)) {y : Cover I X}
    (hy : y ∈ (word w).target) : ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ i,
      push I I (word w) (T.gauge k i) y = ∑ l, R i l • T.frame l y := by
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (word w).source, word w z = y :=
    ⟨(word w).symm y, (word w).map_target hy, (word w).right_inv hy⟩
  obtain ⟨R, hR, h1⟩ := (isIsometry_word hT w).exists_turn z hz
  refine ⟨T.turn k z * R, mul_mem (T.turn_mem k z) hR, fun i => ?_⟩
  rw [push_apply _ hz, InstantonKnot.MetricFrame.gauge, map_sum, sum_mul_smul]
  exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (congrArg (_ • ·) (h1 j))

/-- The gauges which composites of moves carry. -/
private def gauges : InstantonKnot.FrameCover I (Cover I X) n where
  Index := T.Index × List (Move I X)
  countable_index := have := T.countable_index; inferInstance
  source k := (word k.2).target ∩ (word k.2).symm ⁻¹' T.source k.1
  isOpen_source k := (word k.2).isOpen_inter_preimage_symm (T.isOpen_source k.1)
  exists_mem_source y := ⟨(T.index y, []), mem_univ y, T.mem_source_index y⟩
  frame k i := push I I (word k.2) (T.gauge k.1 i)
  isLocalFrameOn k := isLocalFrameOn_push (T.isLocalFrameOn k.1)
    (isIsometry_word hT k.2).contMDiffOn (isIsometry_word hT k.2).contMDiffOn_symm
    fun i y hy _ => (push_apply (T.gauge k.1 i) hy).symm
  exists_turn k l y hk hl := by
    obtain ⟨R, hR, h1⟩ := exists_push_eq_sum hT k.1 k.2 hk.1
    obtain ⟨S, hS, h2⟩ := exists_push_eq_sum hT l.1 l.2 hl.1
    refine ⟨R * Sᵀ, mul_mem hR (transpose_mem hS), fun i => ?_⟩
    simp only [h2]
    rw [h1, ← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem hS, mul_one]

private theorem isIsometry_gauges :
    (gauges hT).toMetricFrame.IsIsometry (carried hT) (.refl (Cover I X)) := by
  refine ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun y _ => ?_⟩
  obtain ⟨R, hR, h1⟩ := exists_push_eq_sum hT ((gauges hT).first y).1 ((gauges hT).first y).2
    ((gauges hT).mem_source_first y).1
  refine ⟨R * (spin hT (base y) y)ᵀ, mul_mem hR (transpose_mem (spin_mem hT _ y)), fun i => ?_⟩
  show mfderiv I I id y _ = ∑ l, (R * (spin hT (base y) y)ᵀ) i l •
    ∑ j, spin hT (base y) y l j • T.frame j y
  rw [mfderiv_id, ← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (spin_mem hT _ y), mul_one]
  exact h1 i

/-- The frames on the manifold with the gauges which composites of moves carry. -/
def coverFrame : InstantonKnot.MetricFrame I (Cover I X) n := .withGauges (isIsometry_gauges hT)

theorem frame_coverFrame : (coverFrame hT).frame = (carried hT).frame := rfl

/-- The gauge to which a move carries a gauge. -/
private def carry (m : Move I X) (k : (coverFrame hT).Index) : (coverFrame hT).Index :=
  (k.1, m :: k.2)

variable {m : Move I X} {k : (coverFrame hT).Index} {y : Cover I X}

private theorem mem_source_carry (hy : y ∈ (move m).source) (hk : y ∈ (coverFrame hT).source k) :
    move m y ∈ (coverFrame hT).source (carry hT m k) := by
  have h1 := (move m).left_inv hy
  refine ⟨?_, ?_⟩
  · rw [carry, word, OpenPartialHomeomorph.trans_target]
    exact ⟨(move m).map_source hy, by rw [mem_preimage, h1]; exact hk.1⟩
  · show (word k.2).symm ((move m).symm (move m y)) ∈ T.source k.1
    rw [h1]
    exact hk.2

private theorem mfderiv_move_gauge (i : Fin n) (hy : y ∈ (move m).source)
    (hk : y ∈ (coverFrame hT).source k) : mfderiv I I (move m) y ((coverFrame hT).gauge k i y) =
      (coverFrame hT).gauge (carry hT m k) i (move m y) := by
  refine (congrArg (mfderiv I I (move m) y)
    (InstantonKnot.MetricFrame.gauge_withGauges (isIsometry_gauges hT) hk i)).trans
      (Eq.trans ?_ (InstantonKnot.MetricFrame.gauge_withGauges (isIsometry_gauges hT)
        (mem_source_carry hT hy hk) i).symm)
  obtain ⟨z, hz, rfl⟩ : ∃ z ∈ (word k.2).source, word k.2 z = y :=
    ⟨(word k.2).symm y, (word k.2).map_target hk.1, (word k.2).right_inv hk.1⟩
  have h1 := mfderiv_comp z
    (((hT m).contMDiffOn.contMDiffAt ((move m).open_source.mem_nhds hy)).mdifferentiableAt
      (by simp)) (((isIsometry_word hT k.2).contMDiffOn.contMDiffAt
        ((word k.2).open_source.mem_nhds hz)).mdifferentiableAt (by simp))
  refine (congrArg (mfderiv I I (move m) (word k.2 z)) (push_apply (T.gauge k.1 i) hz)).trans
    (Eq.trans ?_ (push_apply (j := word (m :: k.2)) (T.gauge k.1 i) ⟨hz, hy⟩).symm)
  exact (congrArg (fun L : TangentSpace I z →L[ℝ] E => L (T.gauge k.1 i z)) h1).symm

private theorem turn_carry (h : IsMatched m y) (hk : y ∈ (coverFrame hT).source k) :
    (coverFrame hT).turn (carry hT m k) (move m y) = (coverFrame hT).turn k y := by
  refine (coverFrame hT).eq_of_sum_smul_frame_eq (x := move m y) fun i => ?_
  refine (mfderiv_move_gauge hT i h.1 hk).symm.trans ?_
  rw [InstantonKnot.MetricFrame.gauge, map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
    (congrArg (_ • ·) (mfderiv_frame_carried hT h l))

/-- **An invariant metric is a metric on the orbifold.** -/
def metricFrame : MetricFrame I X n where
  cover := coverFrame hT
  carry := carry hT
  mem_source_carry := mem_source_carry hT
  mfderiv_gauge := mfderiv_move_gauge hT
  turn_carry := turn_carry hT

theorem source_metricFrame (k : T.Index) : (metricFrame hT).cover.source (k, []) = T.source k :=
  univ_inter _

/-- The gauges of the manifold are among those of the orbifold. -/
theorem gauge_metricFrame {k : T.Index} {y : Cover I X} (hy : y ∈ T.source k) (i : Fin n) :
    (metricFrame hT).cover.gauge (k, []) i y = T.gauge k i y := by
  refine (InstantonKnot.MetricFrame.gauge_withGauges (isIsometry_gauges hT)
    (k := (k, [])) ⟨mem_univ y, hy⟩ i).trans ((push_apply (j := word []) (T.gauge k i)
      (mem_univ y)).trans ?_)
  exact congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y => L (T.gauge k i y)) mfderiv_id

end InvariantMetric

end FurtherProofs.Orbifold
