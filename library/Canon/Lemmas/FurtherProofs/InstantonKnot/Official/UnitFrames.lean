/-
Unit frames of the quaternion bundle of a bifold bundle with a lift.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.UnitFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Forms

/-!
# Unit frames of a lift

A lift of a bifold bundle to unit quaternions gives frames of its bundle of quaternion algebras over
the pieces of the lift, with a cocycle of unit quaternions.

## Main definition

* `FurtherProofs.InstantonKnot.Official.unitFrames`: the frames.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)} {P : BifoldBundle A}
  {B : FrameOneForm A} {R : Set M} (L : SpinLift P R)

section

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
variable {L}

/-- The points of a piece of a lift. -/
theorem inv_mem_piece (hA : ∀ i, Convex ℝ (A.domain i)) {p : L.pieces} {x : M}
    (hx : x ∈ A.chart p.1.1 '' p.1.2) :
    inv A p.1.1 x ∈ p.1.2 ∧ A.chart p.1.1 (inv A p.1.1 x) = x := by
  obtain ⟨y, hy, rfl⟩ := hx
  have h := ((L.isOpen_piece _ p.2).2 y hy).1.1
  rw [inv_chart (injOn_chart (hA p.1.1) fun x hx => isFree_of_mem_domain hx) h]
  exact ⟨hy, rfl⟩

private theorem mem_image {p : L.pieces} {x : M} (hx : x ∈ A.chart p.1.1 '' p.1.2) :
    x ∈ A.chart p.1.1 '' A.domain p.1.1 :=
  image_mono (fun _ hy => ((L.isOpen_piece _ p.2).2 _ hy).1.1) hx

end

variable [LindelofSpace M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (hB : P.IsConnection B)

/-- **The unit frames of a lift** of a bifold bundle. -/
def unitFrames : (quaternionBundle (I := I) g ho hA hB).UnitFrames L.pieces where
  dom p := A.chart p.1.1 '' p.1.2
  isOpen_dom p := A.isOpen_image p.1.1 _ (L.isOpen_piece _ p.2).1 fun _ hx =>
    ((L.isOpen_piece _ p.2).2 _ hx).1.1
  turn p := chartTurn (I := I) g ho hA P p.1.1
  turn_mul _ _ := quaternionTurn_mul _
  isSmoothAt_turn_symm {p x} u hx := by
    set k := (frameCover (I := I) g ho hA).toMetricFrame.index x
    have hk : x ∈ A.chart k.1 '' A.domain k.1 :=
      (frameCover (I := I) g ho hA).toMetricFrame.mem_source_index x
    have hx' := mem_image hx
    refine (MetricBundle.isSmoothAt_iff hk).2 (ContMDiffAt.congr_of_eventuallyEq
      (contMDiffAt_const.add ((imAction.flip u).toContinuousLinearMap.contMDiff.contMDiffAt.comp
        x (contMDiffAt_change P hA hk hx')))
      ((quaternionTurn_change_eq (I := I) (P := P) hA hk hx' u).symm.trans ?_).symm)
    filter_upwards [(A.isOpen_image _ _ (A.isOpen_domain _) Subset.rfl).mem_nhds hk,
      (A.isOpen_image _ _ (A.isOpen_domain _) Subset.rfl).mem_nhds hx'] with y hyk hyp
    refine Eq.trans ?_ (turn_eq_chartTurn g ho hA hB hyk _).symm
    rw [← quaternionTurn_chartTurn g ho hA hyk hyp, LinearIsometryEquiv.apply_symm_apply]
  lift p q x := L.lift p.1 q.1 (inv A p.1.1 x) (inv A q.1.1 x)
  continuousOn_lift p q := by
    have h1 := L.continuousOn_lift _ p.2 _ q.2 _ _
      (isLift_chartChange (wholeSection (I := I) (hA q.1.1)) p.1.1)
    have h2 : ContinuousOn (inv A p.1.1) (A.chart p.1.1 '' p.1.2 ∩ A.chart q.1.1 '' q.1.2) :=
      ((wholeSection (I := I) (hA p.1.1)).contMDiffOn_toFun.continuousOn).mono fun x hx =>
        mem_image hx.1
    have h3 {x} (hx : x ∈ A.chart p.1.1 '' p.1.2) :
        chartChange (wholeSection (I := I) (hA q.1.1)) p.1.1 (inv A p.1.1 x) = inv A q.1.1 x :=
      congrArg (inv A q.1.1) (inv_mem_piece hA hx).2
    refine (h1.comp h2 fun x hx => ?_).congr fun x hx => ?_
    · have h4 := inv_mem_piece hA hx.1
      refine ⟨⟨⟨((L.isOpen_piece _ p.2).2 _ h4.1).1.1, ?_⟩, h4.1⟩, ?_⟩
      · show A.chart p.1.1 (inv A p.1.1 x) ∈ A.chart q.1.1 '' A.domain q.1.1
        rw [h4.2]
        exact mem_image hx.2
      · rw [h3 hx.1]
        exact (inv_mem_piece hA hx.2).1
    · rw [Function.comp_apply, h3 hx.1]
  norm_lift {p q x} hp hq := (L.liftsRotation _ p.2 _ q.2 _ (inv_mem_piece hA hp).1 _
    (inv_mem_piece hA hq).1 ((inv_mem_piece hA hp).2.trans (inv_mem_piece hA hq).2.symm)).1
  lift_mul_lift {p q r x} hp hq hr := L.lift_comp _ p.2 _ q.2 _ r.2 _ (inv_mem_piece hA hp).1 _
    (inv_mem_piece hA hq).1 _ (inv_mem_piece hA hr).1
      ((inv_mem_piece hA hp).2.trans (inv_mem_piece hA hq).2.symm)
        ((inv_mem_piece hA hq).2.trans (inv_mem_piece hA hr).2.symm)
  turn_eq {p q x} u hp hq := by
    have h1 := L.liftsRotation _ p.2 _ q.2 _ (inv_mem_piece hA hp).1 _ (inv_mem_piece hA hq).1
      ((inv_mem_piece hA hp).2.trans (inv_mem_piece hA hq).2.symm)
    rw [← quaternionTurn_chartTurn g ho hA (mem_image hq) (mem_image hp)]
    exact quaternionTurn_of_lifts (isRotation_change P hA (mem_image hq) (mem_image hp)) h1 _

end FurtherProofs.InstantonKnot.Official
