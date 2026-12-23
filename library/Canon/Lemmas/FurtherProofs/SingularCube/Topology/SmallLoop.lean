/-
A small circle split off from the links of a diagram at the marked point.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.SaddleCube
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SplitProjection

/-!
# A small circle at the marked point of a diagram

## Main definition

* `FurtherProofs.SingularCube.PlanarCube.IsLoopBall`: a chart at the circle and the arc beside it.

## Main results

* `FurtherProofs.SingularCube.PlanarCube.exists_addLoop`: the smoothings of a marked diagram with
  a small circle at the marked point are those of the diagram with a circle added.
* `FurtherProofs.SingularCube.SaddleCube.Shows.exists_isPlanarAt`: in a cube of a marked diagram
  with one more ball at the marked point the links with the first picture `1` are those of the
  diagram beside a Hopf link.
-/

open Diagram Metric Set SingularInstanton
open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube

section

variable (D : PD)

/-- The circles of a diagram with a circle added. -/
theorem exists_circleEquiv (s : D.State) :
    ∃ E : Option (D.Circle s) ≃ D.addLoop.Circle s,
      E.symm (D.addLoop.circleOf s (Sum.inr (Fin.last D.loops))) = none ∧
      ∀ e : D.Edge, E.symm (D.addLoop.circleOf s (Sum.map id Fin.castSucc e)) =
        some (D.circleOf s e) := by
  refine ⟨(Equiv.optionEquivSumPUnit.{0} _).trans ((Equiv.sumAssoc _ _ _).trans
    ((Equiv.refl _).sumCongr ((Equiv.optionEquivSumPUnit _).symm.trans finSuccEquivLast.symm))),
    (Equiv.symm_apply_eq _).2 (congrArg Sum.inr finSuccEquivLast_symm_none.symm), fun e =>
    (Equiv.symm_apply_eq _).2 ?_⟩
  rcases e with q | l
  · induction q using Quotient.inductionOn
    rfl
  · exact congrArg Sum.inr (finSuccEquivLast_symm_some l).symm

/-- The arcs of a diagram with a circle added. -/
theorem eq_or_exists_eq (e : D.addLoop.Edge) : e = Sum.inr (Fin.last D.loops) ∨
    ∃ e' : D.Edge, e = Sum.map id Fin.castSucc e' := by
  rcases e with q | l
  · exact Or.inr ⟨Sum.inl q, rfl⟩
  · induction l using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast l => exact Or.inr ⟨Sum.inr l, rfl⟩

/-- Points on the arcs of a diagram with a circle added. -/
private theorem exists_point {X : Type*} (f : D.Edge → X) (x : X) : ∃ g : D.addLoop.Edge → X,
    g (Sum.inr (Fin.last D.loops)) = x ∧ ∀ e : D.Edge, g (Sum.map id Fin.castSucc e) = f e := by
  let r : Fin D.loops → X := fun l => f (Sum.inr l)
  refine ⟨Sum.elim (fun q => f (Sum.inl q)) (Fin.snoc (α := fun _ => X) r x),
    Fin.snoc_last (α := fun _ => X) x r, ?_⟩
  rintro (q | l)
  exacts [rfl, Fin.snoc_castSucc (α := fun _ => X) x r l]

end

variable {P : PD} {p : P.mirror.Edge}

namespace PlanarCube

/-- The circle of the resolution `v` on which the arc `e` lies. -/
def circle (C : PlanarCube P p) (v : P.Crossing → Fin 2) (e : P.mirror.Edge) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  range (C.link (vertexIndex v) (C.corners.component v (P.mirror.circleOf (mirrorState v) e)))

/-- The chart `β` of space shows the loop of the diagram `C` beside the arc `p`.  It lies over other
points of the plane than the crossings and the middle of the chart at the loop. -/
structure IsLoopBall (C : PlanarCube P.addLoop (Sum.inr (Fin.last _))) (p : P.mirror.Edge)
    (β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop extends IsColumnChart β where
  disjoint_range (i) : Disjoint (range β) (range (C.chart i))
  point_notMem (e) : C.corners.point (Sum.map id Fin.castSucc e) ∉ range β
  vertProj_ne {q q' : EuclideanSpace ℝ (Fin 3)} : q 2 ≤ 2 → |q' 1| ≤ 1 → |q' 2| ≤ 1 →
    vertProj (β q) ≠ vertProj (C.strand q')
  mem_loop (v) (u : ℝ) : β !₂[u, u, pictureHeight u] ∈ C.circle v (Sum.inr (Fin.last _))
  mem_arc (v) (u : ℝ) : β !₂[-u, u, -pictureHeight u] ∈ C.circle v (Sum.map id Fin.castSucc p)
  mem_iff (v : P.Crossing → ZMod 3) (q) : β q ∈ (C.link v).carrier ↔
    q 0 = q 1 ∧ q 2 = pictureHeight (q 1) ∨ q 0 = -q 1 ∧ q 2 = -pictureHeight (q 1)

/-- The loop beside a diagram is not one of its circles. -/
theorem disjoint_circle (C : PlanarCube P.addLoop (Sum.inr (Fin.last _))) (v) (e : P.mirror.Edge) :
    Disjoint (C.circle v (Sum.inr (Fin.last _))) (C.circle v (Sum.map id Fin.castSucc e)) := by
  refine (C.link (vertexIndex v)).pairwise_disjoint_range fun h => ?_
  obtain ⟨E, hE0, hE⟩ := exists_circleEquiv P.mirror (mirrorState v)
  have h1 := congrArg E.symm ((C.corners.component v).injective h)
  exact Option.some_ne_none _ ((hE e).symm.trans (h1.symm.trans hE0))

/-- The loop in the chart. -/
theorem IsLoopBall.mem_loop_iff {C : PlanarCube P.addLoop (Sum.inr (Fin.last _))}
    {β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : C.IsLoopBall p β) (v) (q) :
    β q ∈ C.circle v (Sum.inr (Fin.last _)) ↔ q 0 = q 1 ∧ q 2 = pictureHeight (q 1) := by
  constructor
  · refine fun h1 => ((h.mem_iff _ q).1 (mem_iUnion_of_mem _ h1)).resolve_right fun h2 => ?_
    refine disjoint_left.1 (C.disjoint_circle v p) h1 (mem_of_eq_of_mem (congrArg β ?_)
      (h.mem_arc v (q 1)))
    ext k
    fin_cases k
    exacts [h2.1, rfl, h2.2]
  · refine fun h1 => mem_of_eq_of_mem (congrArg β ?_) (h.mem_loop v (q 1))
    ext k
    fin_cases k
    exacts [h1.1, rfl, h1.2]

variable (C : PlanarCube P p)

/-- The chart at the marked point is one for all links. -/
theorem isStrandChart_link (v : P.Crossing → ZMod 3) : IsStrandChart (C.link v) C.strand :=
  ⟨C.isStrandChart.toIsColumnChart, fun q => by
    rw [← C.isStrandChart.mem_iff q, C.carrier_eq v]
    refine mem_smoothing_iff_of_notMem v fun hx => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 (C.disjoint_range i) (mem_range_self q) (image_subset_range _ _ hi)⟩

/-- **A small circle at the marked point** may be split off from the links of a diagram. -/
theorem exists_addLoop :
    ∃ C' : PlanarCube P.addLoop (Sum.inr (Fin.last _)), C'.chart = C.chart ∧
      (∀ v, (C'.link v).carrier =
        smoothing (C.link v) (fun _ : Unit => C.strand ∘ bridge) fun _ => 1) ∧
      (∀ q, |q 1| ≤ 1 → |q 2| ≤ 1 → C'.strand q = C.strand q) ∧
      C'.IsLoopBall p (C.strand ∘ bridge) := by
  have hst := C.isStrandChart_link
  choose m L hL using fun v => (hst v).isBallSystem.exists_link fun _ => 1
  have hnot : ∀ v x, x ∉ range (C.strand ∘ bridge) →
      (x ∈ (L v).carrier ↔ x ∈ (C.link v).carrier) := fun v x hx =>
    IsStrandChart.mem_iff_of_notMem (hL v) fun h => hx (image_subset_range _ _ h)
  have hch : ∀ i q, C.chart i q ∉ range C.strand := fun i q h =>
    disjoint_left.1 (C.disjoint_range i) h (mem_range_self q)
  have hch' : ∀ i q, C.chart i q ∉ range (C.strand ∘ bridge) := fun i q h =>
    hch i q (range_comp_subset_range _ _ h)
  obtain ⟨ψ, hψ, hψC, hdisk⟩ := (hst _).exists_narrow (hL fun _ => 2)
  have hψr : range ψ ⊆ range C.strand := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨p, -, hp⟩ := hψC q
    exact ⟨p, hp⟩
  obtain ⟨pt, hpt0, hpt⟩ : ∃ pt : P.addLoop.mirror.Edge → EuclideanSpace ℝ (Fin 3),
      pt (Sum.inr (Fin.last P.loops)) = C.strand !₂[0, 2, 0] ∧
        ∀ e : P.mirror.Edge, pt (Sum.map id Fin.castSucc e) = C.corners.point e :=
    exists_point P.mirror _ _
  have hedge : ∀ e : P.addLoop.mirror.Edge, e = Sum.inr (Fin.last P.loops) ∨
    ∃ e' : P.mirror.Edge, e = Sum.map id Fin.castSucc e' := eq_or_exists_eq P.mirror
  have hcomp : ∀ v : P.Crossing → Fin 2, ∃ c : P.addLoop.mirror.Circle (mirrorState v) ≃
      Fin (m (vertexIndex v)), (∀ y : ℝ, |y| ≤ 2 → C.strand !₂[0, y, 0] ∈
        range (L _ (c (P.addLoop.mirror.circleOf (mirrorState v) (Sum.inr (Fin.last P.loops)))))) ∧
      (C.strand '' bridgeArc true ⊆
        range (L _ (c (P.addLoop.mirror.circleOf (mirrorState v) (Sum.inr (Fin.last P.loops)))))) ∧
      (C.strand '' bridgeArc false ⊆ range (L _ (c (P.addLoop.mirror.circleOf (mirrorState v)
        (Sum.map id Fin.castSucc p))))) ∧
      ∀ e : P.mirror.Edge, ∀ x ∉ range C.strand,
        x ∈ range (C.link _ (C.corners.component v (P.mirror.circleOf (mirrorState v) e))) →
        x ∈ range (L _ (c (P.addLoop.mirror.circleOf (mirrorState v)
          (Sum.map id Fin.castSucc e)))) := fun v => by
    obtain ⟨F, hF0, hF1, hF2, hF⟩ :=
      (hst (vertexIndex v)).exists_equiv_option (hL _) (C.strand_mem v)
    obtain ⟨E, hE0, hE⟩ := exists_circleEquiv P.mirror (mirrorState v)
    have h0 := congrArg (fun c => F ((C.corners.component v).optionCongr c)) hE0
    have h1 (e) := congrArg (fun c => F ((C.corners.component v).optionCongr c)) (hE e)
    exact ⟨(E.symm.trans (C.corners.component v).optionCongr).trans F,
      fun y hy => (congrArg (fun k => C.strand !₂[0, y, 0] ∈ range (L _ k)) h0).mpr (hF0 y hy),
      (congrArg (fun k => C.strand '' bridgeArc true ⊆ range (L _ k)) h0).mpr hF1,
      (congrArg (fun k => C.strand '' bridgeArc false ⊆ range (L _ k)) (h1 p)).mpr hF2,
      fun e x hx hxe => (congrArg (fun k => x ∈ range (L _ k)) (h1 e)).mpr (hF _ ⟨hxe, hx⟩)⟩
  choose comp hnew hup hlow hold using hcomp
  have hmem (v : P.Crossing → ZMod 3) (q : EuclideanSpace ℝ (Fin 3)) :
      C.strand (bridge q) ∈ (L v).carrier ↔
        q 0 = q 1 ∧ q 2 = pictureHeight (q 1) ∨ q 0 = -q 1 ∧ q 2 = -pictureHeight (q 1) :=
    ((hst v).bridge_mem_iff (hL v) q).trans (mem_longArcs_iff _)
  have hcurve {v : P.Crossing → ZMod 3} {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ)
      (h : ∀ u, C.strand (bridge (γ u)) ∈ (L v).carrier) {k}
      (h0 : C.strand (bridge (γ 0)) ∈ range (L v k)) (u : ℝ) :
      C.strand (bridge (γ u)) ∈ range (L v k) := by
    obtain ⟨j, hj⟩ := (L v).exists_subset_range_of_subset_carrier (isPreconnected_range
      ((hst 0).comp_bridge.isOrientedBall.1.continuous.comp hγ)) (range_nonempty _)
      (range_subset_iff.2 h)
    have h1 : j = k := by
      by_contra hne
      exact disjoint_left.1 ((L v).pairwise_disjoint_range hne) (hj ⟨0, rfl⟩) h0
    exact h1 ▸ hj ⟨u, rfl⟩
  have hh := contDiff_pictureHeight.continuous
  have h0 : (0 : ℝ) ∈ Icc (-(√3)⁻¹) (√3)⁻¹ := by simp
  have hpt2 : ∀ e i, pt e ∉ range (C.chart i) := fun e i h => by
    rcases hedge e with rfl | ⟨e, rfl⟩
    · exact disjoint_left.1 (C.disjoint_range i) ⟨_, hpt0.symm⟩ h
    · exact C.point_notMem e i (hpt e ▸ h)
  refine ⟨{
    size := m
    link := L
    chart := C.chart
    isChartSystem := ⟨fun i => ⟨(C.isChartSystem.isCrossingChart i).toIsColumnChart, fun q =>
      (hnot _ _ (hch' i q)).trans ((C.isChartSystem.isCrossingChart i).mem_iff q)⟩,
      C.isChartSystem.eq_of_vertProj⟩
    carrier_eq := fun v => ?_
    injOn_vertProj := fun v hv => (hst v).injOn_vertProj (hL v) (C.injOn_vertProj v hv)
    vertProj_deriv_ne_zero := fun v hv =>
      (hst v).vertProj_deriv_ne_zero (hL v) (C.vertProj_deriv_ne_zero v hv)
    corners := {
      turn := C.corners.turn
      point := pt
      point_notMem := fun e i h => hpt2 e i (image_subset_range _ _ h)
      component := comp
      corner_mem := fun v d => hold v (P.mirror.edgeOf d) _ (hch _ _) (C.corners.corner_mem v d)
      point_mem := fun v e => ?_ }
    point_notMem := hpt2
    strand := ψ
    isStrandChart := hψ
    disjoint_range := fun i => (C.disjoint_range i).mono_left hψr
    point_notMem_strand := fun e he => ?_
    strand_mem := fun v => ?_ }, rfl, hL, hdisk, (hst 0).comp_bridge,
      fun i => (C.disjoint_range i).mono_left (range_comp_subset_range _ _),
      fun e he => C.point_notMem_strand e (hpt e ▸ range_comp_subset_range _ _ he),
      fun {q q'} hq h1 h2 he => ?_, fun v => ?_, fun v => ?_, hmem⟩
  · ext x
    by_cases hx : x ∈ range (C.strand ∘ bridge)
    · have hx' : x ∉ ⋃ i, C.chart i '' closedBall 0 1 := fun h => by
        obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 h
        exact hch' i q hx
      obtain ⟨q, rfl⟩ := hx
      exact ((hst v).bridge_mem_iff (hL v) q).trans (((hst _).bridge_mem_iff (hL _) q).symm.trans
        (mem_smoothing_iff_of_notMem v hx').symm)
    · refine (hnot v x hx).trans ?_
      rw [C.carrier_eq v]
      exact or_congr_left (and_congr_left' (hnot _ x hx).symm)
  · rcases hedge e with rfl | ⟨e, rfl⟩
    · exact mem_of_eq_of_mem hpt0 (hnew v 2 (abs_of_pos two_pos).le)
    · exact mem_of_eq_of_mem (hpt e)
        (hold v e _ (C.point_notMem_strand e) (C.corners.point_mem v e))
  · rcases hedge e with rfl | ⟨e, rfl⟩
    · obtain ⟨q, hq⟩ := he
      obtain ⟨p, hp, hpq⟩ := hψC q
      rw [C.isStrandChart.injective (hpq.trans (hq.trans hpt0))] at hp
      exact hp.ne (abs_of_pos two_pos)
    · exact C.point_notMem_strand e (hpt e ▸ hψr he)
  · have h0 : (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 0] := by ext k; fin_cases k <;> rfl
    exact mem_of_eq_of_mem ((hdisk 0 (by simp) (by simp)).trans (congrArg C.strand h0))
      (hnew v 0 (by simp))
  · obtain ⟨t, ht⟩ := (hst 0).exists_apply_eq (he.trans (congrArg vertProj (hdisk q' h1 h2)))
    have h3 := (hst 0).injective ht
    have h4 : Real.exp (3 * (2 - q 2)) * q 1 = q' 1 := by
      simpa [bridge] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h3
    have h5 : Real.exp (3 * (2 - q 2)) ^ 2 * (q 1 ^ 2 - pictureHeight (q 2) ^ 2) = q' 2 := by
      simpa [bridge] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h3
    have h6 := strictAnti_stretch.antitone hq
    have h7 : pictureHeight 2 = 2 := (pictureHeight_eq_abs (by
      rw [abs_two]
      exact (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))).trans one_le_two)).trans
        abs_two
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul, h7] at h6
    have h8 := abs_le.1 h2
    have h9 := (sq_le_one_iff_abs_le_one _).2 h1
    have h10 : (Real.exp (3 * (2 - q 2)) * pictureHeight (q 2)) ^ 2 = q' 1 ^ 2 - q' 2 := by
      rw [← h4, ← h5]
      ring
    nlinarith
  · exact hcurve (by fun_prop) (fun u => (hmem _ _).2 (.inl ⟨rfl, rfl⟩))
      (hup v ⟨_, ⟨0, h0, rfl⟩, by simp [arcSign]⟩)
  · exact hcurve (by fun_prop) (fun u => (hmem _ _).2 (.inr ⟨by simp, rfl⟩))
      (hlow v ⟨_, ⟨0, h0, rfl⟩, by simp [arcSign]⟩)

end PlanarCube

/-- The links with the first picture `1` are those of the diagram beside a Hopf link, and the first
ball shows the loop beside the arc `p`. -/
theorem SaddleCube.Shows.exists_isPlanarAt {X : SaddleCube (P.numCrossings + 1)} (h : X.Shows p) :
    ∃ (C : PlanarCube P.addLoop (Sum.inr (Fin.last _))) (Φ : _)
      (β : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      X.IsPlanarAt C (Fin.succ : P.Crossing → _) (fun v => Fin.cons (α := fun _ => Fin 3) 1 v) Φ ∧
        C.IsLoopBall p β ∧ ∀ q, ‖q‖ ≤ 2 → X.ball 0 q = Φ (Knot.stereoInv (β q)) := by
  obtain ⟨C, Φ, hX, h0⟩ := h
  obtain ⟨C', hchart, hlink, hst', hβ⟩ := C.exists_addLoop
  have hdisk {w : ℂ} (hw : ‖w‖ ≤ 1) : crossDisk C'.strand w = crossDisk C.strand w :=
    hst' _ (by simp) ((Complex.abs_re_le_norm w).trans hw)
  have hcirc : crossDisk C'.strand '' sphere 0 1 = crossDisk C.strand '' sphere 0 1 :=
    image_congr fun w hw => hdisk (mem_sphere_zero_iff_norm.1 hw).le
  have hG : Function.Injective (Φ ∘ Knot.stereoInv) := Φ.injective.comp Knot.stereoInv_injective
  refine ⟨C', Φ, _, ⟨hX.preserves, fun i q hq => ?_, fun v => ?_, fun v => ?_⟩, hβ, h0⟩
  · rw [hX.ball_apply i q hq, hchart]
  · set u : Fin (P.numCrossings + 1) → Fin 3 := Fin.cons (α := fun _ => Fin 3) 1 v
    have hst := C.isStrandChart_link (cubeIndex v)
    rw [hcirc, ← image_comp]
    ext y
    by_cases hy : y ∈ X.ball 0 '' closedBall 0 1
    · obtain ⟨q, hq, rfl⟩ := hy
      have hq2 : ‖q‖ ≤ 2 := (mem_closedBall_zero_iff.1 hq).trans one_le_two
      rw [X.mem_iff u 0 q hq2, h0 q hq2]
      refine ((hst.bridge_mem_iff (hlink _) q).symm.trans ?_).trans hG.mem_set_image.symm
      refine (or_iff_left ?_).symm
      rintro ⟨w, hw, he⟩
      exact bridge_ne hq2 (mem_sphere_zero_iff_norm.1 hw).le (hst.injective he).symm
    · have h1 : y ∈ (X.link u).link.carrier ↔ y ∈ (X.link (consZero _ _ v)).link.carrier := by
        by_cases hi : ∃ i, y ∈ X.ball i '' closedBall 0 1
        · obtain ⟨i, q, hq, rfl⟩ := hi
          obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 fun hi : i = 0 => hy ⟨q, hq, by rw [hi]⟩
          have hq2 : ‖q‖ ≤ 2 := (mem_closedBall_zero_iff.1 hq).trans one_le_two
          rw [X.mem_iff _ _ q hq2, X.mem_iff _ _ q hq2]
          rfl
        · have h2 := Set.ext_iff.1 (X.carrier_diff u (consZero _ _ v)) y
          simpa only [mem_sdiff, mem_iUnion, hi, not_false_eq_true, and_true] using h2
      rw [h1, hX.carrier_link v, ← image_comp]
      refine exists_congr fun x => and_congr_left fun hx => or_congr_left
        (IsStrandChart.mem_iff_of_notMem (hlink _) ?_).symm
      rintro ⟨q, hq, rfl⟩
      exact hy ⟨q, hq, (h0 q ((mem_closedBall_zero_iff.1 hq).trans one_le_two)).trans hx⟩
  · refine (X.image_arc _ (consZero _ _ v)).trans ((hX.image_arc v).trans
      (image_congr fun s hs => ?_))
    rw [hdisk]
    rw [Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact hs.2

end FurtherProofs.SingularCube
