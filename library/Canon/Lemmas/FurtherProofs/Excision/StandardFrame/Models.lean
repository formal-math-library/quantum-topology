/-
The charts of a standard cobordism over metrics and fields that fit, and their changes.
-/
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.Isometries

/-!
# The charts of a standard cobordism

Over metrics and fields that fit, the product charts of the early end off the core of the neck,
those of the late end and the chart of the neck carry one metric and one almost complex structure
of the standard cobordism.

## Main definitions

* `FarTopology.Excision.modelChart`, `FarTopology.Excision.modelDomain`: the charts.

## Main results

* `FarTopology.Excision.meets_modelChart`: any two of the charts meet over their common points.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis GaugeAnalysis.ProductField
open GaugeAnalysis.WebProductCylinder (joinTime_spaceProj spaceProj_joinTime posDef_blockOne)

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink} {D : TorusExcision X X'} (S : D.StandardCobordism)
  {p : PositiveAtlas X.orientation X.link} {p' : PositiveAtlas X'.orientation X'.link}
  {g : BifoldMetric p.atlas} {g' : BifoldMetric p'.atlas} (ξ : OrbifoldField g)
  (ξ' : OrbifoldField g')

variable (D) in
/-- The collars of the tori up to the height `1 / 2`. -/
def coreCollars : Set X.Y := ⋃ k, D.collar k '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))

theorem isClosed_coreCollars : IsClosed (coreCollars D) :=
  isClosed_iUnion_of_finite fun k => ((isCompact_univ.prod isCompact_Icc).image
    (D.isCollarPair.1 k).1.continuous).isClosed

theorem tori_subset_coreCollars : D.tori ⊆ coreCollars D := fun y hy => by
  obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
  exact mem_iUnion.2 ⟨k, (θ, 0), ⟨trivial, by norm_num⟩, rfl⟩

theorem notMem_coreCollars {k : Fin 2} {θ : Circle × Circle} {s : ℝ}
    (h : D.collar k (θ, s) ∉ coreCollars D) : 1 / 2 < |s| := by
  by_contra hs
  exact h (mem_iUnion.2 ⟨k, (θ, s), ⟨trivial, abs_le.1 (not_lt.1 hs)⟩, rfl⟩)

/-- The charts: those of the early end, those of the late end and the neck. -/
def modelChart : (p.atlas.Index ⊕ p'.atlas.Index) ⊕ Unit → FramedChart 4 S.W
  | .inl (.inl i) => (SpaceChart.ofField ξ i).timed S.left
  | .inl (.inr j) => (SpaceChart.ofField ξ' j).timed S.right
  | .inr _ => neckChart S

variable (p p' D) in
/-- The domains of the charts. -/
def modelDomain : (p.atlas.Index ⊕ p'.atlas.Index) ⊕ Unit → Set (Coord 4)
  | .inl (.inl i) => {z | spaceProj z ∈ p.atlas.domain i ∧
      (z 0 < -(1 / 2) ∨ p.atlas.chart i (spaceProj z) ∉ coreCollars D)}
  | .inl (.inr j) => {z | spaceProj z ∈ p'.atlas.domain j ∧ 1 / 2 < z 0}
  | .inr _ => {z | |2 * z 0 * z 1| < 1}

variable {S ξ ξ'}

theorem left_mem {t : ℝ} {y : X.Y} (h : t < -(1 / 2) ∨ y ∉ coreCollars D) : t < 0 ∨ y ∉ D.tori :=
  h.imp (fun h => by linarith) fun h hy => h (tori_subset_coreCollars hy)

theorem meets_left {i j : p.atlas.Index} {z w : Coord 4}
    (hz : z ∈ modelDomain D p p' (.inl (.inl i))) (hw : w ∈ modelDomain D p p' (.inl (.inl j)))
    (h : (modelChart S ξ ξ' (.inl (.inl i))).chart z =
      (modelChart S ξ ξ' (.inl (.inl j))).chart w) :
    (modelChart S ξ ξ' (.inl (.inl i))).Meets (modelChart S ξ ξ' (.inl (.inl j))) z w := by
  have he := Prod.mk_inj.1 ((isProductPart_left S).injOn (left_mem hz.2) (left_mem hw.2) h)
  obtain ⟨φ, hφ, hev⟩ := exists_isIsometry ξ hz.1 hw.1 he.2
  refine SpaceChart.meets_timed he.1.symm hφ (hev.mono fun _ h => h.1) ?_
  filter_upwards [spaceProj.continuous.continuousAt.eventually hev] with r hr
  exact congrArg (fun y => S.left (r 0, y)) hr.2

theorem meets_right {i j : p'.atlas.Index} {z w : Coord 4}
    (hz : z ∈ modelDomain D p p' (.inl (.inr i))) (hw : w ∈ modelDomain D p p' (.inl (.inr j)))
    (h : (modelChart S ξ ξ' (.inl (.inr i))).chart z =
      (modelChart S ξ ξ' (.inl (.inr j))).chart w) :
    (modelChart S ξ ξ' (.inl (.inr i))).Meets (modelChart S ξ ξ' (.inl (.inr j))) z w := by
  have he := Prod.mk_inj.1 ((isProductPart_right S).injOn
    (show (0 : ℝ) < z 0 by linarith [hz.2]) (show (0 : ℝ) < w 0 by linarith [hw.2]) h)
  obtain ⟨φ, hφ, hev⟩ := exists_isIsometry ξ' hz.1 hw.1 he.2
  refine SpaceChart.meets_timed he.1.symm hφ (hev.mono fun _ h => h.1) ?_
  filter_upwards [spaceProj.continuous.continuousAt.eventually hev] with r hr
  exact congrArg (fun y => S.right (r 0, y)) hr.2

theorem meets_left_right (hm : D.IsMatched ξ ξ') {i : p.atlas.Index} {j : p'.atlas.Index}
    {z w : Coord 4} (hz : z ∈ modelDomain D p p' (.inl (.inl i)))
    (hw : w ∈ modelDomain D p p' (.inl (.inr j)))
    (h : (modelChart S ξ ξ' (.inl (.inl i))).chart z =
      (modelChart S ξ ξ' (.inl (.inr j))).chart w) :
    (modelChart S ξ ξ' (.inl (.inl i))).Meets (modelChart S ξ ξ' (.inl (.inr j))) z w := by
  obtain ⟨h0, hT, hc⟩ := eq_of_left_eq_right S (left_mem hz.2)
    (show (0 : ℝ) < w 0 by linarith [hw.2]) h
  obtain ⟨φ, hφ, hev⟩ := exists_isIsometry_cut hm hz.1 hw.1 hT hc
  refine SpaceChart.meets_timed h0.symm hφ (hev.mono fun _ h => h.1) ?_
  have hn : ∀ᶠ y in 𝓝 (spaceProj z), p.atlas.chart i y ∉ D.tori :=
    ((p.atlas.continuousOn_chart i).continuousAt
      ((p.atlas.isOpen_domain i).mem_nhds hz.1)).eventually
        ((isClosed_tori D).isOpen_compl.mem_nhds hT)
  filter_upwards [spaceProj.continuous.continuousAt.eventually (hev.and hn)] with r hr
  show S.right (r 0, p'.atlas.chart j (φ (spaceProj r))) =
    S.left (r 0, p.atlas.chart i (spaceProj r))
  rw [hr.1.2, right_of_off S _ (D.mapsTo_cut hr.2), D.uncut_cut _ hr.2, left_of_off S _ hr.2]

/-- The angles and the height of a collar meet the charts of a side. -/
theorem meets_flat {Y : TwistedLink} {q : PositiveAtlas Y.orientation Y.link}
    {γ : BifoldMetric q.atlas} {η : OrbifoldField γ} {F : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → Y.Y} (hc : IsCollarPair Y F c) (hη : IsFlatNear c η)
    (E : ℝ × Y.Y → S.W) {k : Fin 2} {j : q.atlas.Index} {z w : Coord 4}
    (hz : |2 * z 0 * z 1| < 1) (hw : spaceProj w ∈ q.atlas.domain j)
    (h0 : w 0 = (planePart z ^ 2).re) (h : q.atlas.chart j (spaceProj w) =
      c k ((Circle.exp (z 2), Circle.exp (z 3)), (planePart z ^ 2).im)) :
    ((SpaceChart.flat (c k)).timed E).Meets ((SpaceChart.ofField η j).timed E) (squareMap z) w := by
  rw [im_sq_planePart] at h
  rw [re_sq_planePart] at h0
  obtain ⟨φ, hφ, hφ'⟩ := exists_isIsometry_flat (q := spaceProj (squareMap z)) hc hη hw hz h
  refine SpaceChart.meets_timed h0 hφ (hφ'.mono fun _ h => h.1) ?_
  filter_upwards [spaceProj.continuous.continuousAt.eventually hφ'] with r hr
  exact congrArg (fun y => E (r 0, y)) hr.2

/-- Off a small disc the neck meets the angles and the height of a collar. -/
theorem meets_squareMap {M : Type} {E : ℝ × M → S.W} {c : TorusLine → M} {z : Coord 4}
    (hz : 1 / 2 < z 0 ^ 2 + z 1 ^ 2) (h : ∀ᶠ r in 𝓝 z, S.neck (neckParam r) =
      E ((planePart r ^ 2).re, c ((Circle.exp (r 2), Circle.exp (r 3)), (planePart r ^ 2).im))) :
    (neckChart S).Meets ((SpaceChart.flat c).timed E) z (squareMap z) := by
  have hlt : ∀ᶠ r : Coord 4 in 𝓝 z, 1 / 2 < r 0 ^ 2 + r 1 ^ 2 :=
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) hz
  refine ⟨squareMap, rfl, ?_⟩
  filter_upwards [h, hlt] with r hr hr' using isChange_squareMap hr'.le hr

/-- Near a point of the early side the neck is the same collar. -/
theorem eventually_neck_eq_left {z : Coord 4}
    (hz : (planePart z ^ 2).re < 0 ∨ (planePart z ^ 2).im ≠ 0) :
    ∀ᶠ r in 𝓝 z, S.neck (neckParam r) = S.left ((planePart r ^ 2).re,
      D.collar (if 0 < (planePart z).im then 0 else 1)
        ((Circle.exp (r 2), Circle.exp (r 3)), (planePart r ^ 2).im)) := by
  have hc := planePart.continuous.pow 2
  have h1 : ∀ᶠ r in 𝓝 z, (planePart r ^ 2).re < 0 ∨ (planePart r ^ 2).im ≠ 0 := by
    rcases hz with hz | hz
    · exact ((Complex.continuous_re.comp hc).continuousAt.eventually_lt continuousAt_const hz).mono
        fun _ h => Or.inl h
    · exact ((Complex.continuous_im.comp hc).continuousAt.eventually_ne hz).mono fun _ h => Or.inr h
  have h2 : ∀ᶠ r in 𝓝 z, (0 < (planePart r).im ↔ 0 < (planePart z).im) := by
    have hi := (Complex.continuous_im.comp planePart.continuous).continuousAt (x := z)
    have h0 : (planePart z).im ≠ 0 := fun h => by
      rw [re_sq_planePart, im_sq_planePart] at hz
      rw [planePart_im] at h
      rw [h] at hz
      rcases hz with hz | hz
      · nlinarith [sq_nonneg (z 0)]
      · simp at hz
    rcases lt_or_gt_of_ne h0 with h | h
    · exact (hi.eventually_lt continuousAt_const h).mono fun r hr =>
        iff_of_false (not_lt.2 hr.le) (not_lt.2 h.le)
    · exact (continuousAt_const.eventually_lt hi h).mono fun r hr => iff_of_true hr h
  filter_upwards [h1, h2] with r hr hr'
  rw [← if_congr hr' rfl rfl]
  exact neck_eq_left S _ hr

/-- Near a point of the late side the neck is the same collar. -/
theorem eventually_neck_eq_right {z : Coord 4} (hz : 0 < (planePart z ^ 2).re) :
    ∀ᶠ r in 𝓝 z, S.neck (neckParam r) = S.right ((planePart r ^ 2).re,
      D.collar' (if (planePart z).re < 0 then 0 else 1)
        ((Circle.exp (r 2), Circle.exp (r 3)), (planePart r ^ 2).im)) := by
  have h1 : ∀ᶠ r in 𝓝 z, 0 < (planePart r ^ 2).re :=
    continuousAt_const.eventually_lt
      (Complex.continuous_re.comp (planePart.continuous.pow 2)).continuousAt hz
  have h2 : ∀ᶠ r in 𝓝 z, ((planePart r).re < 0 ↔ (planePart z).re < 0) := by
    have hi := (Complex.continuous_re.comp planePart.continuous).continuousAt (x := z)
    have h0 : (planePart z).re ≠ 0 := fun h => by
      rw [re_sq_planePart] at hz
      rw [planePart_re] at h
      rw [h] at hz
      nlinarith [sq_nonneg (z 1)]
    rcases lt_or_gt_of_ne h0 with h | h
    · exact (hi.eventually_lt continuousAt_const h).mono fun r hr => iff_of_true hr h
    · exact (continuousAt_const.eventually_lt hi h).mono fun r hr =>
        iff_of_false (not_lt.2 hr.le) (not_lt.2 h.le)
  filter_upwards [h1, h2] with r hr hr'
  rw [← if_congr hr' rfl rfl]
  exact neck_eq_right S _ hr

theorem meets_neck_left (hm : D.IsMatched ξ ξ') {j : p.atlas.Index} {z w : Coord 4}
    (hz : z ∈ modelDomain D p p' (.inr ())) (hw : w ∈ modelDomain D p p' (.inl (.inl j)))
    (h : (neckChart S).chart z = (modelChart S ξ ξ' (.inl (.inl j))).chart w) :
    (neckChart S).Meets (modelChart S ξ ξ' (.inl (.inl j))) z w := by
  obtain ⟨hre, h0, hc⟩ := eq_of_neck_eq_left S (left_mem hw.2) h
  refine (meets_squareMap ?_ (eventually_neck_eq_left hre)).trans
    (meets_flat D.isCollarPair hm.isFlatNear S.left hz hw.1 h0 hc)
  rcases hw.2 with h1 | h1
  · rw [h0, re_sq_planePart] at h1
    nlinarith [sq_nonneg (z 0)]
  · have h2 := notMem_coreCollars (hc ▸ h1)
    rw [im_sq_planePart] at h2
    rcases lt_abs.1 h2 with h3 | h3 <;> nlinarith [sq_nonneg (z 0 - z 1), sq_nonneg (z 0 + z 1)]

theorem meets_neck_right (hm : D.IsMatched ξ ξ') {j : p'.atlas.Index} {z w : Coord 4}
    (hz : z ∈ modelDomain D p p' (.inr ())) (hw : w ∈ modelDomain D p p' (.inl (.inr j)))
    (h : (neckChart S).chart z = (modelChart S ξ ξ' (.inl (.inr j))).chart w) :
    (neckChart S).Meets (modelChart S ξ ξ' (.inl (.inr j))) z w := by
  obtain ⟨hre, h0, hc⟩ := eq_of_neck_eq_right S (show (0 : ℝ) < w 0 by linarith [hw.2]) h
  refine (meets_squareMap ?_ (eventually_neck_eq_right hre)).trans
    (meets_flat D.isCollarPair' hm.isFlatNear' S.right hz hw.1 h0 hc)
  have h1 := hw.2
  rw [h0, re_sq_planePart] at h1
  nlinarith [sq_nonneg (z 1)]

theorem meets_neck_neck {z w : Coord 4} (h : (neckChart S).chart z = (neckChart S).chart w) :
    (neckChart S).Meets (neckChart S) z w := by
  have he := S.injective_neck h
  have hexp : ∀ m (r : Coord 4), Circle.exp ((r + (w - z)) m) = Circle.exp (r m) := fun m r => by
    simp [Circle.exp_add, Circle.exp_sub, exp_eq_of_neckParam_eq he m]
  have hp : planePart (w - z) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (congrArg Prod.snd he).symm
  have h0 : (w - z) 0 = 0 := by simpa using congrArg Complex.re hp
  have h1 : (w - z) 1 = 0 := by simpa using congrArg Complex.im hp
  have hn : ∀ r : Coord 4, neckParam (r + (w - z)) = neckParam r := fun r =>
    Prod.ext (Prod.ext (hexp 2 r) (hexp 3 r)) (by simp [neckParam, hp])
  have hj : ∀ r, jacobian (fun r => r + (w - z)) r = 1 := fun r => by
    rw [← jacobian_id r]
    simp [jacobian]
  refine ⟨fun r => r + (w - z), by simp, Eventually.of_forall fun r => ⟨⟨by fun_prop,
    congrArg S.neck (hn r), by rw [hj]; simp [neckChart]⟩, ?_⟩⟩
  rw [hj]
  simp [neckChart, show w 0 = z 0 by simpa [sub_eq_zero] using h0,
    show w 1 = z 1 by simpa [sub_eq_zero] using h1]

/-- **Any two of the charts meet** over their common points. -/
theorem meets_modelChart (hm : D.IsMatched ξ ξ') {a b : (p.atlas.Index ⊕ p'.atlas.Index) ⊕ Unit}
    {z w : Coord 4} (hz : z ∈ modelDomain D p p' a) (hw : w ∈ modelDomain D p p' b)
    (h : (modelChart S ξ ξ' a).chart z = (modelChart S ξ ξ' b).chart w) :
    (modelChart S ξ ξ' a).Meets (modelChart S ξ ξ' b) z w := by
  have hl : ∀ {i : p.atlas.Index} {w}, w ∈ modelDomain D p p' (.inl (.inl i)) →
      ∀ᶠ r in 𝓝 w, ((modelChart S ξ ξ' (.inl (.inl i))).gram r).PosDef := fun {i w} hw => by
    filter_upwards [((p.atlas.isOpen_domain i).preimage spaceProj.continuous).mem_nhds hw.1]
      with r hr
    exact posDef_blockOne (g.posDef_gram i _ hr)
  have hn : ∀ {w}, ∀ᶠ r in 𝓝 w, ((neckChart S).gram r).PosDef := Eventually.of_forall fun r =>
    (neckPiece S r le_rfl).posDef_gram r (Metric.mem_ball_self one_pos)
  rcases a with (i | i) | ⟨⟩ <;> rcases b with (j | j) | ⟨⟩
  · exact meets_left hz hw h
  · exact meets_left_right hm hz hw h
  · exact (meets_neck_left hm hw hz h.symm).symm hn
  · exact (meets_left_right hm hw hz h.symm).symm (hl hw)
  · exact meets_right hz hw h
  · exact (meets_neck_right hm hw hz h.symm).symm hn
  · exact meets_neck_left hm hz hw h
  · exact meets_neck_right hm hz hw h
  · exact meets_neck_neck h

/-- The coordinates of the neck reach all its points. -/
theorem exists_neckParam_eq (q : (Circle × Circle) × ℂ) : ∃ r, neckParam r = q := by
  obtain ⟨⟨a, b⟩, u⟩ := q
  obtain ⟨α, rfl⟩ := Circle.exp_surjective a
  obtain ⟨β, rfl⟩ := Circle.exp_surjective b
  exact ⟨WithLp.toLp 2 ![u.re, u.im, α, β], Prod.ext rfl (Complex.ext (by simp [neckParam])
    (by simp [neckParam]))⟩

/-- **The charts of the early end have the same almost complex structure** as the others also over
the core of the neck. -/
theorem meetsComplex_left (hm : D.IsMatched ξ ξ') {a : (p.atlas.Index ⊕ p'.atlas.Index) ⊕ Unit}
    {j : p.atlas.Index} {z w : Coord 4} (hz : z ∈ modelDomain D p p' a)
    (hw : spaceProj w ∈ p.atlas.domain j) (hT : p.atlas.chart j (spaceProj w) ∉ D.tori)
    (h : (modelChart S ξ ξ' a).chart z = S.left (w 0, p.atlas.chart j (spaceProj w))) :
    (modelChart S ξ ξ' a).MeetsComplex (modelChart S ξ ξ' (.inl (.inl j))) z w := by
  by_cases hc : p.atlas.chart j (spaceProj w) ∈ coreCollars D
  swap
  · exact (meets_modelChart hm hz (b := .inl (.inl j)) ⟨hw, Or.inr hc⟩ h).complex
  obtain ⟨k, ⟨θ, s⟩, ⟨-, hs⟩, e⟩ := mem_iUnion.1 hc
  have hs0 : s ≠ 0 := fun h0 => hT (mem_iUnion.2 ⟨k, θ, by rw [← e, h0]⟩)
  obtain ⟨u, hu, hk⟩ := exists_root_side (w := ⟨w 0, s⟩) hs0 k
  obtain ⟨r, hr⟩ := exists_neckParam_eq (θ, u)
  have hp : planePart r = u := congrArg Prod.snd hr
  have hθ : (Circle.exp (r 2), Circle.exp (r 3)) = θ := congrArg Prod.fst hr
  have hr1 : r ∈ modelDomain D p p' (.inr ()) := by
    show |2 * r 0 * r 1| < 1
    rw [← im_sq_planePart, hp, hu]
    exact (abs_le.2 hs).trans_lt (by norm_num)
  have him : (planePart r ^ 2).im ≠ 0 := by
    rw [hp, hu]
    exact hs0
  have h1 : (neckChart S).chart r = S.left (w 0, p.atlas.chart j (spaceProj w)) := by
    show S.neck (neckParam r) = _
    rw [(eventually_neck_eq_left (Or.inr him)).self_of_nhds, hp, hk, hu, hθ, ← e]
  refine (meets_modelChart hm hz (b := .inr ()) hr1 (h.trans h1.symm)).complex.trans
    (FramedChart.MeetsComplex.trans ⟨squareMap, rfl, (eventually_neck_eq_left (Or.inr him)).mono
      fun _ h => isComplexChange_squareMap h⟩ (meets_flat D.isCollarPair hm.isFlatNear S.left hr1 hw
        (by rw [hp, hu]) ?_).complex)
  rw [hp, hk, hu, hθ, ← e]

end FarTopology.Excision
