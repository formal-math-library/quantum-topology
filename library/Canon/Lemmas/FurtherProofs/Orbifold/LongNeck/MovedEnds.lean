/-
Ends of orbifolds which are moved along the lines of their time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderTimes
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OverlappingHalves
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SlowMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification

/-!
# Moved ends of orbifolds

A change of the times moves the points of the cylindrical ends of an orbifold.  The orbifold on
which the times run slower is identified with the first one by these moves.

## Main definitions

* `FurtherProofs.Orbifold.moveEnds Φ κ`: the points of the ends `Φ` are moved.
* `FurtherProofs.Orbifold.IsEndTime.moved`: a homeomorphism of the orbifold.

## Main result

* `FurtherProofs.Orbifold.IsEndTime.isIdentification_moved`: it identifies the bundles.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function
open FurtherProofs.InstantonKnot (TimeChange changeTime)
open FurtherProofs.PropertyP (lateTime_of_ge lateTime_pos_iff lateTime_nonpos)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I L] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {n : ℕ}
  {T : MetricFrame I L (n + 1)} {K : Type*} {Φ : K → T.End J} {s : L → ℝ}

theorem MetricFrame.End.sign_mul (e : T.End J) (t : ℝ) : e.sign * (e.sign * t) = t := by
  rw [← mul_assoc, e.sign_mul_self, one_mul]

/-- A change of the times which start at `3`, on an end. -/
@[simps]
def MetricFrame.End.onEnd (e : T.End J) (κ : TimeChange) : ℝ ≃ₜ ℝ where
  toFun t := e.sign * (κ.toFun (e.sign * t - 3) + 3)
  invFun t := e.sign * (κ.invFun (e.sign * t - 3) + 3)
  left_inv t := by
    simp only [e.sign_mul, add_sub_cancel_right, κ.left_inv, sub_add_cancel]
  right_inv t := by
    simp only [e.sign_mul, add_sub_cancel_right, κ.right_inv, sub_add_cancel]
  continuous_toFun := continuous_const.mul ((κ.contDiff_toFun.continuous.comp (by fun_prop)).add
    continuous_const)
  continuous_invFun := continuous_const.mul ((κ.contDiff_invFun.continuous.comp (by fun_prop)).add
    continuous_const)

theorem MetricFrame.End.contDiff_onEnd (e : T.End J) (κ : TimeChange) : ContDiff ℝ ∞ (e.onEnd κ) :=
  contDiff_const.mul ((κ.contDiff_toFun.comp ((contDiff_const.mul contDiff_id).sub
    contDiff_const)).add contDiff_const)

theorem MetricFrame.End.deriv_onEnd (e : T.End J) (κ : TimeChange) (t : ℝ) :
    deriv (e.onEnd κ) t = deriv κ.toFun (e.sign * t - 3) := by
  have h1 := (((κ.hasDerivAt (e.sign * t - 3)).comp t
    (((hasDerivAt_id t).const_mul e.sign).sub_const 3)).add_const 3).const_mul e.sign
  refine h1.deriv.trans ?_
  linear_combination deriv κ.toFun (e.sign * t - 3) * e.sign_mul_self

open scoped Classical in
/-- The points of the ends are moved along the lines of the time. -/
def moveEnds (Φ : K → T.End J) (κ : TimeChange) (x : L) : L :=
  if h : ∃ k, x ∈ (Φ k).map.target then
    (Φ h.choose).map (changeTime _ ((Φ h.choose).onEnd κ) ((Φ h.choose).map.symm x))
  else x

/-- Off the ends the points do not move. -/
theorem moveEnds_of_notMem {κ : TimeChange} {x : L} (hx : x ∉ ⋃ k, (Φ k).map.target) :
    moveEnds Φ κ x = x := dif_neg fun ⟨k, hk⟩ => hx (mem_iUnion.2 ⟨k, hk⟩)

/-- The ends are mapped to themselves. -/
theorem changeTime_mem_source (κ : TimeChange) (e : T.End J) {p : ℝ × e.Slice}
    (hp : p ∈ e.map.source) : changeTime _ (e.onEnd κ) p ∈ e.map.source := by
  rw [e.mem_source_map] at hp ⊢
  show 0 < e.sign * (e.sign * (κ.toFun (e.sign * p.1 - 3) + 3))
  rw [e.sign_mul]
  linarith [κ.lt_toFun (c := -3) (t := e.sign * p.1 - 3) (by norm_num) (by linarith)]

section Disjoint

variable (hΦ : Pairwise (Disjoint on fun k => (Φ k).map.target)) (κ : TimeChange)
include hΦ

/-- The points of one end. -/
theorem moveEnds_map (k : K) {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) :
    moveEnds Φ κ ((Φ k).map p) = (Φ k).map (changeTime _ ((Φ k).onEnd κ) p) := by
  have hx : ∃ l, (Φ k).map p ∈ (Φ l).map.target := ⟨k, (Φ k).map.map_source hp⟩
  have hl : hx.choose = k := by
    by_contra hl
    exact disjoint_left.1 (hΦ hl) hx.choose_spec ((Φ k).map.map_source hp)
  rw [moveEnds, dif_pos hx]
  generalize hx.choose = l at hl
  subst hl
  rw [(Φ l).map.left_inv hp]

/-- The points are moved back. -/
theorem moveEnds_symm (x : L) : moveEnds Φ κ.symm (moveEnds Φ κ x) = x := by
  by_cases hx : x ∈ ⋃ k, (Φ k).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (Φ k).map.source, (Φ k).map p = x :=
      ⟨_, (Φ k).map.map_target hk, (Φ k).map.right_inv hk⟩
    rw [moveEnds_map hΦ κ k hp, moveEnds_map hΦ κ.symm k (changeTime_mem_source κ _ hp)]
    exact congrArg _ ((changeTime _ ((Φ k).onEnd κ)).left_inv (mem_univ p))
  · rw [moveEnds_of_notMem hx, moveEnds_of_notMem hx]

/-- Near a point of an end. -/
theorem moveEnds_eventuallyEq (k : K) {p : ℝ × (Φ k).Slice} (hp : p ∈ (Φ k).map.source) :
    moveEnds Φ κ =ᶠ[𝓝 ((Φ k).map p)]
      ((Φ k).map.symm.trans (changeTime _ ((Φ k).onEnd κ))).trans (Φ k).map := by
  filter_upwards [(Φ k).map.open_target.mem_nhds ((Φ k).map.map_source hp)] with x hx
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ (Φ k).map.source, (Φ k).map q = x :=
    ⟨_, (Φ k).map.map_target hx, (Φ k).map.right_inv hx⟩
  rw [moveEnds_map hΦ κ k hq]
  exact congrArg (fun q => (Φ k).map (changeTime _ ((Φ k).onEnd κ) q)) ((Φ k).map.left_inv hq).symm

/-- Before the time zero the points do not move. -/
theorem moveEnds_of_neg (hs : IsEndTime Φ s) {x : L} (hx : s x ≤ 0) : moveEnds Φ κ x = x := by
  by_cases hxe : x ∈ ⋃ k, (Φ k).map.target
  · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq hxe
    rw [hs.apply_map_sign_mul k ht] at hx
    have h1 : t ≤ 3 := by
      by_contra! h1
      linarith [(lateTime_pos_iff (t := t - 1)).2 (by linarith)]
    rw [moveEnds_map hΦ κ k (((Φ k).mem_source_sign_mul y).2 ht)]
    refine congrArg (Φ k).map (Prod.ext ?_ rfl)
    show (Φ k).sign * (κ.toFun ((Φ k).sign * ((Φ k).sign * t) - 3) + 3) = _
    rw [(Φ k).sign_mul, κ.eq_self _ (by linarith), sub_add_cancel]
  · exact moveEnds_of_notMem hxe

/-- The times of the moved points. -/
theorem apply_moveEnds (hs : IsEndTime Φ s) (x : L) : s (moveEnds Φ κ x) = κ.toFun (s x) := by
  rcases le_or_gt (s x) 0 with hx | hx
  · rw [moveEnds_of_neg hΦ κ hs hx, κ.eq_self _ hx]
  · obtain ⟨k, t, ht, y, rfl⟩ := exists_map_sign_mul_eq (Φ := Φ) (x := x) <| by
      by_contra hxe
      linarith [hs.eq_neg_one x hxe]
    rw [hs.apply_map_sign_mul k ht, lateTime_pos_iff] at hx
    have h1 := κ.lt_toFun (c := 0) (t := t - 3) le_rfl (by linarith)
    rw [moveEnds_map hΦ κ k (((Φ k).mem_source_sign_mul y).2 ht), hs.apply_map_sign_mul k ht,
      lateTime_of_ge hx.le, show t - 1 - 2 = t - 3 by ring]
    have h2 : changeTime _ ((Φ k).onEnd κ) ((Φ k).sign * t, y) =
        ((Φ k).sign * (κ.toFun (t - 3) + 3), y) := by
      refine Prod.ext ?_ rfl
      show (Φ k).sign * (κ.toFun ((Φ k).sign * ((Φ k).sign * t) - 3) + 3) = _
      rw [(Φ k).sign_mul]
    rw [h2, hs.apply_map_sign_mul k (by linarith), lateTime_of_ge (by linarith)]
    ring

/-- **The points of the ends are moved** along the lines of the time. -/
@[simps]
def IsEndTime.moved (hs : IsEndTime Φ s) : L ≃ₜ L :=
  have hc (κ : TimeChange) : Continuous (moveEnds Φ κ) := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ ⋃ k, (Φ k).map.target
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (Φ k).map.source, (Φ k).map p = x :=
        ⟨_, (Φ k).map.map_target hk, (Φ k).map.right_inv hk⟩
      refine (OpenPartialHomeomorph.continuousAt _ ?_).congr (moveEnds_eventuallyEq hΦ κ k hp).symm
      refine ⟨⟨(Φ k).map.map_source hp, mem_univ _⟩, ?_⟩
      show changeTime _ ((Φ k).onEnd κ) ((Φ k).map.symm ((Φ k).map p)) ∈ (Φ k).map.source
      rw [(Φ k).map.left_inv hp]
      exact changeTime_mem_source κ _ hp
    · refine continuousAt_id.congr ?_
      have h1 : s x < 0 := (hs.eq_neg_one x hx).trans_lt (by norm_num)
      filter_upwards [(isOpen_lt hs.contMDiff.continuous continuous_const).mem_nhds h1] with y hy
        using (moveEnds_of_neg hΦ κ hs (le_of_lt hy)).symm
  { toFun := moveEnds Φ κ
    invFun := moveEnds Φ κ.symm
    left_inv := moveEnds_symm hΦ κ
    right_inv := moveEnds_symm hΦ κ.symm
    continuous_toFun := hc κ
    continuous_invFun := hc κ.symm }

end Disjoint

section Cylinder

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] {T₀ : MetricFrame J N n} {ε c : ℝ}

/-- The time on a cylinder is smooth. -/
private theorem contMDiff_time (ε c : ℝ) :
    IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun p : ℝ × N => ε * p.1 + c :=
  (show ContDiff ℝ ∞ fun t : ℝ => ε * t + c by fun_prop).contMDiff.comp contMDiff_fst

/-- The derivatives of the time on a cylinder. -/
private theorem frameDeriv_time (p : ℝ × N) (i : Fin (n + 1)) :
    T₀.cylinder.frameDeriv i (fun p : ℝ × N => ε * p.1 + c) p =
      (Fin.cons ε 0 : Fin (n + 1) → ℝ) i := by
  have h1 := (contMDiff_time (J := J) (N := N) ε c).isDiffFunctionAt p
  refine Fin.cases ?_ (fun i => ?_) i
  · refine (T₀.frameDeriv_cylinder_zero h1).trans ?_
    simp
  · exact (T₀.frameDeriv_cylinder_succ i h1).trans
      (T₀.frameDeriv_fun_const i (ε * p.1 + c) p.2)

/-- The time on a cylinder. -/
private theorem isNeckTime_cylinder_add (hε : ε * ε = 1) :
    T₀.cylinder.IsNeckTime fun p : ℝ × N => ε * p.1 + c where
  contMDiff := contMDiff_time ε c
  sum_sq_frameDeriv_le p := by
    simp only [frameDeriv_time, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
    simp [pow_two, hε]

theorem MetricFrame.gradientSq_cylinder (hε : ε * ε = 1) (p : ℝ × N) :
    T₀.cylinder.gradientSq (fun p : ℝ × N => ε * p.1 + c) p = Matrix.single 0 0 1 := by
  ext i k
  rw [gradientSq, Matrix.vecMulVec_apply, frameDeriv_time, frameDeriv_time]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [hε, (Fin.succ_ne_zero _).symm]

end Cylinder

section Bundle

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {B : ∀ k, MetricBundle (Φ k).frame V}

/-- The gradient of the time on an end. -/
theorem IsEndTime.gradientSq_map (hs : IsEndTime Φ s) (k : K) {p : ℝ × (Φ k).Slice}
    (hp : 3 < (Φ k).sign * p.1) : T.gradientSq s ((Φ k).map p) = Matrix.single 0 0 1 := by
  have h1 := isNeckTime_cylinder_add (T₀ := (Φ k).frame) (c := -3) (Φ k).sign_mul_self
  have h2 : Continuous fun q : ℝ × (Φ k).Slice => (Φ k).sign * q.1 := by fun_prop
  rw [← MetricFrame.gradientSq_cylinder (T₀ := (Φ k).frame) (c := -3) (Φ k).sign_mul_self p]
  refine (Φ k).isIdentification.gradientSq_eq hs.contMDiff h1.contMDiff (δ := 1) (c := 0)
    (one_mul 1) (((Φ k).mem_source_map p).2 (by linarith)) ?_
  filter_upwards [(isOpen_lt continuous_const h2).mem_nhds hp] with q hq
  have h3 : 3 < (Φ k).sign * q.1 := hq
  rw [Function.comp_apply, hs.apply_map k q (((Φ k).mem_source_map q).2 (by linarith)),
    lateTime_of_ge (by linarith)]
  ring

variable [I.Boundaryless] [J.Boundaryless]

/-- The metric for which the time runs slower, on an end. -/
private theorem slowed_map (hs : IsEndTime Φ s) (κ : TimeChange) (k : K) {p : ℝ × (Φ k).Slice}
    (hp : p ∈ (Φ k).map.source) :
    (hs.slowed κ.contDiff_slowness κ.slowness_pos).toFun ((Φ k).map p) =
      ((isNeckTime_cylinder_add (T₀ := (Φ k).frame) (c := -3) (Φ k).sign_mul_self).slowed
        κ.contDiff_slowness κ.slowness_pos).toFun p := by
  have h0 := ((Φ k).mem_source_map p).1 hp
  rcases le_or_gt ((Φ k).sign * p.1) 3 with h1 | h1
  · rw [MetricFrame.IsNeckTime.slowed_eq_one, MetricFrame.IsNeckTime.slowed_eq_one]
    · exact κ.slowness_eq_one (by linarith)
    · refine κ.slowness_eq_one ?_
      rw [hs.apply_map k p hp]
      exact lateTime_nonpos (by linarith)
  · rw [MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.IsNeckTime.slowed_toFun,
      hs.gradientSq_map k h1, MetricFrame.gradientSq_cylinder (Φ k).sign_mul_self,
      hs.apply_map k p hp, lateTime_of_ge (by linarith),
      show (Φ k).sign * p.1 - 1 - 2 = (Φ k).sign * p.1 + -3 by ring]

/-- **The ends are moved** by an identification. -/
theorem IsEndTime.isIdentification_moved
    (hΦ : Pairwise (Disjoint on fun k => (Φ k).map.target)) (hs : IsEndTime Φ s) (κ : TimeChange)
    (hB : ∀ k, (B k).cylinder.IsIdentification F (Φ k).map) :
    (F.stretch (hs.slowed κ.contDiff_slowness κ.slowness_pos)).IsIdentification F
      (hs.moved hΦ κ).toOpenPartialHomeomorph := by
  refine .of_forall_exists fun x _ => ?_
  by_cases hx : x ∈ ⋃ k, (Φ k).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (Φ k).map.source, (Φ k).map p = x :=
      ⟨_, (Φ k).map.map_target hk, (Φ k).map.right_inv hk⟩
    refine ⟨_, (((hB k).stretch fun p hp => slowed_map hs κ k hp).symm.trans
      ((B k).isIdentification_changeTime ((Φ k).contDiff_onEnd κ) ((Φ k).contDiff_onEnd κ.symm)
        (fun t => ?_) fun q => ?_)).trans (hB k), ?_, moveEnds_eventuallyEq hΦ κ k hp⟩
    · rw [(Φ k).deriv_onEnd]
      exact (κ.deriv_pos _).ne'
    · rw [MetricFrame.IsNeckTime.slowed_toFun, MetricFrame.gradientSq_cylinder (Φ k).sign_mul_self,
        (Φ k).deriv_onEnd]
      rfl
    · refine ⟨⟨(Φ k).map.map_source hp, mem_univ _⟩, ?_⟩
      show changeTime _ ((Φ k).onEnd κ) ((Φ k).map.symm ((Φ k).map p)) ∈ (Φ k).map.source
      rw [(Φ k).map.left_inv hp]
      exact changeTime_mem_source κ _ hp
  · have h1 : s x < 0 := (hs.eq_neg_one x hx).trans_lt (by norm_num)
    have h2 := isOpen_lt hs.contMDiff.continuous (continuous_const (y := (0 : ℝ)))
    refine ⟨_, (F.isIdentification_stretch h2 fun y hy => ?_).symm, h1, ?_⟩
    · exact MetricFrame.IsNeckTime.slowed_eq_one _ _ _ (κ.slowness_eq_one (le_of_lt hy))
    · filter_upwards [h2.mem_nhds h1] with y hy using moveEnds_of_neg hΦ κ hs (le_of_lt hy)

end Bundle

end FurtherProofs.Orbifold
