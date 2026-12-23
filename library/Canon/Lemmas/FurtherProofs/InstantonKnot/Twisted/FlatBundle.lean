/-
The flat bundle of a map to the torus, and its lift off a dual curve.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Sections
import Canon.Lemmas.GaugeAnalysis.TwistedTorusMarking

/-!
# The flat bundle of a map to the torus

A map to the three-torus is given in the charts of an atlas by maps to space which differ by
integral vectors over one point.  The half turns about two orthogonal axes along the first two
periods make a flat bundle of it.  Off the points where the first two coordinates are integers this
bundle has a lift, and around these points the lift changes its sign.

## Main definitions

* `FurtherProofs.InstantonKnot.TorusMap`: a map to the torus, read in charts.
* `FurtherProofs.InstantonKnot.TorusMap.bundle`: its bundle.
* `FurtherProofs.InstantonKnot.TorusMap.cornerLift`: the lift.

## Main results

* `FurtherProofs.InstantonKnot.TorusMap.isConnection_zero`: the flat connection.
* `FurtherProofs.InstantonKnot.TorusMap.isMarking_cornerLift`: the lift is a marking.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.Marking GaugeAnalysis.TwistedTorus
open GaugeAnalysis.Excision.TwistedTorus (turn_mul_self powI powJ liftsRotation_inv units_ne_zero
  liftsRotation_pow turn turn_mul)
open FarTopology.Excision.ParallelFrame (lifts_mul)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- A map to the three-torus, read in the charts of an atlas: maps to space which differ by
integral vectors over one point. -/
structure TorusMap (A : BifoldAtlas n I M (∅ : Set M)) where
  /-- The maps to space. -/
  toFun : A.Index → Coord n → Coord 3
  continuousOn_toFun (i : A.Index) : ContinuousOn (toFun i) (A.domain i)
  exists_int {i j : A.Index} {x y : Coord n} (hx : x ∈ A.domain i) (hy : y ∈ A.domain j)
    (h : A.chart i x = A.chart j y) (k : Fin 3) : ∃ m : ℤ, (toFun j y - toFun i x) k = m

namespace TorusMap

variable {A : BifoldAtlas n I M (∅ : Set M)} (Θ : TorusMap A) {i j : A.Index} {x y : Coord n}

theorem continuousAt (hx : x ∈ A.domain i) : ContinuousAt (Θ.toFun i) x :=
  (Θ.continuousOn_toFun i).continuousAt ((A.isOpen_domain i).mem_nhds hx)

/-- Along a change of charts the difference is locally constant. -/
theorem sub_eventuallyEq {U : Set (Coord n)} {ψ : Coord n → Coord n} (hl : A.IsLift i j U ψ)
    (hx : x ∈ U) : (fun t => Θ.toFun j (ψ t) - Θ.toFun i t) =ᶠ[𝓝 x]
      fun _ => Θ.toFun j (ψ x) - Θ.toFun i x := by
  obtain ⟨hU, hi, hj, hs, hc⟩ := hl
  have hca : ContinuousAt (fun t => Θ.toFun j (ψ t) - Θ.toFun i t) x :=
    ((Θ.continuousAt (hj hx)).comp (hs.continuousOn.continuousAt (hU.mem_nhds hx))).sub
      (Θ.continuousAt (hi hx))
  filter_upwards [hca.eventually_mem (Metric.ball_mem_nhds _ one_pos), hU.mem_nhds hx] with t ht htU
  refine coord_ext fun k => ?_
  obtain ⟨a, ha⟩ := Θ.exists_int (hi htU) (hj htU) (hc t htU).symm k
  obtain ⟨b, hb⟩ := Θ.exists_int (hi hx) (hj hx) (hc x hx).symm k
  have hd := lt_of_le_of_lt (PiLp.norm_apply_le _ k) (mem_ball_iff_norm.1 ht)
  rw [show ∀ u v : Coord 3, (u - v) k = u k - v k from fun _ _ => rfl, ha, hb, ← Int.cast_sub,
    Real.norm_eq_abs, ← Int.cast_abs] at hd
  have h0 : a - b = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hd)
  rw [ha, hb, sub_eq_zero.1 h0]

/-- **The flat bundle**: half turns about two orthogonal axes along the first two periods. -/
def bundle : BifoldBundle A where
  transition i j x y := twist (Θ.toFun j y - Θ.toFun i x)
  isRotation _ _ _ _ _ _ _ := isRotation_twist _
  transition_self _ _ _ := by rw [sub_self, twist_zero]
  transition_comp _ _ _ _ _ _ hx hy hz hxy hyz := by
    rw [← twist_mul (Θ.exists_int hy.1 hz.1 hyz) (Θ.exists_int hx.1 hy.1 hxy), sub_add_sub_cancel]
  exists_extension i j _ ψ hl := ⟨fun r => twist (Θ.toFun j (ψ r) - Θ.toFun i r), fun _ hr =>
    (contDiffAt_const.congr_of_eventuallyEq
      ((Θ.sub_eventuallyEq hl hr).fun_comp twist)).contDiffWithinAt, fun _ _ _ => rfl⟩
  nontrivial_action _ _ hx s hs h1 h2 := absurd (isFree_of_mem_domain hx s hs h2) h1

/-- The zero form is a connection. -/
theorem isConnection_zero : Θ.bundle.IsConnection (0 : FrameOneForm A) := by
  refine ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl, fun _ _ _ => ?_, ?_⟩
  · show star (0 : End3) = -0
    rw [star_zero_end, neg_zero]
  · intro i j U ψ hl r hr _ μ
    have h : pderiv μ (fun t => Θ.bundle.transition i j t (ψ t)) r = 0 := by
      have e : (fun t => Θ.bundle.transition i j t (ψ t)) =ᶠ[𝓝 r]
          fun _ => twist (Θ.toFun j (ψ r) - Θ.toFun i r) :=
        (Θ.sub_eventuallyEq hl hr).fun_comp twist
      simp [pderiv, e.fderiv_eq]
    rw [h]
    simp [smul_zero_end]

/-! ### The lift -/

/-- The points of a chart where the second coordinate is no integer or the first one lies between
`m` and `m + 1`. -/
def slab (i : A.Index) (m : ℤ) : Set (Coord n) :=
  {x ∈ A.domain i | Θ.toFun i x ∈ offInteger 1 ∨ Θ.toFun i x 0 ∈ Ioo (m : ℝ) (m + 1)}

theorem isOpen_slab (i : A.Index) (m : ℤ) : IsOpen (Θ.slab i m) :=
  (Θ.continuousOn_toFun i).isOpen_inter_preimage (A.isOpen_domain i)
    ((isOpen_offInteger 1).union (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)))

open Classical in
/-- The number of a slab. -/
def level (p : A.Index × Set (Coord n)) : ℤ :=
  if h : ∃ m, p.2 = Θ.slab p.1 m then h.choose else 0

theorem slab_level (i : A.Index) (m : ℤ) : Θ.slab i (Θ.level (i, Θ.slab i m)) = Θ.slab i m := by
  have h : ∃ m', (i, Θ.slab i m).2 = Θ.slab (i, Θ.slab i m).1 m' := ⟨m, rfl⟩
  rw [level, dif_pos h]
  exact h.choose_spec.symm

/-- In a slab a point with an integral second coordinate has the number as integral part of the
first one. -/
theorem floor_eq_level {p : A.Index × Set (Coord n)} (hp : p ∈ range fun q : A.Index × ℤ =>
    (q.1, Θ.slab q.1 q.2)) (hx : x ∈ p.2) (h : Θ.toFun p.1 x ∉ offInteger 1) :
    Θ.toFun p.1 x ∈ offInteger 0 ∧ ⌊Θ.toFun p.1 x 0⌋ = Θ.level p := by
  obtain ⟨⟨i, m⟩, rfl⟩ := hp
  have h0 := ((Θ.slab_level i m).symm.subset hx).2.resolve_left h
  refine ⟨fun k hk => ?_, Int.floor_eq_iff.2 ⟨h0.1.le, h0.2⟩⟩
  rw [hk] at h0
  have h1 : Θ.level (i, Θ.slab i m) < k := by exact_mod_cast h0.1
  have h2 : k < Θ.level (i, Θ.slab i m) + 1 := by exact_mod_cast h0.2
  omega

/-- The quaternion frame of a piece. -/
def frame (p : A.Index × Set (Coord n)) (x : Coord n) : ℍ[ℝ] :=
  (-1 : ℝ) ^ (Θ.level p * ⌊Θ.toFun p.1 x 1⌋) • frameJI (Θ.toFun p.1 x)

theorem frame_ne_zero (p : A.Index × Set (Coord n)) (x : Coord n) : Θ.frame p x ≠ 0 :=
  smul_ne_zero (zpow_ne_zero _ (by norm_num)) (frameJI_ne_zero _)

theorem liftsRotation_frame (p : A.Index × Set (Coord n)) (x : Coord n) :
    LiftsRotation (Θ.frame p x) (pointTurn (Θ.toFun p.1 x)) := by
  have h : LiftsRotation (frameJI (Θ.toFun p.1 x)) (pointTurn (Θ.toFun p.1 x)) := by
    rw [frameJI, pointTurn, show ∀ a b : ℤ, turn a b = turn 0 b * turn a 0 by simp [turn_mul]]
    exact lifts_mul (liftsRotation_pow _).2 (liftsRotation_pow _).1
  rcases mul_self_eq_one_iff.1 (neg_one_zpow_sq (Θ.level p * ⌊Θ.toFun p.1 x 1⌋)) with e | e
  · simpa [frame, e] using h
  · exact ⟨by simp [frame, e, h.1], fun v => by simpa [frame, e] using h.2 v⟩

/-- Along a translation by periods the ratio of the frames `jᵇ iᵃ` depends on the integral part of
the second coordinate only. -/
theorem frameJI_ratio {v z z' : Coord 3} (hv : ∀ k, ∃ m : ℤ, v k = m) (h : ⌊z' 1⌋ = ⌊z 1⌋) :
    frameJI (z' + v) * (frameJI z')⁻¹ = frameJI (z + v) * (frameJI z)⁻¹ := by
  obtain ⟨a, ha⟩ := hv 0
  obtain ⟨b, hb⟩ := hv 1
  simp only [frameJI, powI, powJ, PiLp.add_apply, ha, hb, Int.floor_add_intCast, h,
    add_comm _ a, zpow_add₀ units_ne_zero.1, mul_inv_rev, mul_assoc,
    mul_inv_cancel_left₀ (zpow_ne_zero _ units_ne_zero.1)]

/-- That of the frames `iᵃ jᵇ` depends on the integral part of the first coordinate only. -/
theorem frameIJ_ratio {v z z' : Coord 3} (hv : ∀ k, ∃ m : ℤ, v k = m) (h : ⌊z' 0⌋ = ⌊z 0⌋) :
    frameIJ (z' + v) * (frameIJ z')⁻¹ = frameIJ (z + v) * (frameIJ z)⁻¹ := by
  obtain ⟨a, ha⟩ := hv 0
  obtain ⟨b, hb⟩ := hv 1
  simp only [frameIJ, powI, powJ, PiLp.add_apply, ha, hb, Int.floor_add_intCast, h,
    add_comm _ b, zpow_add₀ units_ne_zero.2, mul_inv_rev, mul_assoc,
    mul_inv_cancel_left₀ (zpow_ne_zero _ units_ne_zero.2)]

/-- Along a change of charts the ratio of the frames of two pieces is locally constant. -/
theorem eventually_frame_ratio {p q : A.Index × Set (Coord n)}
    (hp : p ∈ range fun r : A.Index × ℤ => (r.1, Θ.slab r.1 r.2))
    (hq : q ∈ range fun r : A.Index × ℤ => (r.1, Θ.slab r.1 r.2)) {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (hl : A.IsLift p.1 q.1 U ψ) (hx : x ∈ U) (hxp : x ∈ p.2)
    (hxq : ψ x ∈ q.2) : ∀ᶠ t in 𝓝 x,
      Θ.frame q (ψ t) * (Θ.frame p t)⁻¹ = Θ.frame q (ψ x) * (Θ.frame p x)⁻¹ := by
  set v := Θ.toFun q.1 (ψ x) - Θ.toFun p.1 x with hv
  have hc := Θ.continuousAt (hl.2.1 hx)
  have hψ : ContinuousAt ψ x := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hx)
  have hint : ∀ k, ∃ m : ℤ, v k = m :=
    Θ.exists_int (hl.2.1 hx) (hl.2.2.1 hx) (hl.2.2.2.2 x hx).symm
  have hsub : ∀ᶠ t in 𝓝 x, Θ.toFun q.1 (ψ t) = Θ.toFun p.1 t + v := by
    filter_upwards [Θ.sub_eventuallyEq hl hx] with t ht
    rw [hv, ← ht, add_sub_cancel]
  by_cases h : Θ.toFun p.1 x ∈ offInteger 1
  · have h' : Θ.toFun q.1 (ψ x) ∈ offInteger 1 := by
      rw [hsub.self_of_nhds, offInteger_add hint]
      exact h
    filter_upwards [hsub, hc.eventually (eventually_floor_eq h),
      ((Θ.continuousAt (hl.2.2.1 hx)).comp hψ).eventually (eventually_floor_eq h')]
      with t ht h1 h2
    simp only [frame, ratio_smul, h1]
    rw [show ⌊Θ.toFun q.1 (ψ t) 1⌋ = ⌊Θ.toFun q.1 (ψ x) 1⌋ from h2, ht, hsub.self_of_nhds,
      frameJI_ratio hint h1]
  · have h' : Θ.toFun q.1 (ψ x) ∉ offInteger 1 := by
      rw [hsub.self_of_nhds, offInteger_add hint]
      exact h
    obtain ⟨h0, h0l⟩ := Θ.floor_eq_level hp hxp h
    obtain ⟨h0', h0l'⟩ := Θ.floor_eq_level hq hxq h'
    have key : ∀ (r : A.Index × Set (Coord n)) (y : Coord n), ⌊Θ.toFun r.1 y 0⌋ = Θ.level r →
        Θ.frame r y = frameIJ (Θ.toFun r.1 y) := fun r y hy => by
      rw [frame, ← cornerSign_smul, smul_smul, cornerSign, hy, neg_one_zpow_sq, one_smul]
    filter_upwards [hsub, hc.eventually (eventually_floor_eq h0),
      ((Θ.continuousAt (hl.2.2.1 hx)).comp hψ).eventually (eventually_floor_eq h0')]
      with t ht h1 h2
    rw [key q _ (Eq.trans h2 h0l'), key p _ (Eq.trans h1 h0l), key q _ h0l', key p _ h0l, ht,
      hsub.self_of_nhds, frameIJ_ratio hint h1]

/-- **The lift** of the flat bundle off the points with two integral coordinates. -/
def cornerLift {w : Set M} (hw : ∀ i, ∀ x ∈ A.domain i,
    A.chart i x ∈ w ↔ Θ.toFun i x ∉ offInteger 0 ∧ Θ.toFun i x ∉ offInteger 1) :
    SpinLift Θ.bundle (univ \ (∅ ∪ w)) where
  pieces := range fun p : A.Index × ℤ => (p.1, Θ.slab p.1 p.2)
  isOpen_piece := by
    rintro p ⟨⟨i, m⟩, rfl⟩
    refine ⟨Θ.isOpen_slab i m, fun x hx => ⟨isRegularPoint_of_mem_domain hx.1, mem_univ _, ?_⟩⟩
    rintro (h | h)
    · exact h
    · obtain ⟨h0, h1⟩ := (hw i x hx.1).1 h
      exact h0 (Θ.floor_eq_level ⟨(i, m), rfl⟩ hx h1).1
  exists_piece m hm := by
    obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
    by_cases h1 : Θ.toFun i x ∈ offInteger 1
    · exact ⟨_, ⟨(i, 0), rfl⟩, x, ⟨hx, Or.inl h1⟩, rfl⟩
    · have h0 : Θ.toFun i x ∈ offInteger 0 :=
        not_not.1 fun h0 => hm.2 (Or.inr ((hw i x hx).2 ⟨h0, h1⟩))
      exact ⟨_, ⟨(i, ⌊Θ.toFun i x 0⌋), rfl⟩, x,
        ⟨hx, Or.inr ⟨lt_of_le_of_ne (Int.floor_le _) (h0 _).symm, Int.lt_floor_add_one _⟩⟩, rfl⟩
  lift p q x y := Θ.frame q y * (Θ.frame p x)⁻¹
  liftsRotation p hp q hq x hx y hy e := by
    obtain ⟨⟨i, m⟩, rfl⟩ := hp
    obtain ⟨⟨j, m'⟩, rfl⟩ := hq
    show LiftsRotation _ (twist (Θ.toFun j y - Θ.toFun i x))
    rw [twist_eq (Θ.exists_int hx.1 hy.1 e)]
    exact lifts_mul (Θ.liftsRotation_frame _ y)
      (liftsRotation_inv (Θ.liftsRotation_frame _ x) (turn_mul_self _ _))
  lift_comp p _ q _ o _ x _ y _ z _ _ _ := by
    rw [mul_assoc, inv_mul_cancel_left₀ (Θ.frame_ne_zero _ _)]
  continuousOn_lift p hp q hq U ψ hl r hr :=
    ((continuousAt_const (y := Θ.frame q (ψ r) * (Θ.frame p r)⁻¹)).congr
      ((Θ.eventually_frame_ratio hp hq hl hr.1.1 hr.1.2 hr.2).mono fun _ h =>
        h.symm)).continuousWithinAt

/-- **The lift changes its sign** around the points with two integral coordinates, if through each
of them there is a disc on which these coordinates are coordinates. -/
theorem isMarking_cornerLift {w : Set M} (hw : ∀ i, ∀ x ∈ A.domain i,
    A.chart i x ∈ w ↔ Θ.toFun i x ∉ offInteger 0 ∧ Θ.toFun i x ∉ offInteger 1)
    (hm : ∀ m ∈ w, IsCodimTwoAt n (univ \ ∅) w m)
    (hd : ∀ m ∈ w, ∃ i, ∃ x₀ ∈ A.domain i, A.chart i x₀ = m ∧ ∃ c : ℝ × ℝ → Coord n,
      c (Θ.toFun i x₀ 0, Θ.toFun i x₀ 1) = x₀ ∧
        ∀ᶠ u in 𝓝 (Θ.toFun i x₀ 0, Θ.toFun i x₀ 1), ContinuousAt c u ∧
          Θ.toFun i (c u) 0 = u.1 ∧ Θ.toFun i (c u) 1 = u.2) :
    (Θ.cornerLift hw).IsMarking univ w := by
  refine GaugeAnalysis.MarkedExamples.isMarking_of_jump _ (fun m h => hm m h.1.1) fun m hm => ?_
  obtain ⟨i, x₀, hx₀, rfl, c, hc₀, hc⟩ := hd m hm.1.1
  refine ⟨i, x₀, hx₀, rfl, fun O hO hxO => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, Θ.toFun i x₀ 0 = a := by
    simpa [offInteger] using ((hw i x₀ hx₀).1 hm.1.1).1
  obtain ⟨b, hb⟩ : ∃ b : ℤ, Θ.toFun i x₀ 1 = b := by
    simpa [offInteger] using ((hw i x₀ hx₀).1 hm.1.1).2
  rw [ha, hb] at hc hc₀
  have hcO : ∀ᶠ u in 𝓝 ((a : ℝ), (b : ℝ)), c u ∈ O ∩ A.domain i := hc.self_of_nhds.1.eventually
    (by rw [hc₀]; exact (hO.inter (A.isOpen_domain i)).mem_nhds ⟨hxO, hx₀⟩)
  obtain ⟨ε', hε', hball'⟩ := Metric.eventually_nhds_iff_ball.1 (hc.and hcO)
  obtain ⟨ε, hε, hε1, hball⟩ : ∃ ε > 0, ε < 1 ∧ ∀ u ∈ Metric.ball ((a : ℝ), (b : ℝ)) ε,
      (ContinuousAt c u ∧ Θ.toFun i (c u) 0 = u.1 ∧ Θ.toFun i (c u) 1 = u.2) ∧
        c u ∈ O ∩ A.domain i :=
    ⟨min ε' (1 / 2), lt_min hε' (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
      fun u hu => hball' u (Metric.ball_subset_ball (min_le_left _ _) hu)⟩
  set B := Metric.ball ((a : ℝ), (b : ℝ)) ε with hB
  have hmem : ∀ s t : ℝ, |s| < ε → |t| < ε → ((a : ℝ) + s, (b : ℝ) + t) ∈ B := fun s t hs ht => by
    rw [hB, mem_ball_iff_norm, Prod.mk_sub_mk, add_sub_cancel_left, add_sub_cancel_left]
    exact max_lt hs ht
  have hB1 : ∀ u ∈ B, |u.1 - a| < ε ∧ |u.2 - b| < ε := fun u hu =>
    max_lt_iff.1 (mem_ball_iff_norm.1 hu)
  have hε2 : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
  have hε2' : |-(ε / 2)| < ε := by rw [abs_neg]; exact hε2
  have h0 : |(0 : ℝ)| < ε := by rwa [abs_zero]
  have hε3 := half_pos hε
  let P : A.Index × Set (Coord n) := (i, Θ.slab i a)
  let P' : A.Index × Set (Coord n) := (i, Θ.slab i (a - 1))
  have hright : ∀ u ∈ B, (a : ℝ) < u.1 → c u ∈ O ∩ P.2 := fun u hu h => by
    obtain ⟨⟨-, h1, -⟩, h2, h3⟩ := hball u hu
    exact ⟨h2, h3, Or.inr (by rw [h1]; exact ⟨h, by linarith [(abs_lt.1 (hB1 u hu).1).2]⟩)⟩
  have hleft : ∀ u ∈ B, u.1 < (a : ℝ) → c u ∈ O ∩ P'.2 := fun u hu h => by
    obtain ⟨⟨-, h1, -⟩, h2, h3⟩ := hball u hu
    refine ⟨h2, h3, Or.inr ?_⟩
    rw [h1]
    push_cast
    exact ⟨by linarith [(abs_lt.1 (hB1 u hu).1).1], by linarith⟩
  have hoff : ∀ u ∈ B, u.2 ≠ b → c u ∈ O ∩ P.2 := fun u hu h => by
    obtain ⟨⟨-, -, h1⟩, h2, h3⟩ := hball u hu
    refine ⟨h2, h3, Or.inl fun k hk => h ?_⟩
    have h4 := (hB1 u hu).2
    rw [← h1, hk, ← Int.cast_sub, ← Int.cast_abs] at h4
    have h5 : k - b = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4.trans hε1)
    rw [← h1, hk, sub_eq_zero.1 h5]
  have hnot : ∀ s : ℝ, |s| < ε → Θ.toFun i (c (a + s, b + 0)) ∉ offInteger 1 := fun s hs h =>
    h b (by rw [(hball _ (hmem s 0 hs h0)).1.2.2, add_zero])
  have hP : Θ.level P = a := by
    rw [← (Θ.floor_eq_level ⟨(i, a), rfl⟩
      (hright _ (hmem (ε / 2) 0 hε2 h0) (by simpa using hε)).2 (hnot _ hε2)).2,
      (hball _ (hmem (ε / 2) 0 hε2 h0)).1.2.1]
    exact Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  have hP' : Θ.level P' = a - 1 := by
    rw [← (Θ.floor_eq_level ⟨(i, a - 1), rfl⟩
      (hleft _ (hmem (-(ε / 2)) 0 hε2' h0) (by simpa using hε)).2 (hnot _ hε2')).2,
      (hball _ (hmem (-(ε / 2)) 0 hε2' h0)).1.2.1]
    exact Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hval : ∀ t : ℝ, |t| < ε → (Θ.cornerLift hw).lift P P' (c (a + -(ε / 2), b + t))
      (c (a + -(ε / 2), b + t)) = (-1 : ℝ) ^ ⌊(b : ℝ) + t⌋ • (1 : ℍ[ℝ]) := fun t ht => by
    show Θ.frame P' _ * (Θ.frame P _)⁻¹ = _
    rw [frame, frame, hP, hP', ratio_smul, show P'.1 = i from rfl,
      mul_inv_cancel₀ (frameJI_ne_zero _), (hball _ (hmem _ t hε2' ht)).1.2.2, ← zpow_neg,
      ← zpow_add₀ (by norm_num), ← sub_eq_add_neg, ← sub_mul, sub_sub_cancel_left, neg_one_mul,
      zpow_neg, ← eq_inv_of_mul_eq_one_left (neg_one_zpow_sq _)]
  have hpre : ∀ s : Set (ℝ × ℝ), IsPreconnected (B ∩ s) → IsPreconnected (c '' (B ∩ s)) :=
    fun s hs => hs.image _ fun u hu => (hball u hu.1).1.1.continuousWithinAt
  have hconv : ∀ s : Set (ℝ × ℝ), Convex ℝ s → IsPreconnected (B ∩ s) := fun s hs =>
    ((convex_ball _ _).inter hs).isPreconnected
  have hup := hconv {u | (b : ℝ) < u.2} (convex_halfSpace_gt (f := Prod.snd) ⟨fun _ _ => rfl,
    fun _ _ => rfl⟩ _)
  have hlow := hconv {u | u.2 < (b : ℝ)} (convex_halfSpace_lt (f := Prod.snd) ⟨fun _ _ => rfl,
    fun _ _ => rfl⟩ _)
  have hri := hconv {u | (a : ℝ) < u.1} (convex_halfSpace_gt (f := Prod.fst) ⟨fun _ _ => rfl,
    fun _ _ => rfl⟩ _)
  have hle := hconv {u | u.1 < (a : ℝ)} (convex_halfSpace_lt (f := Prod.fst) ⟨fun _ _ => rfl,
    fun _ _ => rfl⟩ _)
  have hC : IsPreconnected
      (B ∩ ({u | (b : ℝ) < u.2} ∪ {u | (a : ℝ) < u.1} ∪ {u | u.2 < (b : ℝ)})) := by
    rw [inter_union_distrib_left, inter_union_distrib_left]
    exact IsPreconnected.union (a + ε / 2, b + -(ε / 2))
      (Or.inr ⟨hmem _ _ hε2 hε2', by simpa using hε⟩) ⟨hmem _ _ hε2 hε2', by simpa using hε⟩
      (IsPreconnected.union (a + ε / 2, b + ε / 2) ⟨hmem _ _ hε2 hε2, by simpa using hε⟩
        ⟨hmem _ _ hε2 hε2, by simpa using hε⟩ hup hri) hlow
  refine ⟨P, ⟨(i, a), rfl⟩, P', ⟨(i, a - 1), rfl⟩, rfl, rfl, _, _, hpre _ hC, hpre _ hle, ?_,
    image_subset_iff.2 fun u hu => hleft u hu.1 hu.2, c (a + -(ε / 2), b + ε / 2),
    ⟨mem_image_of_mem _ ⟨hmem _ _ hε2' hε2, Or.inl (Or.inl (by simpa using hε))⟩,
      mem_image_of_mem _ ⟨hmem _ _ hε2' hε2, by simpa using hε⟩⟩, c (a + -(ε / 2), b + -(ε / 2)),
    ⟨mem_image_of_mem _ ⟨hmem _ _ hε2' hε2', Or.inr (by simpa using hε)⟩,
      mem_image_of_mem _ ⟨hmem _ _ hε2' hε2', by simpa using hε⟩⟩, ?_⟩
  · rintro _ ⟨u, ⟨hu, (h | h) | h⟩, rfl⟩
    · exact hoff u hu (ne_of_gt h)
    · exact hright u hu h
    · exact hoff u hu (ne_of_lt h)
  · rw [hval _ hε2, hval _ hε2', show ⌊(b : ℝ) + ε / 2⌋ = b from
      Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩, show ⌊(b : ℝ) + -(ε / 2)⌋ = b - 1 from
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩,
      zpow_sub_one₀ (by norm_num)]
    intro h
    have h1 := congrArg (fun q : ℍ[ℝ] => q.re) h
    have h2 : (-1 : ℝ) ^ b ≠ 0 := zpow_ne_zero _ (by norm_num)
    simp at h1
    exact h2 (by linarith)

end TorusMap

end FurtherProofs.InstantonKnot
