/-
Parallel transport of a bifold bundle as parallel frames of its quaternion bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.UnitHolonomies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.LoopSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.UnitFrames

/-!
# Parallel frames of a bifold bundle

The parallel transport of a connection on a bifold bundle gives parallel frames of its bundle of
quaternion algebras along the loops of a cylinder function.  So the values of the function are
functions of the holonomies in the unit frames of the lift.

## Main results

* `FurtherProofs.InstantonKnot.Official.isFormAt_transportTurn`: the parallel frames.
* `FurtherProofs.InstantonKnot.Official.exists_value_eq_quaternionFunction`: the values.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)} [LindelofSpace M]
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℝ × Y → M} {α β : ℝ}
  {W : Set Y} {u : Y → ℝ → A.Index → Coord n → End3} {p : ℝ × Y}
  {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hB : P.IsConnection B)

/-- The covariant derivative of a section for a connection, in a chart. -/
private theorem mfderiv_read_eq (ha : ∀ x i, (a x i).re = 0)
    {k : (frameCover (I := I) g ho hA).Index} {x : M} (hk : x ∈ A.chart k.1 '' A.domain k.1)
    {f : M → ℍ[ℝ]} (hf : (quaternionBundle g ho hA hB).IsDiffAt f x) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℍ[ℝ]) ((quaternionBundle g ho hA hB).read k f) x v =
      (quaternionBundle g ho hA hB).turn k x ((frameCover (I := I) g ho hA).toMetricFrame.value
        ((quaternionBundle g ho hA hB).covForm a f x) x v) -
          imAction (formValue (B + ofForm g ho hA P a) k.1 x v)
            ((quaternionBundle g ho hA hB).read k f x) := by
  set T := (frameCover (I := I) g ho hA).toMetricFrame
  set F := quaternionBundle g ho hA hB
  have h0 (v : TangentSpace I x) : formValue (B + ofForm g ho hA P a) k.1 x v =
      formValue B k.1 x v + skewOf (F.turn k x (vectorValue (I := I) g ho hA (a x) x v)) := by
    rw [turn_eq_chartTurn g ho hA hB hk, ← formValue_ofForm g ho hA P a hk]
    simp only [formValue_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  have h1 (i : Fin n) : F.turn k x (F.covForm a f x i) = frameDeriv T.frame i (F.read k f) x +
      imAction (formValue (B + ofForm g ho hA P a) k.1 x (T.frame i x)) (F.read k f x) := by
    have h2 : (F.turn k x (a x i)).re = 0 := by
      rw [re_apply_of_map_mul (F.turn_mul k x), ha]
    rw [QuaternionBundle.covForm_apply, map_add, F.toMetricBundle.turn_deriv hk hf i, h0,
      vectorValue_frame, map_add, LinearMap.add_apply, imAction_of_skew (star_skewOf _),
      spinValue_skewOf, imQuaternion_vecPart h2, add_assoc]
    exact congrArg (fun w : ℍ[ℝ] => _ + (_ + w)) (F.turn_lie _ _ _ _)
  have h2 : mfderiv I 𝓘(ℝ, ℍ[ℝ]) (F.read k f) x v =
      ∑ i, T.coeff i x v • frameDeriv T.frame i (F.read k f) x := by
    conv_lhs => rw [← T.sum_coeff_smul x v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have h3 : imAction (formValue (B + ofForm g ho hA P a) k.1 x v) (F.read k f x) =
      ∑ i, T.coeff i x v • imAction (formValue (B + ofForm g ho hA P a) k.1 x (T.frame i x))
        (F.read k f x) := by
    conv_lhs => rw [← T.sum_coeff_smul x v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [T.value_apply, map_sum, h2, h3]
  simp only [map_smul, h1, smul_add, Finset.sum_add_distrib, add_sub_cancel_right]
  rfl

/-- **Parallel transport** gives parallel frames. -/
theorem isFormAt_transportTurn (ha : (quaternionBundle g ho hA hB).IsConnection a)
    (hq : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ q) (hu : (rotationFrames P).IsTransportFamily
      (fun _ => formPotential (B + ofForm g ho hA P a)) q α β W u) (hr : IsRotationFamily q α β W u)
    (hp : p ∈ Ioo α β ×ˢ W) : (quaternionBundle g ho hA hB).IsFormAt a (fun t => q (t, p.2))
      (fun t => (transportTurn g ho hA q u (t, p.2)).symm) p.1 0 := by
  refine QuaternionBundle.isFormAt_zero_iff.2 fun f hf => ?_
  obtain ⟨ht, hy⟩ := hp
  set k := (frameCover (I := I) g ho hA).toMetricFrame.index (q p)
  have hk : q p ∈ A.chart k.1 '' A.domain k.1 :=
    (frameCover (I := I) g ho hA).toMetricFrame.mem_source_index (q p)
  have hC := isConnection_add hB (isOneForm_ofForm g ho hA hB ha.1)
  set γ : ℝ → Coord n := fun t => inv A k.1 (q (t, p.2))
  have hl : ContDiff ℝ ∞ fun t : ℝ => (t, p.2) := contDiff_id.prodMk contDiff_const
  have hγ : ContDiffAt ℝ ∞ γ p.1 := ContDiffAt.comp (g := fun r => inv A k.1 (q r))
    (f := fun t : ℝ => (t, p.2)) p.1 (contDiffAt_inv_comp hA hq hk) hl.contDiffAt
  have hev := (hl.continuous.continuousAt (x := p.1)).eventually
    (eventually_inv_comp (P := P) hq hk)
  have hR := (hu.1 p.2 hy).1.hasDerivAt ht (hγ.of_le (by simp)) hev
  rw [formPotential_lift hA hq _ (hev.mono fun t h => ⟨h.1.1, h.2⟩)] at hR
  have hev' : ∀ᶠ t in 𝓝 p.1, t ∈ Ioo α β ∧ q (t, p.2) ∈ A.chart k.1 '' A.domain k.1 := by
    filter_upwards [hev, Ioo_mem_nhds ht.1 ht.2] with t h1 h2
    exact ⟨h2, _, h1.1.1, h1.2⟩
  have h1 := hasDerivAt_quaternionTurn_symm (star_formValue hC.2.2.1 k.1 (q p) (velocity I q p))
    hR (hasDerivAt_comp_velocity hq hf) (hev'.mono fun t h => hr p.2 hy t (Ioo_subset_Icc_self h.1)
      k.1 _ (inv_spec h.2).1 (inv_spec h.2).2)
  refine (h1.congr_of_eventuallyEq (hev'.mono fun t h => ?_)).congr_deriv ?_
  · rw [LinearIsometryEquiv.symm_symm, transportTurn_apply g ho hA hu hr (p := (t, p.2))
      ⟨Ioo_subset_Icc_self h.1, hy⟩ h.2, ← turn_eq_chartTurn g ho hA hB h.2]
    rfl
  · rw [LinearIsometryEquiv.symm_symm, transportTurn_apply g ho hA hu hr
      ⟨Ioo_subset_Icc_self ht, hy⟩ hk, ← turn_eq_chartTurn g ho hA hB hk]
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Y) (fun t : ℝ => (t, p.2)) p.1
        (ContinuousLinearMap.inl ℝ ℝ Y) :=
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).hasMFDerivAt
    have h3 : mfderiv 𝓘(ℝ, ℝ) I (fun t => q (t, p.2)) p.1 (1 : ℝ) = velocity I q p :=
      DFunLike.congr_fun (((hq p).mdifferentiableAt (by simp)).hasMFDerivAt.comp p.1 h2).mfderiv
        (1 : ℝ)
    rw [QuaternionBundle.covAlong, h3]
    exact congrArg _ ((congrArg (· + imAction _ _) (mfderiv_read_eq g ho hA hB ha.2 hk hf _)).trans
      (sub_add_cancel _ _))

omit [LindelofSpace M] in
/-- Transports in a lift along a curve in a piece are continuous. -/
private theorem continuousOn_transport (hA : ∀ i, Convex ℝ (A.domain i)) {R : Set M}
    {L : SpinLift P R} {C : FrameOneForm A} {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    {v : ℝ → L.pieces → Coord n → ℍ[ℝ]}
    (hv : (spinFrames L).IsTransport (spinPotential L C) c 0 (2 * Real.pi) v) (p : L.pieces) :
    ContinuousOn (fun t => v t p (inv A p.1.1 (c t)))
      (Icc 0 (2 * Real.pi) ∩ c ⁻¹' (A.chart p.1.1 '' p.1.2)) := fun t ht => by
  obtain ⟨hpo, hpr⟩ := L.isOpen_piece _ p.2
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((A.isOpen_image p.1.1 _ hpo fun x hx => (hpr x hx).1.1).preimage hc.continuous).mem_nhds ht.2)
  have hs (s) (hs : s ∈ Icc (max 0 (t - ε)) (min (2 * Real.pi) (t + ε))) :
      c s ∈ A.chart p.1.1 '' p.1.2 := hball (by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [(le_max_right _ _).trans hs.1, hs.2.trans (min_le_right _ _)])
  refine ((hv.2 (max 0 (t - ε)) (min (2 * Real.pi) (t + ε)) p _ (le_max_left _ _) (min_le_left _ _)
    (fun s h => ?_) fun s h => inv_mem_piece hA (hs s h)).1 t ⟨?_, ?_⟩).mono_of_mem_nhdsWithin ?_
  · have hi : c s ∈ A.chart p.1.1 '' A.domain p.1.1 :=
      image_mono (fun x hx => (hpr x hx).1.1) (hs s h)
    exact ((((wholeSection (I := I) (hA p.1.1)).contMDiffOn_toFun.contMDiffAt
      ((wholeSection (hA p.1.1)).isOpen_baseSet.mem_nhds hi)).comp s (hc s)).contDiffAt.of_le
        (by simp)).contDiffWithinAt
  · exact max_le ht.1.1 (by linarith)
  · exact le_min ht.1.2 (by linarith)
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds t hε)] with s hs1 hs2
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs2
    exact ⟨max_le hs1.1.1 (by linarith), le_min hs1.1.2 (by linarith)⟩

variable {U w : Set M} (D : CylinderDatum A U w) (L : SpinLift P (U \ (∅ ∪ w)))

/-- **The value of a cylinder function** in parallel frames along its loops. -/
theorem exists_value_eq_quaternionFunction (hl : 0 < D.l)
    (ha : (quaternionBundle g ho hA hB).IsConnection a) {y : Plane} (hy : ‖y‖ < 1) :
    ∃ V m, (unitFrames L g ho hA hB).IsHolonomy a (fun k t => D.q k t y) {k | D.marked k = true} V
      m ∧ D.value L (B + ofForm g ho hA P a) y = quaternionFunction D m := by
  have hC := isConnection_add hB (isOneForm_ofForm g ho hA hB ha.1)
  have hπ := Real.two_pi_pos
  obtain ⟨h⟩ := exists_holonomyFamily (D := D) (L := L) (Z := ℝ)
    (Bf := fun _ => B + ofForm g ho hA P a) (fun _ => hC)
      (fun i μ => (hC.1 i μ).comp contDiffOn_snd fun r hr => hr.2) 0 hy hl
  have hy' := h.mem_dom
  have hm (k) : ∃ m, LiftsRotation m (h.rot k (0, y)) ∧
      (D.marked k = true → m = h.spin k (0, y)) := by
    obtain ⟨m, O, -, hyO, -, hm⟩ := exists_monodromy h k hC
    exact ⟨m y, (hm y hyO).2⟩
  choose m hm hm' using hm
  set V : Fin D.l → ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := fun k t => (transportTurn g ho hA
    (fun p : ℝ × Plane => D.q k p.1 p.2) (fun y => h.transport k (0, y)) (t, y)).symm with hV
  have h1 (k : Fin D.l) (t : ℝ) (ht : t ∈ Icc 0 (2 * Real.pi)) :
      (quaternionBundle g ho hA hB).IsFormAt a (fun t => D.q k t y) (V k) t 0 :=
    isFormAt_transportTurn g ho hA hB ha (D.contMDiff_q k) (isTransportFamily_slice h k)
      (isRotationFamily_slice h k hC) (p := (t, y))
        ⟨⟨h.a_neg.trans_le ht.1, ht.2.trans_lt h.lt_b⟩, hy'⟩
  have h2 (k : Fin D.l) (t : ℝ) : (V k t).symm = (loopGauge h k g ho hA hC).turn (t, y) := rfl
  have h3 (k : Fin D.l) (t : ℝ) (u v : ℍ[ℝ]) : V k t (u * v) = V k t u * V k t v := by
    refine (V k t).symm.injective ?_
    rw [h2, LoopGauge.turn_mul, ← h2]
    simp
  have h4 (j k : Fin D.l) : V j 0 = V k 0 := by
    have h5 := loopGauge_turn_eq h k g ho hA hC hy' (j := j) (η := 0)
      (fun t ht => ⟨by linarith [h.a_neg, ht.1], by linarith [h.lt_b, ht.2]⟩) (fun t ht => by
        rw [show t = 0 by linarith [ht.1, ht.2], ← h.chart_base _ hy' j, h.chart_base _ hy' k])
          (t := 0) (by simp)
    rw [← h2, ← h2] at h5
    exact LinearIsometryEquiv.symm_bijective.injective h5
  have h5 (k : Fin D.l) (u : ℍ[ℝ]) : V k (2 * Real.pi) u = V k 0 (m k * u * star (m k)) := by
    have h6 := loopGauge_turn_add h k g ho hA hC hy' (t := 0)
      ⟨h.a_neg.le, by linarith [h.lt_b]⟩ (hm k) (V k 0 (m k * u * star (m k)))
    have h7 := (unit_mul_star (hm k).1).2
    rw [← h2, ← h2, LinearIsometryEquiv.symm_apply_apply, zero_add] at h6
    simp only [mul_assoc, h7, mul_one] at h6
    rw [← mul_assoc (star (m k)), h7, one_mul] at h6
    rw [mul_assoc]
    exact ((LinearIsometryEquiv.symm_apply_eq _).1 h6).symm
  refine ⟨V, m, ⟨fun k => contMDiff_loop D k y, fun k => loop_closed D k y, fun j k =>
    (h.chart_base _ hy' j).symm.trans (h.chart_base _ hy' k), fun k t => h1 k t, h3, h4,
      fun k => (hm k).1, h5, fun {k} hk => ?_⟩, ?_⟩
  · obtain ⟨hp, hbp⟩ := h.piece_mem _ hy' ⟨k, hk⟩
    obtain ⟨v, hv, hv0, hv1⟩ := (isSpinHolonomy_iff hp).1 ((h.isSpin k _ hy').1 hk)
    have hc := contMDiff_loop D k y
    have hu := ((h.isFamily k).1 _ hy').1.mono h.a_neg.le h.lt_b.le
    have h6 {q : L.pieces} {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi))
        (hq : D.q k t y ∈ A.chart q.1.1 '' q.1.2) := liftsRotation_transport L hC hc
      (fun r _ => marked_mem D hk (h.norm_lt _ hy').le r) hu hv hbp (h.chart_base _ hy' k)
        (h.transport_base k _ hy') hv0 ht (inv_mem_piece hA hq).1 (inv_mem_piece hA hq).2
    refine ⟨fun q t => v t q (inv A q.1.1 (D.q k t y)), ⟨continuousOn_transport hA hc hv,
      fun {q t} ht hq => (h6 ht hq).1, fun {q r t} ht hq hr => ?_, fun {q t} u ht hq => ?_⟩,
        fun q hq => ?_⟩
    · exact (hv.1 t ht q r _ (inv_mem_piece hA hq).1 _ (inv_mem_piece hA hr).1
        (inv_mem_piece hA hq).2 (inv_mem_piece hA hr).2).symm
    · have ht' : t ∈ Icc h.a h.b := ⟨h.a_neg.le.trans ht.1, ht.2.trans h.lt_b.le⟩
      have hq' : D.q k t y ∈ A.chart q.1.1 '' A.domain q.1.1 :=
        image_mono (fun _ hz => ((L.isOpen_piece _ q.2).2 _ hz).1.1) hq
      have h7 := transportTurn_apply g ho hA (isTransportFamily_slice h k)
        (isRotationFamily_slice h k hC) (p := (t, y)) ⟨ht', hy'⟩ hq' (V k t u)
      have h8 := (V k t).symm_apply_apply u
      rw [hV, LinearIsometryEquiv.symm_symm, ← hV, h7, LinearIsometryEquiv.symm_apply_eq] at h8
      exact h8.trans (quaternionTurn_of_lifts (isRotation_of_lifts (h6 ht hq)) (h6 ht hq) u)
    · have h7 : D.q k (2 * Real.pi) y = D.q k 0 y := loop_closed D k y
      have h8 := hv.1 _ ⟨hπ.le, le_rfl⟩ ⟨_, hp⟩ q _ hbp _ (inv_mem_piece hA hq).1
        ((h.chart_base _ hy' k).trans h7.symm) ((inv_mem_piece hA hq).2.trans h7.symm)
      have h9 := hv.1 _ ⟨le_rfl, hπ.le⟩ ⟨_, hp⟩ q _ hbp _ (inv_mem_piece hA hq).1
        (h.chart_base _ hy' k) (inv_mem_piece hA hq).2
      beta_reduce
      rw [h7, h8, h9, hv0, hv1, mul_one, hm' k hk]
  · refine (h.value_eq (fun _ => hC) hy').trans (congrArg D.h (Prod.ext (funext fun k => ?_)
      (funext fun k => eq_of_lifts (hm k) (liftsRotation_conjTurn (hm k).1))))
    dsimp only
    split_ifs with hk
    · exact (hm' k hk).symm
    · exact (h.isSpin k _ hy').2 (by simpa using hk)

end FurtherProofs.InstantonKnot.Official
