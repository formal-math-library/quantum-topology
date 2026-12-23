/-
The loops of a cylinder datum as a system of loops with parallel gauges.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameFieldWide
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameLift
import Canon.Lemmas.GaugeAnalysis.WebCarriedWeight
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.LoopHolonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TimeBump

/-!
# The loops of a cylinder datum

Near each parameter inside the disc the transports of the reference connection around the loops of a
cylinder datum, from one frame over their common start, are parallel gauges.  With them the loops
form a system of loops, and the function of the datum is a function of its holonomies.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.quaternionFunction`: the function of unit quaternions.
* `FurtherProofs.InstantonKnot.Official.loopSystem`: the loops over a ball of parameters.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_loopSystem`: the system of loops.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

attribute [local instance] starModule_quaternion_real

/-- Smooth rotations have smooth quaternions over them near each point. -/
theorem exists_contDiffOn_lifts {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Y → End3} {O : Set Y} (hO : IsOpen O) (hR : ContDiffOn ℝ ∞ R O)
    (hrot : ∀ y ∈ O, IsRotation (R y)) {y₀ : Y} (hy₀ : y₀ ∈ O) :
    ∃ (m : Y → ℍ[ℝ]) (O' : Set Y), IsOpen O' ∧ y₀ ∈ O' ∧ ContDiffOn ℝ ∞ m O' ∧
      ∀ y ∈ O', LiftsRotation (m y) (R y) := by
  obtain ⟨q₀, hq₀⟩ := exists_lifts (hrot y₀ hy₀)
  set O' := O ∩ R ⁻¹' Metric.ball (R y₀) 1
  have hO' : IsOpen O' := hR.continuousOn.isOpen_inter_preimage hO Metric.isOpen_ball
  have hl : ∀ y ∈ O', LiftsRotation (liftNear q₀ (R y₀) (R y)) (R y) := fun y hy =>
    liftsRotation_liftNear hq₀ (exists_lifts (hrot y hy.1)).choose_spec (by
      simpa [dist_eq_norm] using hy.2)
  refine ⟨fun y => liftNear q₀ (R y₀) (R y), O', hO', ⟨hy₀, Metric.mem_ball_self one_pos⟩,
    fun y hy => ?_, hl⟩
  have hc := continuousOn_liftNear hq₀ (hR.continuousOn.mono inter_subset_left)
    (fun y hy => exists_lifts (hrot y hy.1)) fun y (hy : y ∈ O') => by
      simpa [dist_eq_norm] using hy.2
  exact (contDiffAt_of_liftsRotation (hc.continuousAt (hO'.mem_nhds hy))
    (hR.contDiffAt (hO.mem_nhds hy.1)) (eventually_of_mem (hO'.mem_nhds hy) hl)).contDiffWithinAt

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)} {U w : Set M}
  {P : BifoldBundle A} {B : FrameOneForm A} {D : CylinderDatum A U w} {L : SpinLift P (U \ (∅ ∪ w))}
  {y₀ : Plane} (h : HolonomyFamily D L (fun _ : ℝ => B) 0 y₀) (k : Fin D.l) {y : Plane}

/-- The transports around a loop as a family with parameters in the plane. -/
theorem isTransportFamily_slice :
    (rotationFrames P).IsTransportFamily (fun _ => formPotential B)
      (fun p : ℝ × Plane => D.q k p.1 p.2) h.a h.b {y | ((0 : ℝ), y) ∈ h.dom}
        fun y => h.transport k (0, y) := by
  refine ⟨fun y hy => (h.isFamily k).1 (0, y) hy, fun i γ t y ht hy hγ hl => ?_⟩
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × (ℝ × Plane) => (p.1, p.2.2)) (t, (0, y)) := by fun_prop
  have h2 := (h.isFamily k).2 i (fun p => γ (p.1, p.2.2)) t (0, y) ht hy
    (ContDiffAt.comp (g := γ) (t, ((0 : ℝ), y)) hγ h1) (h1.continuousAt.eventually hl)
  exact ContDiffAt.comp (t, y) (f := fun p : ℝ × Plane => (p.1, ((0 : ℝ), p.2))) h2 (by fun_prop)

/-- The transports are rotations. -/
theorem isRotationFamily_slice (hB : P.IsConnection B) :
    IsRotationFamily (A := A) (fun p : ℝ × Plane => D.q k p.1 p.2) h.a h.b
      {y | ((0 : ℝ), y) ∈ h.dom} fun y => h.transport k (0, y) := by
  intro y hy t ht i x hx hix
  have h1 := (h.isFamily k).1 (0, y) hy
  refine isRotation_of_isTransport hB (contMDiff_loop D k y) h1.2 h1.1
    ⟨h.a_neg.le, (Real.two_pi_pos.trans h.lt_b).le⟩ ht (h.regular_base (0, y) hy)
      ⟨hx, isFree_of_mem_domain hx⟩ (h.chart_base (0, y) hy k) hix ?_
  rw [h.transport_base k (0, y) hy]
  exact ⟨by simp, det_one_end⟩

/-- The transports after a period. -/
theorem transport_add_two_pi (hB : P.IsConnection B) (hy : ((0 : ℝ), y) ∈ h.dom) {t : ℝ}
    (ht : t ∈ Icc h.a (h.b - 2 * Real.pi)) {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x)
    (hix : A.chart i x = D.q k t y) :
    h.transport k (0, y) (t + 2 * Real.pi) i x = h.transport k (0, y) t i x * h.rot k (0, y) := by
  have h1 := (h.isFamily k).1 (0, y) hy
  have h2 := h1.1.comp_add (D.periodic_q k y)
  have h3 := h.transport_base k (0, y) hy
  have h2π := Real.two_pi_pos
  rw [(h1.1.mono le_rfl (by linarith)).eq_mul (h2.mono (by linarith) le_rfl)
    (isPotential_formPotential hB) (contMDiff_loop D k y)
    (fun s hs => h1.2 s ⟨hs.1, by linarith [hs.2]⟩) (t₀ := 0)
    ⟨h.a_neg.le, by linarith [h.lt_b]⟩ ht (h.regular_base (0, y) hy) hx (h.chart_base (0, y) hy k)
    hix (by rw [h3, star_one, one_mul]), h3, star_one, one_mul, zero_add]
  rfl

/-- Transports along loops which agree near the time zero agree there. -/
theorem transport_eq_transport (hB : P.IsConnection B) (hy : ((0 : ℝ), y) ∈ h.dom) {j : Fin D.l}
    {η : ℝ} (hη : Icc (-η) η ⊆ Icc h.a h.b) (he : ∀ t ∈ Icc (-η) η, D.q j t y = D.q k t y) {t : ℝ}
    (ht : t ∈ Icc (-η) η) {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x)
    (hix : A.chart i x = D.q k t y) :
    h.transport j (0, y) t i x = h.transport k (0, y) t i x := by
  have h1 := (h.isFamily j).1 (0, y) hy
  have h2 := (h.isFamily k).1 (0, y) hy
  have h3 := h.transport_base j (0, y) hy
  have h4 := h.transport_base k (0, y) hy
  have hη₀ : 0 ≤ η := by linarith [ht.1, ht.2]
  have hη' := hη ⟨neg_le_self hη₀, le_rfl⟩
  have hη'' := hη ⟨le_rfl, neg_le_self hη₀⟩
  rw [(h2.1.mono hη''.1 hη'.2).eq_mul
    ((h1.1.mono hη''.1 hη'.2).congr_curve fun s hs => (he s hs).symm)
    (isPotential_formPotential hB) (contMDiff_loop D k y) (fun s hs => h2.2 s (hη hs)) (t₀ := 0)
    ⟨by linarith, hη₀⟩ ht (h.regular_base (0, y) hy) hx (h.chart_base (0, y) hy k) hix
    (by rw [h4, star_one, one_mul]), h3, h4, star_one, one_mul, mul_one]

/-- The holonomies of the reference connection have smooth quaternions over them, those in the lift
for the marked loops. -/
theorem exists_monodromy (hB : P.IsConnection B) : ∃ (m : Plane → ℍ[ℝ]) (O : Set Plane), IsOpen O ∧
    y₀ ∈ O ∧ ContDiffOn ℝ ∞ m O ∧ ∀ y ∈ O, ((0 : ℝ), y) ∈ h.dom ∧
      LiftsRotation (m y) (h.rot k (0, y)) ∧ (D.marked k = true → m y = h.spin k (0, y)) := by
  have hl : ContDiff ℝ ∞ fun y : Plane => ((0 : ℝ), y) := contDiff_const.prodMk contDiff_id
  have hO : IsOpen {y : Plane | ((0 : ℝ), y) ∈ h.dom} := h.isOpen_dom.preimage hl.continuous
  by_cases hk : D.marked k = true
  · exact ⟨fun y => h.spin k (0, y), _, hO, h.mem_dom,
      (h.contDiffOn_spin k).comp hl.contDiffOn fun y hy => hy, fun y hy =>
        ⟨hy, h.liftsRotation_pair (fun _ => hB) hk hy, fun _ => rfl⟩⟩
  · obtain ⟨m, O, hO', hy₀, hm, hl'⟩ := exists_contDiffOn_lifts hO
      ((h.contDiffOn_rot k).comp hl.contDiffOn fun y hy => hy) (fun y hy =>
        isRotationFamily_slice h k hB y hy (2 * Real.pi)
          ⟨(h.a_neg.trans Real.two_pi_pos).le, h.lt_b.le⟩ _ _ (h.regular_base _ hy).1
            ((h.chart_base _ hy k).trans (loop_closed D k y).symm)) h.mem_dom
    exact ⟨m, _, hO'.inter hO, ⟨hy₀, h.mem_dom⟩, hm.mono inter_subset_left, fun y hy =>
      ⟨hy.2, hl' y hy.1, fun h' => absurd h' hk⟩⟩

/-- The function of a cylinder datum as a function of unit quaternions: for an unmarked loop the
rotation under the quaternion counts. -/
def quaternionFunction (D : CylinderDatum A U w) (x : Fin D.l → ℍ[ℝ]) : ℝ :=
  D.h (fun k => if D.marked k = true then x k else 1, fun k => conjTurn (x k))

omit [IsManifold I ∞ M] in
/-- The function does not change when all quaternions are conjugated by one. -/
theorem quaternionFunction_conj (D : CylinderDatum A U w) (x : Fin D.l → ℍ[ℝ]) {u : ℍ[ℝ]}
    (hu : ‖u‖ = 1) : quaternionFunction D (fun k => u * x k * star u) = quaternionFunction D x := by
  have hl := liftsRotation_conjTurn hu
  have h1 (q : ℍ[ℝ]) (v : EuclideanSpace ℝ (Fin 3)) :
      imQuaternion (conjTurn q v) = q * imQuaternion v * star q := by
    rw [conjTurn_apply, imQuaternion_vecPart (re_conj q v)]
  have h2 (k : Fin D.l) :
      conjTurn (u * x k * star u) = conjTurn u * conjTurn (x k) * star (conjTurn u) :=
    ContinuousLinearMap.ext fun v => imQuaternion_injective (by
      rw [h1, show (conjTurn u * conjTurn (x k) * star (conjTurn u)) v =
        conjTurn u (conjTurn (x k) (star (conjTurn u) v)) from rfl, h1, h1, (lifts_star hl).1.2]
      simp only [star_mul, star_star, mul_assoc])
  refine Eq.trans (congrArg D.h (Prod.ext (funext fun k => ?_) (funext h2)))
    (D.invariant_h u _ hl _ _)
  dsimp only
  split_ifs
  · rfl
  · rw [mul_one, (unit_mul_star hu).1]

variable [FiniteDimensional ℝ E] [LindelofSpace M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i))

/-- The gauges from the transports around a loop. -/
def loopGauge (hB : P.IsConnection B) : LoopGauge (quaternionBundle g ho hA hB)
    (fun p : ℝ × Plane => D.q k p.1 p.2) (Ioo h.a h.b ×ˢ {y | ((0 : ℝ), y) ∈ h.dom}) :=
  transportGauge g ho hA hB (D.contMDiff_q k) (isTransportFamily_slice h k)
    (isRotationFamily_slice h k hB)

/-- The gauges after a period. -/
theorem loopGauge_turn_add (hB : P.IsConnection B) (hy : ((0 : ℝ), y) ∈ h.dom) {t : ℝ}
    (ht : t ∈ Icc h.a (h.b - 2 * Real.pi)) {m : ℍ[ℝ]} (hm : LiftsRotation m (h.rot k (0, y)))
    (v : ℍ[ℝ]) : (loopGauge h k g ho hA hB).turn (t + 2 * Real.pi, y) v =
      star m * (loopGauge h k g ho hA hB).turn (t, y) v * m := by
  have hb := inv_spec (mem_baseChart (I := I) g ho hA (D.q k t y))
  set i := baseChart (I := I) g ho hA (D.q k t y) with hi
  set x := inv A i (D.q k t y) with hx
  have h1 : (loopGauge h k g ho hA hB).turn (t + 2 * Real.pi, y) =
      (quaternionTurn (h.transport k (0, y) (t + 2 * Real.pi) i x)).symm := by
    rw [hx, hi, ← show D.q k (t + 2 * Real.pi) y = D.q k t y from D.periodic_q k y t]
    rfl
  have hR := isRotationFamily_slice h k hB y hy t ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩ i x
    hb.1 hb.2
  have hS := isRotation_of_lifts hm
  have hu := unit_mul_star hm.1
  rw [h1, transport_add_two_pi h k hB hy ht ⟨hb.1, isFree_of_mem_domain hb.1⟩ hb.2,
    LinearIsometryEquiv.symm_apply_eq, quaternionTurn_mul_apply hR hS,
    quaternionTurn_of_lifts hS hm, show (loopGauge h k g ho hA hB).turn (t, y) =
      (quaternionTurn (h.transport k (0, y) t i x)).symm from rfl]
  have h2 (w : ℍ[ℝ]) : m * (star m * w * m) * star m = w := by
    simp only [mul_assoc, hu.1, mul_one]
    rw [← mul_assoc, hu.1, one_mul]
  rw [h2, LinearIsometryEquiv.apply_symm_apply]

/-- The gauges along loops which agree near the time zero agree there. -/
theorem loopGauge_turn_eq (hB : P.IsConnection B) (hy : ((0 : ℝ), y) ∈ h.dom) {j : Fin D.l}
    {η : ℝ} (hη : Icc (-η) η ⊆ Icc h.a h.b) (he : ∀ t ∈ Icc (-η) η, D.q j t y = D.q k t y) {t : ℝ}
    (ht : t ∈ Icc (-η) η) :
    (loopGauge h j g ho hA hB).turn (t, y) = (loopGauge h k g ho hA hB).turn (t, y) := by
  have hb := inv_spec (mem_baseChart (I := I) g ho hA (D.q k t y))
  have h1 : (loopGauge h j g ho hA hB).turn (t, y) =
      (quaternionTurn (h.transport j (0, y) t (baseChart (I := I) g ho hA (D.q k t y))
        (inv A (baseChart (I := I) g ho hA (D.q k t y)) (D.q k t y)))).symm := by
    rw [← he t ht]
    rfl
  rw [h1, transport_eq_transport h k hB hy hη he ht ⟨hb.1, isFree_of_mem_domain hb.1⟩ hb.2]
  rfl

/-- **The value of a cylinder datum** is the function of quaternions at the holonomies, those of the
reference connection times the paths that solve the equation of the one-form. -/
theorem value_eq_quaternionFunction (hB : P.IsConnection B) {c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hc : (quaternionBundle g ho hA hB).IsConnection c) (hy : ((0 : ℝ), y) ∈ h.dom)
    {ρ : Fin D.l → ℝ → ℍ[ℝ]} (hρ : ∀ k, ∀ t ∈ Icc 0 (2 * Real.pi),
      HasDerivAt (ρ k) (-((loopGauge h k g ho hA hB).along c (t, y) * ρ k t)) t)
    (hρ₀ : ∀ k, ρ k 0 = 1) (hρ₁ : ∀ k, ‖ρ k (2 * Real.pi)‖ = 1) {m : Fin D.l → ℍ[ℝ]}
    (hm : ∀ k, LiftsRotation (m k) (h.rot k (0, y)) ∧
      (D.marked k = true → m k = h.spin k (0, y))) :
    D.value L (B + ofForm g ho hA P c) y =
      quaternionFunction D fun k => m k * ρ k (2 * Real.pi) := by
  have hone : conjTurn 1 = 1 := eq_of_lifts (liftsRotation_conjTurn norm_one) liftsRotation_one
  refine value_eq_of_isValue D L (isConnection_add hB (isOneForm_ofForm g ho hA hB hc.1))
    (h.norm_lt _ hy).le ⟨h.piece, h.base y, _, _, h.regular_base _ hy, h.piece_mem _ hy, fun k =>
      ⟨h.chart_base _ hy k, isHolonomy_iff.2 ⟨_, isTransport_mul_conjTurn g ho hA hB
        (D.contMDiff_q k) (isTransportFamily_slice h k) (isRotationFamily_slice h k hB) c hc.2
          h.a_neg h.lt_b hy (hρ k), ?_, ?_⟩, fun hk => ?_, fun hk => by simp [hk]⟩, rfl⟩
  · rw [h.transport_base k _ hy, hρ₀, hone, one_mul]
  · exact eq_of_lifts (lifts_mul (hm k).1 (liftsRotation_conjTurn (hρ₁ k)))
      (liftsRotation_conjTurn (by rw [norm_mul, (hm k).1.1, hρ₁, one_mul]))
  · obtain ⟨hp, hbp⟩ := h.piece_mem _ hy ⟨k, hk⟩
    obtain ⟨v, hv, hv0, hv1⟩ := (isSpinHolonomy_iff hp).1 ((h.isSpin k _ hy).1 hk)
    refine (isSpinHolonomy_iff hp).2 ⟨_, isTransport_mul_quaternion g ho hA hB (D.contMDiff_q k)
      (isTransportFamily_slice h k) (isRotationFamily_slice h k hB) c hc.2 h.a_neg h.lt_b hy
        (hρ k) L hv fun t ht o x hx hox => liftsRotation_transport L hB (contMDiff_loop D k y)
          (fun r _ => marked_mem D hk (h.norm_lt _ hy).le r)
          (((h.isFamily k).1 _ hy).1.mono h.a_neg.le h.lt_b.le) hv hbp (h.chart_base _ hy k)
          (h.transport_base k _ hy) hv0 ht hx hox, ?_, ?_⟩
    · rw [hv0, hρ₀, one_mul]
    · rw [hv1, if_pos hk, ← (hm k).2 hk]

omit [FiniteDimensional ℝ E] [LindelofSpace M] in
/-- The parameters in the inner ball. -/
theorem ball_subset_tsupport (χ : ContDiffBump y₀) : Metric.ball y₀ χ.rIn ⊆ tsupport χ :=
  fun _ hy => χ.tsupport_eq.superset (Metric.ball_subset_closedBall
    (Metric.ball_subset_ball χ.rIn_lt_rOut.le hy))

/-- The system of loops over the parameters in a ball. -/
def loopSystem (hB : P.IsConnection B) (ha : h.a = -(2 * Real.pi)) (hb : h.b = 6 * Real.pi)
    (χ : ContDiffBump y₀) (hχ : ∀ y ∈ tsupport χ, ((0 : ℝ), y) ∈ h.dom) {m : Fin D.l → Plane → ℍ[ℝ]}
    (hms : ∀ k, ∀ y ∈ tsupport χ, ContDiffAt ℝ ∞ (m k) y)
    (hm : ∀ k, ∀ y ∈ tsupport χ, LiftsRotation (m k y) (h.rot k (0, y))) {η : ℝ} (hη : 0 < η)
    (hloop : ∀ j k t y, |t| ≤ η → ‖y‖ ≤ 1 → D.q j t y = D.q k t y) :
    LoopSystem (quaternionBundle g ho hA hB) (Fin D.l) where
  loop k p := D.q k p.1 p.2
  contMDiff_loop := D.contMDiff_q
  injective_mfderiv k p hp := D.immersion_q k p.1 p.2 hp
  loop_add k t y := D.periodic_q k y t
  domain := Ioo h.a h.b ×ˢ {y | ((0 : ℝ), y) ∈ h.dom}
  isOpen_domain := isOpen_Ioo.prod (h.isOpen_dom.preimage (by fun_prop))
  gauge k := loopGauge h k g ho hA hB
  core := Metric.ball y₀ χ.rIn
  norm_lt {y} hy := h.norm_lt (0, y) (hχ y (ball_subset_tsupport χ hy))
  width := min η Real.pi
  width_pos := lt_min hη Real.pi_pos
  width_le := min_le_right _ _
  bump p := timeBump p.1 * χ p.2
  contDiff_bump := (timeBump.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
  hasCompactSupport_bump := (timeBump.hasCompactSupport.prod χ.hasCompactSupport).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_mul_subset _ _)
  tsupport_bump p hp := by
    have h1 := tsupport_mul_subset _ _ hp
    refine ⟨?_, hχ _ h1.2⟩
    rw [ha, hb]
    exact tsupport_timeBump h1.1
  bump_eq_one {t y} ht hy := by
    have h1 := min_le_right η Real.pi
    have h2 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    show timeBump t * χ y = 1
    rw [h2, mul_one]
    exact timeBump_eq_one ⟨by linarith [ht.1], by linarith [ht.2]⟩
  monodromy k y := χ y • m k y
  contDiff_monodromy k := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport χ
    · exact χ.contDiff.contDiffAt.smul (hms k y hy)
    · exact (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq
        ((notMem_tsupport_iff_eventuallyEq.1 hy).mono fun z hz => by simp [hz])
  hasCompactSupport_monodromy k := χ.hasCompactSupport.smul_right
  norm_monodromy k {y} hy := by
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul,
      (hm k y (ball_subset_tsupport χ hy)).1]
  turn_add k {t y} v ht hy := by
    have h1 := min_le_right η Real.pi
    have h2 := ball_subset_tsupport χ hy
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]
    exact loopGauge_turn_add h k g ho hA hB (hχ y h2)
      ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩ (hm k y h2) v
  loop_eq j k {t y} ht hy := hloop j k t y (abs_le.2 ⟨by linarith [ht.1, min_le_left η Real.pi],
    ht.2.trans (min_le_left _ _)⟩) (h.norm_lt (0, y) (hχ y (ball_subset_tsupport χ hy))).le
  turn_eq j k {t y} ht hy := by
    have h1 := hχ y (ball_subset_tsupport χ hy)
    have h2 := min_le_right η Real.pi
    refine loopGauge_turn_eq h k g ho hA hB h1 (η := min η Real.pi) (fun s hs =>
      ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩) (fun s hs => ?_) ht
    exact hloop j k s y (abs_le.2 ⟨by linarith [hs.1, min_le_left η Real.pi],
      hs.2.trans (min_le_left _ _)⟩) (h.norm_lt (0, y) h1).le

omit [LindelofSpace M] in
/-- A one-form along the loops of a system is smooth. -/
theorem contDiff_loopForm {T : MetricFrame I M n} {F : QuaternionBundle T} {ι : Type}
    (S : LoopSystem F ι) (j : ι) {c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hc : F.forms.IsSmooth c) :
    ContDiff ℝ ∞ (S.form j c) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p ∈ tsupport S.bump
  · have h1 := (S.gauge j).contDiffOn_along (Z := ℝ) (U := univ) (S.contMDiff_loop j)
      (a := fun _ => c) fun k => (hc k).comp contMDiff_snd.contMDiffOn fun z hz => hz.2
    exact S.contDiff_bump.contDiffAt.smul (((h1.comp (contDiff_const (c := (0 : ℝ)).prodMk
      contDiff_id).contDiffOn fun z hz => ⟨trivial, hz⟩).contDiffAt
        (S.isOpen_domain.mem_nhds (S.tsupport_bump hp))))
  · exact (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.1 hp).mono fun z hz => by simp [LoopSystem.form, hz])

/-- **The loops of a cylinder datum**, with gauges parallel for the reference connection. -/
theorem exists_loopSystem (hB : P.IsConnection B) (D : CylinderDatum A U w)
    (L : SpinLift P (U \ (∅ ∪ w))) (hl : 0 < D.l) {y₀ : Plane} (hy₀ : ‖y₀‖ < 1) :
    ∃ S : LoopSystem (quaternionBundle g ho hA hB) (Fin D.l), S.core ∈ 𝓝 y₀ ∧
      (∀ k p, S.loop k p = D.q k p.1 p.2) ∧
        ∀ a, (quaternionBundle g ho hA hB).IsConnection a → ∀ y ∈ S.core,
          D.value L (B + ofForm g ho hA P a) y = quaternionFunction D (S.holonomy a y) := by
  have hπ := Real.pi_pos
  obtain ⟨h, ha, hb⟩ := exists_holonomyFamily_Icc (D := D) (L := L) (Z := ℝ) (Bf := fun _ => B)
    (fun _ => hB) (fun i μ => (hB.1 i μ).comp contDiffOn_snd fun r hr => hr.2) 0 hy₀ hl
    (a₁ := -(2 * Real.pi)) (b₁ := 6 * Real.pi) (by linarith) (by linarith)
  choose m O hO hyO hmO hm using fun k => exists_monodromy h k hB
  obtain ⟨η, hη, hloop⟩ := exists_near_base D
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_iInter_of_finite hO).mem_nhds (mem_iInter.2 hyO))
  let χ : ContDiffBump y₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hW : ∀ k, ∀ y ∈ tsupport χ, y ∈ O k := fun k y hy =>
    mem_iInter.1 (hball (χ.tsupport_eq.subset hy)) k
  have hχ : ∀ y ∈ tsupport χ, ((0 : ℝ), y) ∈ h.dom := fun y hy =>
    (hm ⟨0, hl⟩ y (hW _ y hy)).1
  let S := loopSystem h g ho hA hB ha hb χ hχ (fun k y hy => (hmO k).contDiffAt
    ((hO k).mem_nhds (hW k y hy))) (fun k y hy => (hm k y (hW k y hy)).2.1) hη hloop
  refine ⟨S, Metric.ball_mem_nhds y₀ (half_pos hε), fun k p => rfl, fun c hc y hy => ?_⟩
  have hy' := ball_subset_tsupport χ hy
  have h1 (k : Fin D.l) : S.monodromy k y = m k y := by
    show χ y • m k y = m k y
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]
  have h2 (k : Fin D.l) : PropertyP.IsImaginaryPath fun s => S.form k c (s, y) :=
    ⟨(contDiff_loopForm S k hc.1).continuous.comp (by fun_prop), fun s => by
      simp [LoopSystem.form, LoopGauge.re_along _ fun i => hc.2 _ i]⟩
  have h3 (k : Fin D.l) : ∀ t ∈ Icc 0 (2 * Real.pi),
      S.form k c (t, y) = (loopGauge h k g ho hA hB).along c (t, y) := fun t ht => by
    have h4 := S.bump_eq_one (t := t) ⟨by linarith [S.width_pos, ht.1], by
      linarith [S.width_pos, ht.2]⟩ hy
    rw [LoopSystem.form, h4, one_smul]
    rfl
  have h4 := value_eq_quaternionFunction h g ho hA hB hc (hχ y hy')
    (ρ := fun k => PropertyP.transport fun s => S.form k c (s, y)) (fun k t ht => h3 k t ht ▸
      PropertyP.hasDerivAt_transport (h2 k).continuous t)
    (fun k => PropertyP.transport_zero (h2 k).continuous) (fun k => (h2 k).norm_transport _)
    (m := fun k => m k y) fun k => (hm k y (hW k y hy')).2
  rw [h4]
  exact congrArg _ (funext fun k => by rw [LoopSystem.holonomy, h1])

end FurtherProofs.InstantonKnot.Official
