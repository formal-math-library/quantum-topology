/-
A cylinder function averages over the disc.
-/
import Canon.Lemmas.GaugeAnalysis.CylinderDatumExamples

/-!
# A cylinder function is a mean over the disc

The value at a point of the disc only sees the connection on the loops through that point.  So a
connection whose winding varies across the disc has a cylinder function different from its value
on the core: it is the mean against the density.  The holonomy of an unmarked loop in the lift is
read as `1`, and the function and the density are continuous.

## Main results

* `GaugeAnalysis.CylinderExamples.value_eq_of_eqOn_loops`: the value is local to the loops.
* `GaugeAnalysis.CylinderExamples.value_core_lt_eval`: the mean exceeds the value on the core.
* `GaugeAnalysis.CylinderExamples.eval_unmarkedDatum`: the quaternion of an unmarked loop is `1`.
* `GaugeAnalysis.CylinderExamples.h_ne_jump`, `GaugeAnalysis.CylinderExamples.μ_ne_step`: no jumps.
-/

noncomputable section

namespace GaugeAnalysis.CylinderExamples

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory
open InstantonWeb InstantonWeb.FlatModel FarTopology.Excision.CircleModel

section General

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}

/-- Holonomy around a loop only sees the connection over the loop. -/
theorem isHolonomy_of_eqOn {P : BifoldBundle A} {B B' : FrameOneForm A} {c : ℝ → M} {i : A.Index}
    {x : Coord n} {v : End3} (h : ∀ t j y, A.chart j y = c t → B j y = B' j y)
    (hv : IsHolonomy P B c i x v) : IsHolonomy P B' c i x v := by
  obtain ⟨u, h0, h1, hc, hd⟩ := hv
  refine ⟨u, h0, h1, hc, fun a b j γ ha hb hγ hm => ⟨(hd a b j γ ha hb hγ hm).1, fun t ht => ?_⟩⟩
  rw [← h t j (γ t) (hm t (Ioo_subset_Icc_self ht)).2]
  exact (hd a b j γ ha hb hγ hm).2 t ht

/-- So does holonomy in a lift. -/
theorem isSpinHolonomy_of_eqOn {P : BifoldBundle A} {R : Set M} {L : SpinLift P R}
    {B B' : FrameOneForm A} {c : ℝ → M} {p : A.Index × Set (Coord n)} {x : Coord n} {v : ℍ[ℝ]}
    (h : ∀ t j y, A.chart j y = c t → B j y = B' j y)
    (hv : IsSpinHolonomy L B c p x v) : IsSpinHolonomy L B' c p x v := by
  obtain ⟨u, h0, h1, hc, hd⟩ := hv
  refine ⟨u, h0, h1, hc,
    fun a b q γ hq ha hb hγ hm => ⟨(hd a b q γ hq ha hb hγ hm).1, fun t ht => ?_⟩⟩
  rw [← h t q.1 (γ t) (hm t (Ioo_subset_Icc_self ht)).2]
  exact (hd a b q γ hq ha hb hγ hm).2 t ht

/-- The value at a point of the disc only sees the connection over the loops through it. -/
theorem value_eq_of_eqOn_loops (D : CylinderDatum A U w) {P : BifoldBundle A}
    (L : SpinLift P (U \ (S ∪ w))) {B B' : FrameOneForm A} (y : EuclideanSpace ℝ (Fin 2))
    (h : ∀ k t j x, A.chart j x = D.q k t y → B j x = B' j x) :
    D.value L B y = D.value L B' y := by
  have main : ∀ {B B' : FrameOneForm A},
      (∀ k t j x, A.chart j x = D.q k t y → B j x = B' j x) →
        ∀ v, D.IsValue L B y v → D.IsValue L B' y v := by
    rintro B B' h v ⟨p, x, g, R, hx, hm, hk, rfl⟩
    exact ⟨p, x, g, R, hx, hm, fun k => ⟨(hk k).1, isHolonomy_of_eqOn (h k) (hk k).2.1,
      fun hmk => isSpinHolonomy_of_eqOn (h k) ((hk k).2.2.1 hmk), (hk k).2.2.2⟩, rfl⟩
  have e : D.IsValue L B y = D.IsValue L B' y :=
    funext fun v => propext ⟨main h v, main (fun k t j x hx => (h k t j x hx).symm) v⟩
  classical
  have key : ∀ p q : ℝ → Prop, p = q →
      (if h : ∃! v, p v then h.choose else (0 : ℝ)) = if h : ∃! v, q v then h.choose else 0 := by
    rintro p _ rfl
    rfl
  simpa only [CylinderDatum.value] using key _ _ e

end General

/-! ### The mean over the disc -/

/-- The winding grows along the axis: at `x` it is `x 0`. -/
def tiltedConnection : FrameOneForm (smoothAtlas 3) :=
  fun i x μ => windingConnection (x 0) i x μ

/-- On the loops through `y` the winding is `y 1`. -/
theorem value_tiltedConnection {y : Disc} (hy : ‖y‖ ≤ 1) :
    linkingDatum.value twistedLift tiltedConnection y = -Real.cos (Real.pi * y 1) := by
  rw [← value_linkingDatum (y 1) hy]
  refine value_eq_of_eqOn_loops _ _ y fun k t j x hx => funext fun μ => ?_
  obtain rfl : x = linkingTorus t y := hx
  simp [tiltedConnection, linkingTorus]

/-- **The mean over the disc**: when the winding varies across the disc the cylinder function
exceeds its value on the core. -/
theorem value_core_lt_eval :
    linkingDatum.value twistedLift tiltedConnection 0 <
      linkingDatum.eval twistedLift tiltedConnection := by
  have e : ∀ y, linkingDatum.value twistedLift tiltedConnection y * linkingDatum.μ y =
      (1 - Real.cos (Real.pi * y 1)) * densityBump.normed volume y -
        densityBump.normed volume y := fun y => by
    rcases le_total ‖y‖ (1 / 2) with hy | hy
    · rw [value_tiltedConnection (hy.trans (by norm_num))]
      show _ * densityBump.normed volume y = _
      ring
    · show _ * densityBump.normed volume y = _
      rw [density_eq_zero hy]
      ring
  have hf : Continuous fun y : Disc => 1 - Real.cos (Real.pi * y 1) :=
    continuous_const.sub (Real.continuous_cos.comp
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))
  have hint : Integrable fun y : Disc =>
      (1 - Real.cos (Real.pi * y 1)) * densityBump.normed volume y :=
    (hf.mul densityBump.continuous_normed).integrable_of_hasCompactSupport
      densityBump.hasCompactSupport_normed.mul_left
  rw [value_tiltedConnection (by simp), CylinderDatum.eval, funext e,
    integral_sub hint densityBump.integrable_normed, densityBump.integral_normed]
  have hpos : 0 < ∫ y : Disc,
      (1 - Real.cos (Real.pi * y 1)) * densityBump.normed volume y := by
    refine (hf.mul densityBump.continuous_normed).integral_pos_of_hasCompactSupport_nonneg_nonzero
      densityBump.hasCompactSupport_normed.mul_left
      (fun y => mul_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (densityBump.nonneg_normed y))
      (x := EuclideanSpace.single 1 (1 / 4)) (mul_ne_zero ?_ ?_)
    · have h := Real.pi_pos
      have : Real.cos (Real.pi * (1 / 4)) < 1 := by
        have h' := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
          (show Real.pi * (1 / 4) ≤ Real.pi by linarith) (by positivity)
        rwa [Real.cos_zero] at h'
      simpa using (sub_pos.2 this).ne'
    · refine Function.mem_support.1 ?_
      rw [densityBump.support_normed_eq, Metric.mem_ball, dist_zero_right, PiLp.norm_single]
      norm_num [densityBump]
  simp only [PiLp.zero_apply, mul_zero, Real.cos_zero]
  linarith

/-! ### Unmarked loops, continuity -/

/-- The linking torus, unmarked, with the real part of the quaternion. -/
def unmarkedDatum : CylinderDatum (smoothAtlas 3) univ FlatModel.axis where
  __ := linkingDatum
  marked _ := false
  marked_q _ _ _ h := Bool.noConfusion h

/-- The quaternion of an unmarked loop is `1`, whatever the connection. -/
theorem eval_unmarkedDatum (c : ℝ) :
    unmarkedDatum.eval twistedLift (windingConnection c) = 1 := by
  refine eval_eq_of_value _ _ _ _ fun y hy => ?_
  have e : ∀ v, unmarkedDatum.IsValue twistedLift (windingConnection c) y v ↔ v = 1 := by
    intro v
    constructor
    · rintro ⟨p, x, g, R, -, -, hk, rfl⟩
      show (g (0 : Fin 1)).re = 1
      rw [(hk (0 : Fin 1)).2.2.2 rfl]
      rfl
    · rintro rfl
      exact ⟨piece 1, linkingTorus 0 y, fun _ => 1, fun _ => rotation (-(c * (2 * Real.pi))),
        ⟨mem_univ _, isFree_empty _⟩, fun h => Bool.noConfusion h.choose_spec,
        fun k => ⟨rfl, (isHolonomy_windingConnection_iff c (neg_one_le hy) _).2 rfl,
          fun h => Bool.noConfusion h, fun _ => rfl⟩, rfl⟩
  have hu : ∃! v, unmarkedDatum.IsValue twistedLift (windingConnection c) y v :=
    ⟨_, (e _).2 rfl, fun v hv => (e v).1 hv⟩
  rw [CylinderDatum.value, dif_pos hu]
  exact (e _).1 hu.choose_spec.1

open Classical in
/-- **The function has no jump**: no datum tells apart the real part `1` from all others. -/
theorem h_ne_jump {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) (k : Fin D.l) :
    D.h ≠ fun p => if (p.1 k).re = 1 then 1 else 0 := fun e => by
  let unit : ℝ → ℍ[ℝ] := fun s => ((s : ℝ) : ℍ[ℝ])
  have hunit : Continuous unit := Quaternion.continuous_coe
  let path : ℝ → (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3) := fun s => (fun _ => unit s, fun _ => 1)
  have hc : Continuous fun s => D.h (path s) := D.contDiff_h.continuous.comp
    ((continuous_pi fun _ => hunit).prodMk continuous_const)
  have h := congr_fun (hc.ext_on (dense_compl_singleton (1 : ℝ))
    (continuous_const (y := (0 : ℝ))) fun s hs => by
      simp [e, path, unit, show s ≠ 1 from hs]) 1
  simp [e, path, unit] at h

/-- **The density has no jump**: it is no constant on a disc and zero outside. -/
theorem μ_ne_step {U w : Set (Coord 3)} (D : CylinderDatum (smoothAtlas 3) U w) {c : ℝ}
    (hc : c ≠ 0) : D.μ ≠ (Metric.ball (0 : Disc) (1 / 2)).indicator fun _ => c := fun e => by
  have hcont : Continuous fun s : ℝ => D.μ (s • EuclideanSpace.single 0 1) :=
    D.contDiff_μ.continuous.comp (continuous_id.smul continuous_const)
  have hs : ∀ s ∈ Ico (0 : ℝ) (1 / 2), D.μ (s • EuclideanSpace.single 0 1) = c := fun s hs => by
    rw [e, indicator_of_mem]
    rw [Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact hs.2
  have h : (1 / 2 : ℝ) ∈ {s : ℝ | D.μ (s • EuclideanSpace.single 0 1) = c} :=
    (isClosed_eq hcont continuous_const).closure_subset_iff.2 hs
      (by rw [closure_Ico (by norm_num)]; norm_num)
  refine hc (Eq.trans h.symm ?_)
  rw [e, indicator_of_notMem]
  rw [Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]
  norm_num

end GaugeAnalysis.CylinderExamples

end
