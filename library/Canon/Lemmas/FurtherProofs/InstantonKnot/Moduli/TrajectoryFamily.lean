/-
Families of solutions over a cylinder in temporal gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Separation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DecayingOrders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FamilyTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SolutionChart

/-!
# Families of trajectories

The solutions near a trajectory form a smooth family over a ball, up to gauge transformations.  In
temporal gauge, started at the time `-∞`, they are trajectories from the same connection to
transforms of the other limit.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.exists_gaugeTransform`: solutions near a
  trajectory.
* `FurtherProofs.InstantonKnot.SliceTerm.IsTrajectory.exists_family`: the family.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- The curvature of a sum. -/
theorem QuaternionBundle.norm_curvature_add_le {n : ℕ} {T : MetricFrame I N n}
    {F : QuaternionBundle T} {A a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : N}
    (hA : F.forms.IsDiffAt A x) (ha : F.forms.IsDiffAt a x) (i j : Fin n) :
    ‖F.curvature (A + a) i j x‖ ≤ ‖F.curvature A i j x‖ +
      (2 * ‖F.forms.gradient a x‖ + (4 * ‖A x‖ + 2 * ‖a x‖) * ‖a x‖) := by
  have h1 (i j : Fin n) : ‖F.forms.deriv i a x j‖ ≤ ‖F.forms.gradient a x‖ :=
    (PiLp.norm_apply_le _ j).trans (PiLp.norm_apply_le (F.forms.gradient a x) i)
  have h2 (v w : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i j : Fin n) : ‖⁅v i, w j⁆‖ ≤ 2 * (‖v‖ * ‖w‖) := by
    rw [Ring.lie_def, two_mul]
    refine norm_sub_le_of_le ((norm_mul_le _ _).trans ?_) ((norm_mul_le _ _).trans ?_)
    · exact mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le w j) (norm_nonneg _)
        (norm_nonneg _)
    · rw [mul_comm]
      exact mul_le_mul (PiLp.norm_apply_le v i) (PiLp.norm_apply_le w j) (norm_nonneg _)
        (norm_nonneg _)
  rw [show A + a = fun y => A y + a y from rfl, curvature_add hA ha, covExtDeriv,
    MetricBundle.extDeriv]
  refine (norm_add₃_le).trans ?_
  have h3 := norm_sub_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (h1 i j) (h1 j i))
    (h2 (A x) (a x) i j)) (h2 (A x) (a x) j i)
  linarith [h2 (a x) (a x) i j]

end General

namespace SliceTerm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {k : ℕ}

/-- Trajectories are bounded. -/
private theorem IsTrajectory.exists_norm_le (hE : finrank ℝ E = 3) (hA : S.IsTrajectory X Y A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t x, ‖A t x‖ ≤ K := by
  obtain ⟨δ, hδ, h⟩ := hA.exists_orderSize_sub_left_le hE
  obtain ⟨C, hC⟩ := h 0
  obtain ⟨D, hD⟩ := (hA.exists_orderSize_left_le hE).1.1.1.exists_orderSize_le 0
  refine ⟨C + D, by positivity, fun t x => ?_⟩
  have h1 : ‖A t x - X x‖ₑ ≤ C := (hC (t, x)).trans (mul_le_of_le_one_right zero_le (by
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    exact mul_nonneg hδ.le (le_max_right _ _)))
  have h2 : ‖X x‖ₑ ≤ D := hD x
  have h3 := norm_add_le_of_le (enorm_le_coe.1 h1) (enorm_le_coe.1 h2)
  rwa [sub_add_cancel] at h3

/-- The velocity of a solution near a trajectory. -/
private theorem IsTrajectory.exists_gradient_le (hE : finrank ℝ E = 3) (hA : S.IsTrajectory X Y A)
    {w : ℝ × N → FormSpace} (hw : S.IsNearSolution (pathForm A) w) (hd : ∃ δ > 0, ∃ C : ℝ≥0, ∀ p,
      F.cylinder.forms.orderSize 1 w p ≤ C * ENNReal.ofReal (Real.exp (-δ * |p.1|))) :
    ∃ δ > 0, ∃ C, ∀ t x, ‖S.gradient (timeSlice (pathForm A + w) t) x‖ ≤
      C * Real.exp (-δ * |t|) := by
  obtain ⟨K, hK, hKA⟩ := hA.exists_norm_le hE
  obtain ⟨δ, hδ, C, hC⟩ := hd
  obtain ⟨δ', hδ', C', hC'⟩ := hA.exists_velocity_le
  have hs := hA.isSolutionOn
  have hs' := (hs.isNearSolution_iff.1 hw).2.2
  refine ⟨min δ δ', lt_min hδ hδ', 2 * (C' + (2 * C + (4 * K + 2 * C) * C)), fun t x => ?_⟩
  set e := Real.exp (-min δ δ' * |t|)
  have h1 : Real.exp (-δ * |t|) ≤ e :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (abs_nonneg _))
  have h2 : Real.exp (-δ' * |t|) ≤ e :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (abs_nonneg _))
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul, neg_nonpos]
    positivity
  have hC'0 : 0 ≤ C' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC' t x)) (Real.exp_pos _)
  have h4 {V : Type} [NormedAddCommGroup V] {v : V}
      (hv : ‖v‖ₑ ≤ F.cylinder.forms.orderSize 1 w (t, x)) : ‖v‖ ≤ C * e := by
    have h5 := hv.trans (hC (t, x))
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left h1 C.2)
  have h5 : ‖w (t, x)‖ ≤ C * e := h4 le_self_add
  have h6 : ‖F.cylinder.forms.gradient w (t, x)‖ ≤ C * e := h4 le_add_self
  have h3 (i : Fin 3) : ‖S.gradient (timeSlice (pathForm A + w) t) x i‖ ≤
      (C' + (2 * C + (4 * K + 2 * C) * C)) * e := by
    rw [← norm_neg, ← hs'.curvature_eq (mem_univ t)]
    refine (QuaternionBundle.norm_curvature_add_le (hs.isConnection.1.isDiffAt _)
      (hw.isConnection.1.isDiffAt _) _ _).trans ?_
    have h7 : ‖F.cylinder.curvature (pathForm A) 0 i.succ (t, x)‖ ≤ C' * e := by
      rw [hs.curvature_eq (mem_univ t), norm_neg]
      refine ((PiLp.norm_apply_le (S.gradient (A t) x) i).trans (le_of_eq_of_le ?_ (hC' t x))).trans
        (mul_le_mul_of_nonneg_left h2 hC'0)
      rw [hA.isFlowLine.velocity_eq (mem_univ t), norm_neg]
    have h8 : ‖pathForm A (t, x)‖ ≤ K := (norm_pathForm A _).trans_le (hKA t x)
    have h9 : (4 * ‖pathForm A (t, x)‖ + 2 * ‖w (t, x)‖) * ‖w (t, x)‖ ≤
        (4 * K + 2 * C) * (C * e) := by
      refine mul_le_mul ?_ h5 (norm_nonneg _) (by positivity)
      have : (C : ℝ) * e ≤ C := mul_le_of_le_one_right C.2 he1
      linarith
    linarith
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  have h7 (i : Fin 3) := pow_le_pow_left₀ (norm_nonneg _) (h3 i) 2
  have h8 := sq_nonneg ((C' + (2 * C + (4 * K + 2 * C) * C)) * e)
  linarith [h7 0, h7 1, h7 2]

/-- **Solutions near a trajectory** are trajectories in temporal gauge, if this begins with the
identity. -/
theorem IsTrajectory.exists_gaugeTransform (hE : finrank ℝ E = 3) (hA : S.IsTrajectory X Y A)
    {w : ℝ × N → FormSpace} (hw : S.IsNearSolution (pathForm A) w) (hd : ∃ δ > 0, ∃ C : ℝ≥0, ∀ p,
      F.cylinder.forms.orderSize 1 w p ≤ C * ENNReal.ofReal (Real.exp (-δ * |p.1|)))
    {u : ℝ × N → ℍ[ℝ]} (hu : u ∈ F.cylinder.gaugeGroup)
    (h0 : ∀ p, F.cylinder.gaugeTransform u (pathForm A + w) p 0 = 0)
    (hu1 : ∀ x, Tendsto (fun t => u (t, x)) atBot (𝓝 1))
    (hu0 : ∀ x i, Tendsto (fun t => F.cylinder.deriv i u (t, x)) atBot (𝓝 0)) :
    ∃ g ∈ F.gaugeGroup, S.IsTrajectory X (F.gaugeTransform g Y)
      (timeSlice (F.cylinder.gaugeTransform u (pathForm A + w))) := by
  have hB := (hA.isSolutionOn.isNearSolution_iff.1 hw).2.2
  have hs := hB.gaugeTransform hu
  set φ := timeSlice (F.cylinder.gaugeTransform u (pathForm A + w)) with hφ'
  have hφ : S.IsFlowLine univ φ :=
    S.isFlowLine_timeSlice hs.isConnection h0 hs.selfDualCurvature_add
  have hφt (t : ℝ) : φ t = F.gaugeTransform (fun y => u (t, y)) (timeSlice (pathForm A + w) t) :=
    timeSlice_gaugeTransform hu.1 _ t
  have hut (t : ℝ) := QuaternionBundle.slice_mem_gaugeGroup hu t
  obtain ⟨δ, hδ, C, hC⟩ := hA.exists_gradient_le hE hw hd
  have hv (t : ℝ) (x : N) : ‖pathVelocity φ t x‖ ≤ C * Real.exp (-δ * |t|) := by
    rw [hφ.velocity_eq (mem_univ t), norm_neg, hφt, S.norm_gradient_gaugeTransform
      (hB.isConnection.isConnectionPath_timeSlice.isConnection t) (hut t)]
    exact hC t x
  have hw0 {η : ℝ} (hη : 0 < η) {l : Filter ℝ} (hl : Tendsto (fun t => |t|) l atTop) :
      ∀ᶠ t in l, ∀ x, ‖w (t, x)‖ ≤ η := by
    obtain ⟨δ, hδ, C, hC⟩ := hd
    have h1 := ((tendsto_mul_exp hδ C).comp hl).eventually_le_const hη
    filter_upwards [h1] with t ht x
    refine le_trans ?_ ht
    have h2 := le_self_add.trans (hC (t, x))
    rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have hX (x : N) : Tendsto (fun t => φ t x) atBot (𝓝 (X x)) := by
    have h1 : Tendsto (fun t => w (t, x)) atBot (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hw0 (half_pos hε) tendsto_abs_atBot_atTop] with t ht
      rw [dist_zero_right]
      linarith [ht x]
    have h2 : Tendsto (fun t => (u (t, x))⁻¹) atBot (𝓝 1) := by
      simpa using (hu1 x).inv₀ one_ne_zero
    refine ((PiLp.continuous_toLp 2 _).tendsto (X x).ofLp).comp (tendsto_pi_nhds.2 fun i => ?_)
    have h3 := ((PiLp.continuous_apply 2 _ i).tendsto _).comp (hA.tendsto_atBot x)
    have h4 := ((PiLp.continuous_apply 2 _ i.succ).tendsto _).comp h1
    have h5 := ((h2.mul (h3.add h4)).mul (hu1 x)).add (h2.mul (hu0 x i.succ))
    rw [one_mul, mul_one, mul_zero, add_zero, show (0 : FormSpace) i.succ = 0 from rfl,
      add_zero] at h5
    exact h5
  obtain ⟨Y', hY', hlim⟩ := (hφ.mono (subset_univ {t | 0 < 1 * t})).exists_isCritical_expDecays
    (C := C) hE hδ (by simp) fun t ht x => (hv t x).trans_eq (by
      rw [← abs_of_pos ht, one_mul])
  obtain ⟨D, -, hD⟩ := (hlim 0).exists_norm_le (z := fun s x => φ (1 * s) x - Y' x)
    (Eventually.of_forall fun s x => le_iSup
      (fun x => F.forms.cylinder.orderSize 0 (fun p => φ p.1 p.2 - Y' p.2) (1 * s, x)) x)
  simp only [one_mul] at hD
  have hYY' : F.IsGaugeEquivalent Y Y' := by
    by_contra h
    obtain ⟨hY, ε, hε, h1⟩ := hA.exists_orderSize_right_le hE
    obtain ⟨η, hη, h2⟩ := QuaternionBundle.exists_lt_norm_gaugeTransform_sub hY.1.1 hY'.1.1 h
    obtain ⟨K, hK⟩ := h1 0
    obtain ⟨t, h3, h4, h5, h6, h7⟩ := (hD.and (((tendsto_mul_exp hδ D).eventually_le_const
      (half_pos hη)).and ((hw0 (half_pos (half_pos hη)) tendsto_abs_atTop_atTop).and
        (((tendsto_mul_exp hε K).eventually_le_const (half_pos (half_pos hη))).and
          (eventually_ge_atTop 0))))).exists
    obtain ⟨x, hx⟩ := h2 _ (hut t)
    refine hx.not_ge ((norm_sub_le_norm_sub_add_norm_sub _ (φ t x) _).trans ?_)
    have h8 : ‖A t x - Y x‖ ≤ η / 2 / 2 := by
      refine le_trans ?_ h6
      have h9 := hK (t, x) h7
      rwa [MetricBundle.orderSize_zero, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity),
        abs_of_nonneg h7] at h9
    have h9 : timeSlice (pathForm A + w) t x - Y x = A t x - Y x + tailForm 3 ℍ[ℝ] (w (t, x)) :=
      add_sub_right_comm (A t x) (tailForm 3 ℍ[ℝ] (w (t, x))) (Y x)
    have h10 := norm_add_le_of_le h8 ((norm_tailForm_le (w (t, x))).trans (h5 x))
    rw [← h9, norm_sub_rev, ← QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform
      (F := F) (u := fun y => u (t, y)) ((hut t).2 x), ← hφt] at h10
    linarith [h3 x]
  obtain ⟨g, hg, rfl⟩ := hYY'
  exact ⟨g, hg, hφ, ⟨δ, hδ, C, hv⟩, hX, fun x => tendsto_sub_nhds_zero_iff.1
    (squeeze_zero_norm' (hD.mono fun s hs => hs x) (tendsto_mul_exp hδ D))⟩

/-- **A family of solutions in temporal gauge** is a smooth family of trajectories. -/
theorem IsTrajectory.exists_family (hE : finrank ℝ E = 3) (hA : S.IsTrajectory X Y A) {κ : ℝ≥0}
    {r : ℝ} {w : EuclideanSpace ℝ (Fin k) → ℝ × N → FormSpace}
    (hw : S.IsSolutionChart (pathForm A) κ r w) :
    ∃ (u : EuclideanSpace ℝ (Fin k) → ℝ × N → ℍ[ℝ])
      (φ : EuclideanSpace ℝ (Fin k) → ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
      F.cylinder.IsSmoothFamily (Metric.ball 0 r) u ∧
        F.forms.cylinder.IsSmoothFamily (Metric.ball 0 r) (fun s p => φ s p.1 p.2) ∧
          ∀ s ∈ Metric.ball 0 r, u s ∈ F.cylinder.gaugeGroup ∧
            (∀ x, Tendsto (fun t => u s (t, x)) atBot (𝓝 1)) ∧
              F.cylinder.gaugeTransform (u s) (pathForm A + w s) = pathForm (φ s) ∧
                ∃ g ∈ F.gaugeGroup, S.IsTrajectory X (F.gaugeTransform g Y) (φ s) := by
  have hU : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin k)) r) := Metric.isOpen_ball
  have hwf := hw.isDecayingFamily.isSmoothFamily hU
  have hws : F.cylinder.forms.IsSmoothFamily (Metric.ball 0 r) w :=
    (F.isParallel_consForm.isSmoothFamily hwf).congr fun s _ p =>
      ((consForm 3 ℍ[ℝ]).apply_symm_apply (w s p)).symm
  obtain ⟨u, hu, h⟩ := F.exists_transport hU (a := fun s p => w s p 0)
    (isParallel_fstL.isDecayingFamily hU hw.isDecayingFamily)
    fun s hs p => (hw.isNearSolution hs).isConnection.2 p 0
  have hB := QuaternionBundle.isSmoothFamily_gaugeTransform hU hu (fun s hs => (h s hs).1)
    (hA.isFlowLine.isConnectionPath.isConnection_pathForm.1.isSmoothFamily.add hws)
  refine ⟨u, fun s => timeSlice (F.cylinder.gaugeTransform (u s) (pathForm A + w s)), hu,
    F.isParallel_tailForm.isSmoothFamily hB, fun s hs => ?_⟩
  obtain ⟨hug, hut, hu1⟩ := h s hs
  have h0 (p : ℝ × N) : F.cylinder.gaugeTransform (u s) (pathForm A + w s) p 0 = 0 := by
    have h1 : F.cylinder.deriv 0 (u s) p = -w s p 0 * u s p :=
      (MetricBundle.cylinder_deriv_zero (hug.1.isDiffAt p)).trans (hut p.1 p.2).deriv
    have h2 : (pathForm A + w s) p 0 = w s p 0 := zero_add _
    rw [QuaternionBundle.gaugeTransform_apply, h1, h2, neg_mul, mul_neg, mul_assoc, add_neg_cancel]
  refine ⟨hug, fun x => (hu1 x).1, funext fun p => PiLp.ext (Fin.cases (h0 p) fun i => rfl), ?_⟩
  obtain ⟨δ, hδ, C, hC⟩ := hw.isDecayingFamily.exists_orderSize_le hU hs 1
  refine hA.exists_gaugeTransform hE (hw.isNearSolution hs) ⟨δ, hδ, C, fun p => ?_⟩ hug h0
    (fun x => (hu1 x).1) fun x => (hu1 x).2
  have h1 : w s = fun q => consForm 3 ℍ[ℝ] ((consForm 3 ℍ[ℝ]).symm (w s q)) :=
    funext fun q => ((consForm 3 ℍ[ℝ]).apply_symm_apply _).symm
  rw [h1]
  exact (F.isParallel_consForm.orderSize_le (fun v => ((consForm 3 ℍ[ℝ]).norm_map v).le) 1
    (hwf.isSmooth hs) p).trans (hC p)

end SliceTerm

end FurtherProofs.InstantonKnot

end
