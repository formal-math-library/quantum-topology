/-
Solutions on a cylinder as trajectories.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LineSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SolutionCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LimitSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Basic

/-!
# Solutions are trajectories

A solution of the equation of anti-self-duality with a slice term on a cylinder, which has
non-degenerate limits in the mean, is a trajectory after a gauge transformation: in temporal gauge
its velocity decays exponentially.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.gaugeTransform_pathForm`: transforms of paths.
* `FurtherProofs.Orbifold.SliceDatum.exists_hasLimit`: a gauge in which the solution is near
  its limits.
* `FurtherProofs.Orbifold.SliceDatum.exists_isTrajectory`: the trajectory.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (norm_pathForm pathForm pathVelocity)

open FurtherProofs.InstantonKnot (tendsto_mul_exp timeSlice)

open FurtherProofs.Orbifold.QuaternionBundle

/-- A continuous function which decays exponentially at both ends of a cylinder. -/
private theorem exists_le_exp {X : Type*} [TopologicalSpace X] [CompactSpace X] {f : ℝ × X → ℝ}
    (hf : Continuous f) (h : ∀ ε : ℝ, ε * ε = 1 → ∃ R, ∃ δ > 0, ∃ C, ∀ t x, R ≤ ε * t →
      f (t, x) ≤ C * Real.exp (-δ * (ε * t))) :
    ∃ δ > 0, ∃ C, ∀ t x, f (t, x) ≤ C * Real.exp (-δ * |t|) := by
  obtain ⟨R, δ, hδ, C, h1⟩ := h 1 (one_mul 1)
  obtain ⟨R', δ', hδ', C', h2⟩ := h (-1) (by norm_num)
  set r := max (max R R') 0
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_univ : IsCompact (Icc (-r) r ×ˢ (univ : Set X)))
    |>.exists_bound_of_continuousOn hf.continuousOn
  have hr : 0 ≤ r := le_max_right _ _
  have key {c δ₀ t : ℝ} (hδ₀ : min δ δ' ≤ δ₀) :
      c * Real.exp (-δ₀ * |t|) ≤ |c| * Real.exp (-min δ δ' * |t|) := by
    refine mul_le_mul (le_abs_self c) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg c)
    exact mul_le_mul_of_nonneg_right (neg_le_neg hδ₀) (abs_nonneg t)
  refine ⟨min δ δ', lt_min hδ hδ', |C| + |C'| + |D| * Real.exp (min δ δ' * r), fun t x => ?_⟩
  have h0 := (Real.exp_pos (-min δ δ' * |t|)).le
  rw [add_mul, add_mul]
  rcases le_total r |t| with ht | ht
  · have h3 : 0 ≤ |D| * Real.exp (min δ δ' * r) * Real.exp (-min δ δ' * |t|) := by positivity
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      have h4 := h1 t x (((le_max_left _ _).trans (le_max_left _ _)).trans (ht.trans_eq
        (one_mul t).symm))
      rw [one_mul] at h4
      have h5 := key (c := C) (t := t) (min_le_left δ δ')
      rw [abs_of_nonneg h] at h5 h3 h0 ⊢
      nlinarith [abs_nonneg C']
    · rw [abs_of_nonpos h] at ht
      have h4 := h2 t x (((le_max_right _ _).trans (le_max_left _ _)).trans (ht.trans_eq
        (neg_one_mul t).symm))
      rw [neg_one_mul] at h4
      have h5 := key (c := C') (t := t) (min_le_right δ δ')
      rw [abs_of_nonpos h] at h5 h3 h0 ⊢
      nlinarith [abs_nonneg C]
  · have h3 := (le_abs_self _).trans (hD (t, x) ⟨abs_le.1 ht, mem_univ x⟩)
    have h4 : |D| ≤ |D| * Real.exp (min δ δ' * r) * Real.exp (-min δ δ' * |t|) := by
      rw [mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_right (abs_nonneg D) (Real.one_le_exp ?_)
      nlinarith [lt_min hδ hδ']
    have h5 : 0 ≤ |C| * Real.exp (-min δ δ' * |t|) + |C'| * Real.exp (-min δ δ' * |t|) := by
      positivity
    linarith [le_abs_self D]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

section Slice

variable {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] {T : MetricFrame J N 3} {F : QuaternionBundle T}
  {S : SliceTerm F}

omit [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N] in
/-- **Gauge transformations of the slice** transform paths of connections. -/
theorem QuaternionBundle.gaugeTransform_pathForm {g : N → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup)
    (a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    F.cylinder.gaugeTransform (fun p => g p.2) (pathForm a) =
      pathForm fun t => F.gaugeTransform g (a t) := by
  have hs := hg.1.comp_snd
  refine funext fun p => PiLp.ext fun i => (gaugeTransform_apply _ _ _ _).trans ?_
  cases i using Fin.cases with
  | zero =>
    have h1 : F.cylinder.deriv 0 (fun p => g p.2) p = 0 :=
      (MetricBundle.cylinder_deriv_zero (hs.isDiffAt p)).trans (deriv_const p.1 (g p.2))
    rw [h1, mul_zero, add_zero]
    exact (congrArg (· * g p.2) (mul_zero _)).trans (zero_mul _)
  | succ i =>
    exact congrArg (fun w => (g p.2)⁻¹ * a p.1 p.2 i * g p.2 + (g p.2)⁻¹ * w)
      (MetricBundle.cylinder_deriv_succ (hs.isDiffAt p) i)

/-- The limit of a solution in temporal gauge. -/
private theorem exists_tendsto (hE : finrank ℝ E = 3) (hS : S.IsRegular) {ε r : ℝ}
    {A : ℝ × N → FormSpace} {B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : S.HasLimit ε r A B)
    (hB : S.IsCritical B) {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : S.IsFlowLine univ a)
    (hg : ∀ t, F.IsGaugeEquivalent (a t) (timeSlice A t)) {δ C : ℝ} (hδ : 0 < δ)
    (hv : ∀ t x, ‖pathVelocity a t x‖ ≤ C * Real.exp (-δ * |t|)) :
    ∃ X, S.IsCritical X ∧ F.IsGaugeEquivalent X B ∧
      ∀ x, Tendsto (fun s => a (ε * s) x) atTop (𝓝 (X x)) := by
  have hε : |ε| = 1 := by rcases mul_self_eq_one_iff.1 h.mul_self with rfl | rfl <;> simp
  obtain ⟨X, hX, hd⟩ := (ha.mono (subset_univ {t | 0 < ε * t})).exists_isCritical_expDecays
    (C := C) hE hδ hε fun t ht x => (hv t x).trans_eq (by
      rw [← abs_of_pos ht, abs_mul, hε, one_mul])
  obtain ⟨D, -, hD⟩ := (hd 0).exists_norm_le (z := fun s x => a (ε * s) x - X x)
    (Eventually.of_forall fun s x => le_iSup
      (fun x => F.forms.cylinder.orderSize 0 (fun p => a p.1 p.2 - X p.2) (ε * s, x)) x)
  refine ⟨X, hX, ?_, fun x => tendsto_sub_nhds_zero_iff.1
    (squeeze_zero_norm' (hD.mono fun s hs => hs x) (tendsto_mul_exp hδ D))⟩
  obtain ⟨η, hη, h1⟩ := S.exists_isGaugeEquivalent_of_norm_le hS
  obtain ⟨R, hR⟩ := h.exists_norm_gaugeTransform_sub_le (half_pos hη)
  obtain ⟨s, hs, hs', hs''⟩ := (hD.and (((tendsto_mul_exp hδ D).eventually_le_const
    (half_pos hη)).and (eventually_ge_atTop R))).exists
  obtain ⟨g, hg', hgB⟩ := hR (ε * s) (by rwa [← mul_assoc, h.mul_self, one_mul])
  obtain ⟨w, hw, hwa⟩ := (hg (ε * s)).trans ⟨g, hg', rfl⟩
  refine h1 X B hX hB ⟨w, hw, fun x => ?_⟩
  have h2 := hgB x
  rw [← hwa] at h2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F.gaugeTransform w (a (ε * s)) x) _).trans ?_
  rw [norm_gaugeTransform_sub_gaugeTransform (hw.2 x), norm_sub_rev]
  linarith [hs x]

end Slice

namespace SliceDatum

open FurtherProofs.InstantonKnot (norm_pathForm pathForm pathVelocity)

open FurtherProofs.InstantonKnot (tendsto_mul_exp timeSlice)

variable {N : SliceDatum J} {A : ℝ × N.Slice → FormSpace} {s s' : N.CriticalClass}

/-- A solution near a connection which is constant far out. -/
private theorem hasLimit_of_isNear {ε R : ℝ} (hε : ε * ε = 1) {A₀ : ℝ × N.Slice → FormSpace}
    (hA : N.term.IsSolutionOn univ A) (hn : N.frame.cylinder.IsNear A A₀)
    {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : N.bundle.IsConnection B)
    (h : ∀ t y, R < ε * t → A₀ (t + ε, y) = liftForm (B y)) : N.term.HasLimit ε (R + 2) A B := by
  have h1 (t : ℝ) (y : N.Slice) (ht : R + 2 ≤ ε * t) :
      A (t, y) - pathForm (fun _ => B) (t, y) = A (t, y) - A₀ (t, y) := by
    have h2 := h (t - ε) y (by rw [mul_sub, hε]; linarith)
    rw [sub_add_cancel] at h2
    rw [h2]
    rfl
  refine ⟨hA.mono (subset_univ _), hε, hB, hn.exists_norm_le.imp fun C hC t y ht => ?_, ?_⟩
  · rw [h1 t y ht]
    exact hC _
  · have h2 : IntegrableOn (fun p => ‖A p - pathForm (fun _ => B) p‖ ^ 2)
        ({t | R + 2 ≤ ε * t} ×ˢ univ) N.frame.cylinder.volume :=
      (hn.memLp_two.integrable_norm_pow two_ne_zero).integrableOn.congr_fun
        (fun p hp => by beta_reduce; rw [h1 p.1 p.2 hp.1])
          ((isClosed_le continuous_const (continuous_const.mul continuous_id)).measurableSet.prod
            .univ)
    rw [IntegrableOn, MetricFrame.volume_cylinder, ← Measure.prod_restrict,
      Measure.restrict_univ] at h2
    exact h2.integral_prod_left

/-- **A solution with given limits is near them** in one gauge. -/
theorem exists_hasLimit (hA : N.term.IsSolutionOn univ A)
    (hx : A ∈ N.cylinder.withLimits (limits s s')) :
    ∃ u ∈ N.bundle.cylinder.gaugeGroup, ∃ (r : ℝ) (X Y : {b // N.term.IsCritical b}),
      ⟦X⟧ = s ∧ ⟦Y⟧ = s' ∧ N.term.HasLimit (-1) r (N.bundle.cylinder.gaugeTransform u A) X.1 ∧
        N.term.HasLimit 1 r (N.bundle.cylinder.gaugeTransform u A) Y.1 := by
  obtain ⟨A₀, R, -, ⟨u, hu, hn⟩, hc⟩ := hx
  obtain ⟨X, hX, h1⟩ := hc (.inl 0)
  obtain ⟨Y, hY, h2⟩ := hc (.inr 0)
  exact ⟨u, hu, R + 2, X, Y, hX, hY,
    hasLimit_of_isNear (by norm_num) (hA.gaugeTransform hu) hn X.2.1 h1,
    hasLimit_of_isNear (by norm_num) (hA.gaugeTransform hu) hn Y.2.1 h2⟩

/-- **Solutions with non-degenerate limits are trajectories** after a gauge transformation.  The
first limit may be any connection of its class. -/
theorem exists_isTrajectory [ConnectedSpace N.Slice] (hE : finrank ℝ E = 3)
    (hN : N.term.IsRegular) (hA : N.term.IsSolutionOn univ A) (X : {b // N.term.IsCritical b})
    (hx : A ∈ N.cylinder.withLimits (limits ⟦X⟧ s)) :
    ∃ (Y : {b // N.term.IsCritical b}) (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
      ⟦Y⟧ = s ∧ N.term.IsTrajectory X.1 Y.1 a ∧
        N.bundle.cylinder.IsGaugeEquivalent A (pathForm a) := by
  obtain ⟨u, hu, r, X₀, Y, hXX₀, rfl, hX, hY⟩ := exists_hasLimit hA hx
  set A' := N.bundle.cylinder.gaugeTransform u A
  have hA' := hA.gaugeTransform hu
  obtain ⟨v, hv, -, h0⟩ := N.bundle.exists_temporalGauge hA'.isConnection
  set a := timeSlice (N.bundle.cylinder.gaugeTransform v A')
  have ha : N.term.IsFlowLine univ a := N.term.isFlowLine_timeSlice
    (hA'.gaugeTransform hv).isConnection h0 (hA'.gaugeTransform hv).selfDualCurvature_add
  have h1 : pathForm a = N.bundle.cylinder.gaugeTransform v A' := funext fun p =>
    PiLp.ext (Fin.cases (h0 p).symm fun i => rfl)
  have h2 (t : ℝ) : a t = N.bundle.gaugeTransform (fun y => v (t, y)) (timeSlice A' t) :=
    timeSlice_gaugeTransform hv.1 A' t
  have h3 (t : ℝ) : N.bundle.IsGaugeEquivalent (a t) (timeSlice A' t) :=
    .symm ⟨_, slice_mem_gaugeGroup hv t, (h2 t).symm⟩
  obtain ⟨δ, hδ, C, hC⟩ := exists_le_exp (f := fun p : ℝ × N.Slice => ‖pathVelocity a p.1 p.2‖)
    (by simpa only [norm_pathForm] using
      ha.isConnectionPath.velocity.isConnection_pathForm.1.continuous_norm) fun ε hε => by
    have h4 : ∃ B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ], N.term.HasLimit ε r A' B := by
      rcases mul_self_eq_one_iff.1 hε with rfl | rfl
      exacts [⟨_, hY⟩, ⟨_, hX⟩]
    obtain ⟨B, hB⟩ := h4
    obtain ⟨R, δ, hδ, C, hC⟩ := exists_gradient_le_of_hasLimit hN hB
    refine ⟨R, δ, hδ, C, fun t x ht => ?_⟩
    rw [ha.velocity_eq (mem_univ t), norm_neg, h2, N.term.norm_gradient_gaugeTransform
      (hA'.isConnection.isConnectionPath_timeSlice.isConnection t) (slice_mem_gaugeGroup hv t)]
    exact hC t x ht
  obtain ⟨X', -, hX', hlim⟩ := exists_tendsto hE hN hX X₀.2 ha h3 hδ hC
  obtain ⟨Y', hY', hYY', hlim'⟩ := exists_tendsto hE hN hY Y.2 ha h3 hδ hC
  have h4 : N.term.IsTrajectory X' Y' a := ⟨ha, ⟨δ, hδ, C, hC⟩, fun x => by
    simpa [Function.comp_def] using (hlim x).comp tendsto_neg_atBot_atTop,
      fun x => by simpa using hlim' x⟩
  obtain ⟨g, hg, hgX⟩ := hX'.trans (Quotient.exact hXX₀)
  have h5 := h4.gaugeTransform hg
  rw [hgX] at h5
  refine ⟨⟨_, hY'.gaugeTransform hg⟩, _,
    Quotient.sound (.trans (.symm ⟨g, hg, rfl⟩) hYY'), h5, .trans ⟨u, hu, rfl⟩
      (.trans ⟨v, hv, h1.symm⟩ ⟨_, ⟨hg.1.comp_snd, fun p => hg.2 p.2⟩,
        gaugeTransform_pathForm hg a⟩)⟩

end SliceDatum

end FurtherProofs.Orbifold
