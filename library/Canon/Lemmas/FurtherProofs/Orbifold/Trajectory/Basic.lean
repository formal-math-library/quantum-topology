/-
Trajectories of the perturbed Chern-Simons function.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.FlowLimit

/-!
# Trajectories

A trajectory is a gradient line of the perturbed Chern-Simons function for all times which tends to
a connection in both directions, with exponentially small velocity.  The two limits are critical,
and the differences decay exponentially with all their derivatives.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory S X Y A`: trajectories from `X` to `Y`.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.exists_orderSize_left_le`,
  `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.exists_orderSize_right_le`: the decay.
* `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.exists_orderSize_sub_left_le`,
  `FurtherProofs.Orbifold.SliceTerm.IsTrajectory.exists_orderSize_sub_right_le`: the
  differences with the limits for all times.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold Module Filter
open FurtherProofs.InstantonKnot (ExpDecays mapForm pathVelocity tendsto_mul_exp)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]

/-- Derivatives which decay at late times are bounded by an exponential function for all positive
times. -/
theorem MetricBundle.IsSmooth.exists_orderSize_le_of_expDecays [I.Boundaryless] [CompactSpace N]
    {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {G : MetricBundle T V} {f : ℝ × N → V} {m : ℕ} {δ ε : ℝ}
    (hf : G.cylinder.IsSmooth f) (hε : |ε| = 1)
    (h : ExpDecays δ fun s => ⨆ x, G.cylinder.orderSize m f (ε * s, x)) :
    ∃ C : ℝ≥0, ∀ p : ℝ × N, 0 ≤ ε * p.1 →
      G.cylinder.orderSize m f p ≤ C * ENNReal.ofReal (Real.exp (-δ * (ε * p.1))) := by
  have hε2 : ε * ε = 1 := by rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> norm_num
  obtain ⟨C, hC⟩ := h
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hC
  obtain ⟨D, hD⟩ := hf.exists_orderSize_le_of_isCompact (isCompact_Icc.prod isCompact_univ :
    IsCompact (Icc (-|s₀|) |s₀| ×ˢ univ : Set (ℝ × N))) m
  refine ⟨C + D * (Real.exp (|δ| * |s₀|)).toNNReal, fun p hp => ?_⟩
  rcases le_or_gt s₀ (ε * p.1) with h1 | h1
  · have h2 := (le_iSup (fun x => G.cylinder.orderSize m f (ε * (ε * p.1), x)) p.2).trans
      (hs₀ _ h1)
    rw [← mul_assoc, hε2, one_mul] at h2
    exact h2.trans (mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl)
  · have h2 : |p.1| ≤ |s₀| := by
      rw [← one_mul |p.1|, ← hε, ← abs_mul, abs_of_nonneg hp]
      exact h1.le.trans (le_abs_self _)
    refine (hD p ⟨abs_le.1 h2, mem_univ _⟩).trans ?_
    rw [ENNReal.coe_add, add_mul, ENNReal.coe_mul, mul_assoc]
    refine le_trans (le_mul_of_one_le_right zero_le ?_) le_add_self
    rw [← ENNReal.ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ENNReal.one_le_ofReal, Real.one_le_exp_iff]
    have h3 : δ * (ε * p.1) ≤ |δ| * |s₀| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, hε, one_mul]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith

namespace SliceTerm

section Def

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- The path `A` is a trajectory from the connection `X` to the connection `Y`. -/
structure IsTrajectory (S : SliceTerm F) (X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : Prop where
  isFlowLine : S.IsFlowLine univ A
  exists_velocity_le : ∃ δ > 0, ∃ C, ∀ t x, ‖pathVelocity A t x‖ ≤ C * Real.exp (-δ * |t|)
  tendsto_atBot (x : N) : Tendsto (fun t => A t x) atBot (𝓝 (X x))
  tendsto_atTop (x : N) : Tendsto (fun t => A t x) atTop (𝓝 (Y x))

end Def

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  [CompactSpace N] [T2Space N] {S : SliceTerm F} {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace IsTrajectory

/-- The limit of a gradient line in one direction. -/
private theorem exists_orderSize_le (hE : finrank ℝ E = 3) (h : S.IsFlowLine univ A)
    (hv : ∃ δ > 0, ∃ C, ∀ t x, ‖pathVelocity A t x‖ ≤ C * Real.exp (-δ * |t|)) {ε : ℝ}
    (hε : |ε| = 1) (hX : ∀ x, Tendsto (fun s => A (ε * s) x) atTop (𝓝 (X x))) :
    S.IsCritical X ∧ ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × N, 0 ≤ ε * p.1 →
      F.forms.cylinder.orderSize m (fun p => A p.1 p.2 - X p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * |p.1|)) := by
  obtain ⟨δ, hδ, C, hC⟩ := hv
  have h0 {t : ℝ} (ht : 0 ≤ ε * t) : ε * t = |t| := by
    rw [← abs_of_nonneg ht, abs_mul, hε, one_mul]
  obtain ⟨X', hX', hd⟩ := (h.mono (subset_univ {t | 0 < ε * t})).exists_isCritical_expDecays hE hδ
    hε fun t ht x => (hC t x).trans_eq (by rw [h0 (le_of_lt ht)])
  obtain rfl : X' = X := funext fun x => by
    obtain ⟨D, -, hD⟩ := (hd 0).exists_norm_le (z := fun s x => A (ε * s) x - X' x)
      (Eventually.of_forall fun s x => le_iSup
        (fun x => F.forms.cylinder.orderSize 0 (fun p => A p.1 p.2 - X' p.2) (ε * s, x)) x)
    refine tendsto_nhds_unique ?_ (hX x)
    exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (hD.mono fun s hs => hs x)
      (tendsto_mul_exp hδ D))
  refine ⟨hX', δ, hδ, fun m => ?_⟩
  obtain ⟨D, hD⟩ := (h.isConnectionPath.isSmooth.sub
    hX'.1.1.comp_snd).exists_orderSize_le_of_expDecays hε (hd m)
  exact ⟨D, fun p hp => (hD p hp).trans_eq (by rw [h0 hp])⟩

/-- **The first limit** is critical, and the difference decays with all its derivatives. -/
theorem exists_orderSize_left_le (h : S.IsTrajectory X Y A) (hE : finrank ℝ E = 3) :
    S.IsCritical X ∧ ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × N, p.1 ≤ 0 →
      F.forms.cylinder.orderSize m (fun p => A p.1 p.2 - X p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * |p.1|)) := by
  have h1 := exists_orderSize_le hE h.isFlowLine h.exists_velocity_le (ε := -1) (by simp)
    fun x => by simpa [Function.comp_def] using (h.tendsto_atBot x).comp tendsto_neg_atTop_atBot
  simpa using h1

/-- **The second limit** is critical, and the difference decays with all its derivatives. -/
theorem exists_orderSize_right_le (h : S.IsTrajectory X Y A) (hE : finrank ℝ E = 3) :
    S.IsCritical Y ∧ ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × N, 0 ≤ p.1 →
      F.forms.cylinder.orderSize m (fun p => A p.1 p.2 - Y p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * |p.1|)) := by
  have h1 := exists_orderSize_le hE h.isFlowLine h.exists_velocity_le (ε := 1) (by simp)
    fun x => by simpa using h.tendsto_atTop x
  simpa using h1

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N] in
/-- The difference with one limit is bounded on the other side. -/
private theorem exists_orderSize_sub_le {ε δ δ' : ℝ} (hε : |ε| = 1) (hδ : 0 < δ') {m : ℕ}
    (hA : F.IsConnectionPath A) (hX : F.IsConnection X) (hY : F.IsConnection Y)
    (h : ∃ C : ℝ≥0, ∀ p : ℝ × N, 0 ≤ ε * p.1 →
      F.forms.cylinder.orderSize m (fun p => A p.1 p.2 - X p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * |p.1|)))
    (h' : ∃ C : ℝ≥0, ∀ p : ℝ × N, ε * p.1 ≤ 0 →
      F.forms.cylinder.orderSize m (fun p => A p.1 p.2 - Y p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ' * |p.1|))) :
    ∃ C : ℝ≥0, ∀ p : ℝ × N, F.forms.cylinder.orderSize m (fun p => A p.1 p.2 - X p.2) p ≤
      C * ENNReal.ofReal (Real.exp (-δ * max (ε * p.1) 0)) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  obtain ⟨D, hD⟩ := (hY.1.sub hX.1).exists_orderSize_le m
  refine ⟨C + (C' + D), fun p => ?_⟩
  rcases le_total 0 (ε * p.1) with hp | hp
  · rw [max_eq_left hp, ← abs_of_nonneg hp, abs_mul, hε, one_mul]
    exact (hC p hp).trans (mul_le_mul' (ENNReal.coe_le_coe.2 le_self_add) le_rfl)
  · rw [max_eq_right hp, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    have h1 := MetricBundle.orderSize_add_le m (hA.isSmooth.sub hY.1.comp_snd)
      (hY.1.sub hX.1).comp_snd p
    simp only [sub_add_sub_cancel] at h1
    refine h1.trans ((add_le_add ((hC' p hp).trans (mul_le_of_le_one_right zero_le ?_))
      ((F.forms.orderSize_cylinder m (hY.1.sub hX.1) p).trans_le (hD p.2))).trans ?_)
    · rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_mul, neg_nonpos]
      positivity
    · rw [← ENNReal.coe_add]
      exact ENNReal.coe_le_coe.2 le_add_self

/-- **The difference with the first limit** for all times. -/
theorem exists_orderSize_sub_left_le (h : S.IsTrajectory X Y A) (hE : finrank ℝ E = 3) :
    ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × N,
      F.forms.cylinder.orderSize m (fun p => A p.1 p.2 - X p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * max (-p.1) 0)) := by
  obtain ⟨hX, δ, hδ, h1⟩ := h.exists_orderSize_left_le hE
  obtain ⟨hY, δ', hδ', h2⟩ := h.exists_orderSize_right_le hE
  refine ⟨δ, hδ, fun m => ?_⟩
  simpa using exists_orderSize_sub_le (ε := -1) (by simp) hδ' h.isFlowLine.isConnectionPath hX.1
    hY.1 (by simpa using h1 m) (by simpa using h2 m)

/-- **The difference with the second limit** for all times. -/
theorem exists_orderSize_sub_right_le (h : S.IsTrajectory X Y A) (hE : finrank ℝ E = 3) :
    ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × N,
      F.forms.cylinder.orderSize m (fun p => A p.1 p.2 - Y p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * max p.1 0)) := by
  obtain ⟨hX, δ, hδ, h1⟩ := h.exists_orderSize_left_le hE
  obtain ⟨hY, δ', hδ', h2⟩ := h.exists_orderSize_right_le hE
  refine ⟨δ', hδ', fun m => ?_⟩
  simpa using exists_orderSize_sub_le (ε := 1) (by simp) hδ h.isFlowLine.isConnectionPath hY.1
    hX.1 (by simpa using h2 m) (by simpa using h1 m)

omit [I.Boundaryless] [CompactSpace N] [T2Space N] in
/-- Translates of trajectories. -/
theorem comp_add (h : S.IsTrajectory X Y A) (c : ℝ) : S.IsTrajectory X Y fun t => A (t + c) where
  isFlowLine := h.isFlowLine.comp_add c
  exists_velocity_le := by
    obtain ⟨δ, hδ, C, hC⟩ := h.exists_velocity_le
    refine ⟨δ, hδ, |C| * Real.exp (δ * |c|), fun t x => ?_⟩
    rw [show pathVelocity (fun t => A (t + c)) t x = pathVelocity A (t + c) x from
      deriv_comp_add_const (fun t => A t x) c t, mul_assoc, ← Real.exp_add]
    refine (hC (t + c) x).trans (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (abs_nonneg C))
    have h1 : |t| ≤ |t + c| + |c| := by simpa using abs_sub (t + c) c
    nlinarith
  tendsto_atBot x := (h.tendsto_atBot x).comp (tendsto_atBot_add_const_right _ c tendsto_id)
  tendsto_atTop x := (h.tendsto_atTop x).comp (tendsto_atTop_add_const_right _ c tendsto_id)

omit [CompactSpace N] [T2Space N] in
/-- Transforms of trajectories. -/
theorem gaugeTransform (h : S.IsTrajectory X Y A) {g : N → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup) :
    S.IsTrajectory (F.gaugeTransform g X) (F.gaugeTransform g Y)
      fun t => F.gaugeTransform g (A t) := by
  have hg' : (fun p : ℝ × N => g p.2) ∈ F.cylinder.gaugeGroup :=
    ⟨MetricBundle.IsSmooth.comp_snd hg.1, fun p => hg.2 p.2⟩
  have h1 := QuaternionBundle.IsConnectionPath.gaugeTransform (u := fun p => g p.2)
    h.isFlowLine.isConnectionPath hg'
  let L (x : N) : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    (mapForm 3 (LinearMap.mulLeft ℝ (g x)⁻¹ ∘ₗ LinearMap.mulRight ℝ (g x))).toContinuousLinearMap
  have hL (x : N) (B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : F.gaugeTransform g B x =
      L x (B x) + WithLp.toLp 2 fun i => (g x)⁻¹ * F.deriv i g x := PiLp.ext fun i =>
    congrArg (· + _) (mul_assoc _ _ _)
  have h2 : S.IsFlowLine univ fun t => F.gaugeTransform g (A t) := by
    refine ⟨h1, fun t _ x => ?_⟩
    have h3 := (((L x).hasFDerivAt.comp_hasDerivAt t
      (h.isFlowLine.hasDerivAt t (mem_univ t) x)).add_const _).congr_of_eventuallyEq
        (.of_forall fun s => hL x (A s))
    refine h3.congr_deriv (PiLp.ext fun i => ?_)
    rw [map_neg, PiLp.neg_apply, PiLp.neg_apply, S.gradient_gaugeTransform
      (h.isFlowLine.isConnectionPath.isConnection t) hg]
    exact congrArg Neg.neg (mul_assoc _ _ _).symm
  have h3 {l : Filter ℝ} {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (x : N)
      (hX : Tendsto (fun t => A t x) l (𝓝 (X x))) :
      Tendsto (fun t => F.gaugeTransform g (A t) x) l (𝓝 (F.gaugeTransform g X x)) := by
    simp only [hL]
    exact (((L x).continuous.tendsto _).comp hX).add_const _
  refine ⟨h2, ?_, fun x => h3 x (h.tendsto_atBot x), fun x => h3 x (h.tendsto_atTop x)⟩
  obtain ⟨δ, hδ, C, hC⟩ := h.exists_velocity_le
  refine ⟨δ, hδ, C, fun t x => le_of_eq_of_le ?_ (hC t x)⟩
  rw [h2.velocity_eq (mem_univ t), h.isFlowLine.velocity_eq (mem_univ t), norm_neg, norm_neg,
    S.norm_gradient_gaugeTransform (h.isFlowLine.isConnectionPath.isConnection t) hg]

end IsTrajectory

end SliceTerm

end FurtherProofs.Orbifold
