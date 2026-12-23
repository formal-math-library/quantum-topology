/-
Clocks on the trajectories of index one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Transitions

/-!
# Clocks on trajectories

The clock of a function which tells the critical classes apart shows a value near the size of its
window at exactly one time of each trajectory along which the function changes.  So the numbers of
solutions at which the clock shows this value are those of the trajectories up to translation.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.eventually_forall_clock`: clocks cut the trajectories.
* `FurtherProofs.Orbifold.SliceDatum.isCount`: **the numbers of trajectories**.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal Topology
open Set Manifold Module MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A function which changes once also does so at other times. -/
private theorem IsTransition.exists_comp {r u v ε : ℝ} {g : ℝ → ℝ} (h : IsTransition r u v g)
    (hε : ε = 1 ∨ ε = -1) : ∃ u' v', IsTransition r u' v' (fun t => g (ε * t + ε)) ∧
      (u' = u ∧ v' = v ∧ ε = 1 ∨ u' = v ∧ v' = u ∧ ε = -1) := by
  obtain ⟨s, hu, hv⟩ := h.exists_eq
  rcases hε with rfl | rfl
  · exact ⟨u, v, ⟨h.continuous.comp (by fun_prop), fun t => h.abs_le _, s - 1,
      fun t ht => hu _ (by linarith), fun t ht => hv _ (by linarith)⟩, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨v, u, ⟨h.continuous.comp (by fun_prop), fun t => h.abs_le _, -1 - s,
      fun t ht => hv _ (by linarith), fun t ht => hu _ (by linarith)⟩, .inr ⟨rfl, rfl, rfl⟩⟩

/-- Clocks of functions which are close. -/
private theorem abs_clock_sub_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {K : ℝ}
    (h : ∀ t, |f t - g t| ≤ K) (ρ R : ℝ) :
    |clock ρ R f - clock ρ R g| ≤ K * ∫ t, window ρ (t - R) := by
  have hw : Continuous fun t => window ρ (t - R) :=
    contDiff_window.continuous.comp (continuous_id.sub continuous_const)
  have hs : HasCompactSupport fun t => window ρ (t - R) :=
    hasCompactSupport_window.comp_homeomorph (Homeomorph.subRight R)
  have hi {f : ℝ → ℝ} (hf : Continuous f) : Integrable fun t => window ρ (t - R) * f t :=
    (hw.mul hf).integrable_of_hasCompactSupport hs.mul_right
  have hi' : Integrable fun t => window ρ (t - R) := hw.integrable_of_hasCompactSupport hs
  rw [clock, clock, ← integral_sub (hi hf) (hi hg), ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi'.const_mul K) (ae_of_all _ fun t => ?_)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (window_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (h t) (window_nonneg _)

/-- The remainder of the first derivative. -/
private theorem norm_sub_sub_smul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f f' f'' : ℝ → V} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    {C : ℝ} (hC : ∀ t, ‖f'' t‖ ≤ C) (t τ : ℝ) : ‖f (t + τ) - f t - τ • f' t‖ ≤ C * τ ^ 2 := by
  have h1 (s : ℝ) : ‖f' s - f' t‖ ≤ C * |s - t| :=
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hf' x).hasDerivWithinAt) (fun x _ => hC x) (mem_univ t) (mem_univ s)
  have h2 (s : ℝ) : HasDerivAt (fun s => f s - (s - t) • f' t) (f' s - f' t) s :=
    (hf s).sub (by simpa using ((hasDerivAt_id s).sub_const t).smul_const (f' t))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have h3 := (convex_uIcc t (t + τ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (h2 x).hasDerivWithinAt) (C := C * |τ|) (fun x hx => (h1 x).trans
      (mul_le_mul_of_nonneg_left (by simpa using abs_sub_left_of_mem_uIcc hx) hC0))
      left_mem_uIcc right_mem_uIcc
  simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero, Real.norm_eq_abs, mul_assoc,
    abs_mul_abs_self] at h3
  rw [sq, sub_right_comm]
  exact h3

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold.SliceDatum

open FurtherProofs.InstantonKnot (IsTransition clock eventually_forall_clock_ne
  eventually_forall_exists_clock_eq lineSign pathForm pathVelocity window)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {S : SliceTerm N.bundle}

/-- **The derivative of a clock** in the direction of the velocity is that along the translates. -/
private theorem hasDerivAt_clock_velocity (hE : finrank ℝ E = 3)
    {X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : N.term.IsTrajectory X Y a) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {ρ R L : ℝ}
    (h : HasDerivAt (fun τ => clock ρ R fun t => S.function (a (φ t + τ))) L 0) :
    HasDerivAt (fun τ : ℝ => clock ρ R fun t =>
      S.function (a (φ t) + τ • pathVelocity a (φ t))) L 0 := by
  have hc := ha.isFlowLine.isConnectionPath
  obtain ⟨δ, hδ, C, hC⟩ := exists_norm_pathVelocity_le hE ha
  have h0 (t : ℝ) (y : N.Slice) : ‖pathVelocity (pathVelocity a) t y‖ ≤ |C| := by
    refine (hC t y).trans ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ.le) (abs_nonneg _)
  have h1 (t τ : ℝ) (y : N.Slice) :
      ‖(a (t + τ) - (a t + τ • pathVelocity a t)) y‖ ≤ |C| * τ ^ 2 := by
    have hd {b : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : N.bundle.IsConnectionPath b)
        (t : ℝ) : HasDerivAt (fun t => b t y) (pathVelocity b t y) t :=
      (MetricBundle.hasDerivAt_cylinder (hb.isSmooth.isDiffAt (t, y))).differentiableAt.hasDerivAt
    have h1 := InstantonKnot.norm_sub_sub_smul_le (hd hc) (hd hc.velocity) (fun t => h0 t y) t τ
    rwa [sub_sub] at h1
  have hf {b : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : N.bundle.IsConnectionPath b) :
      Continuous fun t => S.function (b t) :=
    continuous_iff_continuousAt.2 fun t => (S.hasDerivAt_function t hb).continuousAt
  have hl (τ : ℝ) := hc.add (hc.velocity.const_smul τ)
  have h2 (τ : ℝ) := InstantonKnot.abs_clock_sub_le (f := fun t => S.function (a (φ t + τ)))
    (g := fun t => S.function (a (φ t) + τ • pathVelocity a (φ t)))
    ((hf hc).comp (hφ.add continuous_const)) ((hf (hl τ)).comp hφ)
    (K := S.bound * (|C| * τ ^ 2) * N.frame.volume.real univ) (fun t => by
      have h3 := SliceTerm.abs_function_sub_le (S := S) ((hl τ).isConnection (φ t))
        ((hc.isConnection (φ t + τ)).sub ((hl τ).isConnection (φ t))) (h1 (φ t) τ)
      rwa [add_sub_cancel] at h3) ρ R
  set F : ℝ → ℝ := fun τ => clock ρ R fun t => S.function (a (φ t + τ))
  set G : ℝ → ℝ := fun τ => clock ρ R fun t => S.function (a (φ t) + τ • pathVelocity a (φ t))
  have h3 : (fun τ => F τ - G τ) =O[𝓝 0] fun τ => ‖τ - 0‖ ^ 2 := by
    refine .of_bound (S.bound * |C| * N.frame.volume.real univ * ∫ t, window ρ (t - R))
      (.of_forall fun τ => (h2 τ).trans_eq ?_)
    rw [sub_zero, norm_pow, norm_norm, Real.norm_eq_abs, sq_abs]
    ring
  have h4 := h.sub (h3.hasFDerivAt (𝕜 := ℝ) one_lt_two).hasDerivAt
  exact (h4.congr_deriv (sub_zero L)).congr_of_eventuallyEq
    (.of_forall fun τ => (sub_sub_cancel (F τ) (G τ)).symm)

variable {Z : Set N.CriticalClass} {C : ℝ → ℝ → (ℝ × N.Slice → FormSpace) → ℝ} {ε : ℝ}
  (hε : ε = 1 ∨ ε = -1) (h : ∀ (ρ R : ℝ) (w v : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (τ : ℝ),
    C ρ R (pathForm w + τ • pathForm v) =
      clock ρ R fun t => S.function (w (ε * t + ε) + τ • v (ε * t + ε)))
  {X : {B // N.term.IsCritical B}} {t : N.CriticalClass}

include hε h in
/-- Clocks along trajectories along which the function changes. -/
private theorem isCut_clock (hE : finrank ℝ E = 3) {r ρ R x : ℝ} {c : ℤ}
    (hc : c = 1 ∧ ⟦X⟧ ∈ Z ∧ t ∉ Z ∨ c = -1 ∧ ⟦X⟧ ∉ Z ∧ t ∈ Z)
    (hr : ∀ a ∈ N.rigidTrajectories X t,
      IsTransition r (Z.indicator 1 ⟦X⟧) (Z.indicator 1 t) fun τ => S.function (a τ))
    (hρ : ∀ {u v : ℝ}, u = 1 ∧ v = 0 ∨ u = 0 ∧ v = 1 → ∀ g, IsTransition r u v g →
      ∃ s, clock ρ R (fun t => g (t + s)) = x ∧
        HasDerivAt (fun s => clock ρ R fun t => g (t + s)) (v - u) s ∧
        ∀ s', clock ρ R (fun t => g (t + s')) = x → s' = s) :
    IsCut X t (fun u => C ρ R u - x) c := by
  have hε' : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h0 (w : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : C ρ R (pathForm w) =
      clock ρ R fun t => S.function (w (ε * t + ε)) := by
    have h1 := h ρ R w 0 0
    simpa only [zero_smul, add_zero] using h1
  have h1 {w} (hw : w ∈ N.rigidTrajectories X t) :
      ∃ s, clock ρ R (fun t => S.function (w (ε * (t + s) + ε))) = x ∧
        HasDerivAt (fun s => clock ρ R fun t => S.function (w (ε * (t + s) + ε))) (-c * ε) s ∧
        ∀ s', clock ρ R (fun t => S.function (w (ε * (t + s') + ε))) = x → s' = s := by
    obtain ⟨u, v, h1, h2⟩ := (hr w hw).exists_comp hε
    have h3 : (u = 1 ∧ v = 0 ∨ u = 0 ∧ v = 1) ∧ v - u = -c * ε := by
      rcases hc with ⟨rfl, hs, ht⟩ | ⟨rfl, hs, ht⟩ <;>
        rcases h2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [hs, ht]
    obtain ⟨s, h4, h5, h6⟩ := hρ h3.1 _ h1
    exact ⟨s, h4, h3.2 ▸ h5, h6⟩
  have h2 (t τ : ℝ) : ε * (t + ε * τ) + ε = ε * t + ε + τ := by linear_combination τ * hε'
  refine ⟨hc.imp And.left And.left, fun h3 => ?_, fun {w} hw => ?_, fun {w} hw h3 => ?_⟩
  · rcases hc with ⟨-, hs, ht⟩ | ⟨-, hs, ht⟩
    exacts [ht (h3 ▸ hs), hs (h3 ▸ ht)]
  · obtain ⟨s, h3, -, h4⟩ := h1 hw
    refine ⟨ε * s, sub_eq_zero.2 ((h0 _).trans (Eq.trans ?_ h3)), fun τ hτ => ?_⟩
    · exact congrArg (clock ρ R) (funext fun t => congrArg (fun θ => S.function (w θ)) (by ring))
    · rw [← h4 (ε * τ) (Eq.trans ?_ ((h0 _).symm.trans (sub_eq_zero.1 hτ))), ← mul_assoc, hε',
        one_mul]
      exact congrArg (clock ρ R) (funext fun t => congrArg (fun θ => S.function (w θ)) (h2 t τ))
  · obtain ⟨s, -, h5, h6⟩ := h1 hw
    obtain rfl : 0 = s := h6 0 (by simpa only [add_zero] using (h0 w).symm.trans (sub_eq_zero.1 h3))
    have h9 : HasDerivAt (fun τ : ℝ => clock ρ R fun t => S.function (w (ε * (t + ε * τ) + ε)))
        (-c * ε * ε) 0 := by
      have h9 := (hasDerivAt_id (0 : ℝ)).const_mul ε
      rw [← mul_zero ε] at h5
      exact (h5.comp 0 h9).congr_deriv (by ring)
    simp only [h2, mul_assoc, hε', mul_one] at h9
    obtain ⟨-, Y, -, ha⟩ := hw
    exact ((hasDerivAt_clock_velocity hE ha (φ := fun t => ε * t + ε) (by fun_prop) h9).sub_const
      x).congr_of_eventuallyEq (.of_forall fun τ => congrArg (· - x) (h ρ R w (pathVelocity w) τ))

include hε h in
/-- Clocks cut the trajectories along which the function changes. -/
private theorem eventually_of_isCut (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1)
    (hC : ∀ ρ R, ρ < R → N.bundle.cylinder.theory.IsCondition fun _ : Unit => C ρ R)
    {S₀ : SliceTerm N.bundle} (hS₀ : N.IsClock S₀ t) (hS : IsIndicator S Z)
    {Q : ((ℝ × N.Slice → FormSpace) → ℝ) → ℤ → Prop} {n : ℤ}
    (h0 : ∀ f, (N.bundle.cylinder.theory.IsCondition fun _ : Unit => f) →
      (∀ (Y Y' : {B // N.term.IsCritical B}) a, ⟦Y⟧ = (⟦X⟧ : N.CriticalClass) → ⟦Y'⟧ = t →
        N.term.IsTrajectory Y.1 Y'.1 a → (N.operator (pathForm a)).toLinearMap.index ≤ 1 →
          f (pathForm a) ≠ 0) → Q f 0)
    (h1 : ∀ f c, (N.bundle.cylinder.theory.IsCondition fun _ : Unit => f) → IsCut X t f c →
      Q f (c * n)) :
    ∀ᶠ ρ : ℝ in atTop, ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ,
      Q (fun u => C ρ R u - x) ((Z.indicator 1 ⟦X⟧ - Z.indicator 1 t) * n) := by
  obtain ⟨r, hr⟩ := exists_forall_isTransition hE hN hS₀ hS (s := ⟦X⟧)
  have hC' {ρ R : ℝ} (hR : ρ < R) (x : ℝ) :
      N.bundle.cylinder.theory.IsCondition fun (_ : Unit) u => C ρ R u - x :=
    (hC ρ R hR).comp (f := fun z : Unit × ℝ => z.2 - x) (contDiff_snd.sub contDiff_const)
  have h2 {u : ℝ} (hu : u = 0 ∨ u = 1) (hs : Z.indicator 1 (⟦X⟧ : N.CriticalClass) = u)
      (ht : Z.indicator 1 t = u) : ∀ᶠ ρ : ℝ in atTop, ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ,
        Q (fun u => C ρ R u - x) 0 :=
    (eventually_forall_clock_ne r hu).mono fun ρ h1 x hx R hR => h0 _ (hC' hR x)
      fun Y Y' a hY hY' ha hi' => by
        obtain ⟨u', v', h2, h3⟩ := (hr Y Y' a hY hY' ha hi').exists_comp hε
        have h4 : u' = u ∧ v' = u := by
          rcases h3 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> simp [hs, ht]
        rw [h4.1, h4.2] at h2
        have h5 := h ρ R a 0 0
        simp only [zero_smul, add_zero] at h5
        exact sub_ne_zero.2 (h5.trans_ne (h1 _ h2 x hx R))
  have h3 {c : ℤ} (hc : c = 1 ∧ ⟦X⟧ ∈ Z ∧ t ∉ Z ∨ c = -1 ∧ ⟦X⟧ ∉ Z ∧ t ∈ Z) :
      ∀ᶠ ρ : ℝ in atTop, ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ, Q (fun u => C ρ R u - x) (c * n) :=
    ((eventually_forall_exists_clock_eq r (.inl ⟨rfl, rfl⟩)).and
      (eventually_forall_exists_clock_eq r (.inr ⟨rfl, rfl⟩))).mono fun ρ h2 x hx R hR =>
        h1 _ _ (hC' hR x) (isCut_clock hε h hE hc (fun a ha => by
          obtain ⟨h3, Y, hY, ha⟩ := ha
          exact hr X Y a rfl hY ha h3.le) fun {u v} huv g hg => by
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [h2.1 g hg x hx R, h2.2 g hg x hx R])
  by_cases hs : (⟦X⟧ : N.CriticalClass) ∈ Z <;> by_cases ht : t ∈ Z
  · simpa [hs, ht] using h2 (.inr rfl) (by simp [hs]) (by simp [ht])
  · simpa [hs, ht] using h3 (.inl ⟨rfl, hs, ht⟩)
  · simpa [hs, ht] using h3 (.inr ⟨rfl, hs, ht⟩)
  · simpa [hs, ht] using h2 (.inl rfl) (by simp [hs]) (by simp [ht])

/-- **Clocks cut the trajectories** along which their functions change.  Let `Q s t f m` say that
`m` is the number of trajectories from `s` to `t` with the condition `f`.  If it is `± n s t` for
the conditions which hold once on each trajectory, then clocks show these numbers. -/
theorem eventually_forall_clock (hE : finrank ℝ E = 3)
    (hN : N.cylinder.IsRegularUpTo N.perturbation 1) (hS : ∀ t, ∃ S, N.IsClock S t)
    {X : N.CriticalClass → {B // N.term.IsCritical B}} (hX : ∀ s, ⟦X s⟧ = s)
    {Q : N.CriticalClass → N.CriticalClass → ((ℝ × N.Slice → FormSpace) → ℝ) → ℤ → Prop}
    {n : N.CriticalClass → N.CriticalClass → ℤ}
    (h0 : ∀ s t f, (N.bundle.cylinder.theory.IsCondition fun _ : Unit => f) →
      (∀ (Y Y' : {B // N.term.IsCritical B}) a, ⟦Y⟧ = s → ⟦Y'⟧ = t →
        N.term.IsTrajectory Y.1 Y'.1 a → (N.operator (pathForm a)).toLinearMap.index ≤ 1 →
          f (pathForm a) ≠ 0) → Q s t f 0)
    (h1 : ∀ s t f c, (N.bundle.cylinder.theory.IsCondition fun _ : Unit => f) → IsCut (X s) t f c →
      Q s t f (c * n s t)) {S : SliceTerm N.bundle} {Z : Set N.CriticalClass}
    (hZ : IsIndicator S Z) :
    ∀ᶠ ρ : ℝ in atTop, ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ, ∀ s t,
      Q s t (fun A => N.cylinder.clock (k := .inr 0) S ρ R A - x)
          ((Z.indicator 1 s - Z.indicator 1 t) * n s t) ∧
        Q s t (fun A => N.cylinder.clock (k := .inl 0) S ρ R A - x)
          ((Z.indicator 1 s - Z.indicator 1 t) * n s t) := by
  have hM : N.IsMorse := hN.isMorse (.inl 0)
  have := hM.finite
  have key {C : ℝ → ℝ → (ℝ × N.Slice → FormSpace) → ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
      (h : ∀ (ρ R : ℝ) (w v : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (τ : ℝ),
        C ρ R (pathForm w + τ • pathForm v) =
          clock ρ R fun t => S.function (w (ε * t + ε) + τ • v (ε * t + ε)))
      (hC : ∀ ρ R, ρ < R → N.bundle.cylinder.theory.IsCondition fun _ : Unit => C ρ R) :
      ∀ᶠ ρ : ℝ in atTop, ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ, ∀ s t,
        Q s t (fun u => C ρ R u - x) ((Z.indicator 1 s - Z.indicator 1 t) * n s t) := by
    suffices h2 : ∀ s t, ∀ᶠ ρ : ℝ in atTop, ∀ x ∈ Icc (ρ - 1) (ρ + 1), ∀ R > ρ,
        Q s t (fun u => C ρ R u - x) ((Z.indicator 1 s - Z.indicator 1 t) * n s t) from
      (eventually_all.2 fun s => eventually_all.2 (h2 s)).mono fun ρ h x hx R hR s t =>
        h s t x hx R hR
    intro s t
    obtain ⟨S₀, hS₀⟩ := hS t
    have h2 := eventually_of_isCut hε h hE hN hC hS₀ hZ (X := X s) (Q := Q s t) (n := n s t)
      (by rw [hX]; exact h0 s t) (h1 s t)
    rwa [hX] at h2
  filter_upwards [key (.inl rfl) (fun ρ R w v τ => rfl)
      fun ρ R hR => N.cylinder.isCondition_clock (k := .inr 0) S hR Unit,
    key (.inr rfl) (fun ρ R w v τ => rfl)
      fun ρ R hR => N.cylinder.isCondition_clock (k := .inl 0) S hR Unit] with ρ h2 h3 x hx R hR s t
    using ⟨h2 x hx R hR s t, h3 x hx R hR s t⟩

/-- **The numbers of trajectories** up to translation are those of the trajectories with clocks, if
the signs are those of the linearised equations which the velocities orient. -/
theorem isCount (hE : finrank ℝ E = 3) (hN : N.cylinder.IsRegularUpTo N.perturbation 1)
    (hS : ∀ t, ∃ S, N.IsClock S t) {o : N.Signs} (hi : ∀ x, (o x).IsInvariant)
    {X : N.CriticalClass → {B // N.term.IsCritical B}} (hX : ∀ s, ⟦X s⟧ = s) {β : Type*}
    {e : (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → β}
    {R : N.CriticalClass → N.CriticalClass → β → ℤ → Prop}
    (he : ∀ s t, ∀ a ∈ N.rigidTrajectories (X s) t, ∀ a' ∈ N.rigidTrajectories (X s) t,
      e a = e a' ↔ ∃ τ : ℝ, a' = fun θ => a (θ + τ))
    (hR : ∀ s t, ∀ a ∈ N.rigidTrajectories (X s) t, ∀ σ, IsVelocitySign (o (limits s t)) a σ →
      ∀ σ', R s t (e a) σ' ↔ σ' = -lineSign * σ) : IsCount o fun s t =>
        InstantonFloer.Closed.signedSum (e '' N.rigidTrajectories (X s) t) (R s t) := by
  have key {S Z} := eventually_forall_clock hE hN hS hX (Q := N.HasNumber o)
    (n := fun s t => InstantonFloer.Closed.signedSum (e '' N.rigidTrajectories (X s) t) (R s t))
    (fun s t f hf h0 => number_eq_zero_of_forall_ne hE (hN.isMorse (.inl 0)) hf h0 _)
    (fun s t f c hf hc => by
      have h1 := hc.hasNumber hE hN hf (o := o) (hi _) (he s t) (R := R s t)
        (by rw [hX]; exact hR s t)
      rwa [hX] at h1) (S := S) (Z := Z)
  exact ⟨fun hZ => (key hZ).mono fun ρ h x hx R hR s t => (h x hx R hR s t).1,
    fun hZ => (key hZ).mono fun ρ h x hx R hR s t => (h x hx R hR s t).2⟩

end FurtherProofs.Orbifold.SliceDatum
