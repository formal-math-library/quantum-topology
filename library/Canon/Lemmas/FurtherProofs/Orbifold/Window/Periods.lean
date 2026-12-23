/-
The energy of gradient lines which come back soon.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Intervals
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.NearlyDoubleFlow
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Squares
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.FlowLines
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Meetings

/-!
# Gradient lines of short period

A gradient line of the Chern-Simons function which meets an isomorphic connection again after a
short time does so periodically, as long as it exists.  During two periods the Chern-Simons function
changes by a multiple of a fixed number.  So the line has much energy.

## Main result

* `FurtherProofs.Orbifold.TwinBundle.exists_le_integral_sliceEnergy`
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.InstantonKnot (formMap pathForm pathVelocity timeSlice)

noncomputable section

namespace FurtherProofs.Orbifold

/-- A function which has a positive integral over all intervals of a given length. -/
private theorem mul_le_integral {e : ℝ → ℝ} (he : Continuous e) (h0 : ∀ t, 0 ≤ e t) {r p δ : ℝ}
    (hp : 0 < p) (hpr : p ≤ r) (hδ : 0 ≤ δ)
    (h : ∀ s, -r ≤ s → s + p ≤ 0 → δ ≤ ∫ t in s..(s + p), e t) :
    δ * r ≤ 2 * p * ∫ t in (-r)..0, e t := by
  set n := ⌊r / p⌋₊
  have h1 : 1 ≤ n := Nat.le_floor (by rwa [Nat.cast_one, one_le_div hp])
  have h2 : n * p ≤ r := (le_div_iff₀ hp).1 (Nat.floor_le (div_nonneg (hp.le.trans hpr) hp.le))
  have h3 : r < (n + 1) * p := (div_lt_iff₀ hp).1 (Nat.lt_floor_add_one _)
  have hi (a b : ℝ) : IntervalIntegrable e volume a b := he.intervalIntegrable a b
  have h4 : n * δ ≤ ∫ t in (-r)..(-r + n * p), e t := by
    have h5 := intervalIntegral.sum_integral_adjacent_intervals (f := e) (μ := volume) (n := n)
      (a := fun k => -r + k * p) fun k _ => hi _ _
    rw [Nat.cast_zero, zero_mul, add_zero] at h5
    rw [← h5, ← nsmul_eq_mul, ← Finset.card_range n, ← Finset.sum_const, Finset.card_range]
    refine Finset.sum_le_sum fun k hk => ?_
    have h6 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Finset.mem_range.1 hk
    push_cast at h6 ⊢
    have h7 := h (-r + k * p) (by nlinarith [k.cast_nonneg (α := ℝ)]) (by nlinarith)
    rwa [show -r + k * p + p = -r + (k + 1) * p by ring] at h7
  have h5 : ∫ t in (-r)..(-r + n * p), e t ≤ ∫ t in (-r)..0, e t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-r) (-r + n * p)) (hi _ 0)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 t)
  have h6 : (1 : ℝ) ≤ n := by exact_mod_cast h1
  nlinarith [mul_nonneg hδ hp.le]

section Line

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {α β : ℝ}
  (ha : (0 : SliceTerm F).IsFlowLine (Icc α β) a)
include ha

/-- A gradient line which meets an isomorphic connection again has a period, up to a gauge
transformation. -/
private theorem exists_gaugeTransform_eq {Φ : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hΦ : F.IsBundleMap F (.refl N) Φ 1 c) {t t' : ℝ}
    (ht : t ∈ Icc α β) (ht' : t' ∈ Icc α β)
    (h : ∀ x, a t x = formMap 1 (Φ x).symm (a t' x) + c x) :
    ∃ u ∈ F.gaugeGroup, ∀ s ∈ Icc α β, s + 2 * (t' - t) ∈ Icc α β →
      F.gaugeTransform u (a (s + 2 * (t' - t))) = a s := by
  have hc : F.forms.IsSmooth c :=
    MetricBundle.isSmooth_iff.2 fun x => hΦ.isSmoothAt_shift (mem_univ x)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuous_norm.continuousOn
  let k : F.IsTurn F Φ c := ⟨hΦ, C, fun x => (norm_norm (c x)).symm.trans_le (hC x trivial)⟩
  obtain ⟨G, hG, -, -, hGa⟩ := hΦ.exists_carry (S := 0) (S' := 0) fun _ _ _ _ _ => rfl
  have hGk (A B) : G A = B ↔ k.carry B = A := (hG A B).trans
    ⟨fun h => funext fun x => (h x).symm, fun h x => congrFun h.symm x⟩
  have h1 {s : ℝ} (hs : s ∈ Icc α β) (hs' : s + (t' - t) ∈ Icc α β) :
      k.carry (a (s + (t' - t))) = a s := by
    refine (hGk _ _).1 (((hGa _ a (ha.mono inter_subset_left)).1.eqOn_of_eq
      (s := Icc α β ∩ (· + (t' - t)) ⁻¹' Icc α β) ?_
        ((ha.comp_add (t' - t)).mono inter_subset_right) (t₀ := t) ⟨ht, ?_⟩ ?_) ⟨hs, hs'⟩)
    · exact ordConnected_Icc.inter (ordConnected_Icc.preimage_mono fun _ _ h => by linarith)
    · rwa [mem_preimage, add_sub_cancel]
    · rw [add_sub_cancel]
      exact (hG _ _).2 h
  obtain ⟨v, hv, hvΦ⟩ := F.mul_self_mem_innerAutomorphisms ⟨c, hΦ⟩
  obtain ⟨d, k', hk'⟩ := k.exists_mul k
  refine ⟨v, hv, fun s hs hs' => ?_⟩
  have h2 : s + (t' - t) ∈ Icc α β := by
    constructor <;> rcases hs with ⟨h3, h4⟩ <;> rcases hs' with ⟨h5, h6⟩ <;> linarith
  rw [k'.gaugeTransform_eq_carry hv (fun x q => ?_) (ha.isConnectionPath.isConnection _), hk',
    ← h1 hs h2, ← h1 h2 (by rwa [add_assoc, ← two_mul])]
  · rw [add_assoc, ← two_mul]
  · refine (LinearIsometryEquiv.symm_apply_eq _).2 ?_
    rw [hvΦ]
    simp [mul_assoc, QuaternionBundle.ne_zero_of_mem_gaugeGroup hv x]

/-- A gradient line which is not constant has energy at all times. -/
private theorem sliceEnergy_pos {t₀ : ℝ} (ht₀ : t₀ ∈ Icc α β)
    (h0 : ¬(0 : SliceTerm F).IsCritical (a t₀)) {s : ℝ} (hs : s ∈ Icc α β) :
    0 < F.sliceEnergy (pathForm a) s := by
  refine (F.sliceEnergy_nonneg _ _).lt_of_ne' fun h => h0 ?_
  rw [ha.isSolutionOn.sliceEnergy_eq hs] at h
  have h1 := ((0 : SliceTerm F).isConnection_gradient
    (ha.isConnectionPath.isConnection s)).1.continuous_norm.pow 2
  have h2 := (h1.ae_eq_iff_eq T.volume continuous_zero).1 ((integral_eq_zero_iff_of_nonneg
    (fun _ => sq_nonneg _) (h1.integrable_of_hasCompactSupport (.of_compactSpace _))).1 h)
  have h3 : (0 : SliceTerm F).IsCritical (a s) := SliceTerm.isCritical_iff _ |>.2
    ⟨ha.isConnectionPath.isConnection s, fun x =>
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (congrFun h2 x))⟩
  have h4 : (0 : SliceTerm F).IsFlowLine (Icc α β) fun _ => a s := ⟨h3.1.path, fun t _ x => by
    rw [((0 : SliceTerm F).isCritical_iff.1 h3).2, neg_zero]
    exact hasDerivAt_const t _⟩
  exact (ha.eqOn_of_eq ordConnected_Icc h4 hs rfl ht₀).symm ▸ h3

/-- During a period a gradient line which is not constant has much energy. -/
private theorem le_integral_sliceEnergy [IsNearlyDouble I N] {t₀ : ℝ} (ht₀ : t₀ ∈ Icc α β)
    (h0 : ¬(0 : SliceTerm F).IsCritical (a t₀)) {u : N → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) {s p : ℝ}
    (hp : 0 < p) (hs : s ∈ Icc α β) (hs' : s + p ∈ Icc α β)
    (h : F.gaugeTransform u (a s) = a (s + p) ∨ F.gaugeTransform u (a (s + p)) = a s) :
    Real.pi ^ 2 / 2 ≤ ∫ t in s..(s + p), F.sliceEnergy (pathForm a) t := by
  have hc := ha.isConnectionPath.isConnection
  obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * F.chernSimonsDifference (a s) (a (s + p)) = m := by
    obtain h | h := h
    · obtain ⟨m, hm, -⟩ := (0 : SliceTerm F).exists_isSliceFlow_gaugeTransform (hc s) hu
      exact ⟨m, h ▸ hm⟩
    · obtain ⟨m, hm, -⟩ := (0 : SliceTerm F).exists_isSliceFlow_gaugeTransform (hc (s + p)) hu
      have h1 := QuaternionBundle.chernSimonsDifference_add (hc s) (hc (s + p)) (hc s)
      rw [QuaternionBundle.chernSimonsDifference_self] at h1
      rw [h] at hm
      exact ⟨-m, by push_cast; linarith⟩
  have h1 := (ha.isSolutionOn.mono (Icc_subset_Icc hs.1 hs'.2)).intervalCharge_eq
    (by linarith : s ≤ s + p)
  rw [ha.isConnectionPath.isConnection_pathForm.intervalCharge_eq] at h1
  have h2 : 0 < ∫ t in s..(s + p), F.sliceEnergy (pathForm a) t :=
    intervalIntegral.integral_pos (by linarith)
      ha.isConnectionPath.isConnection_pathForm.continuous_sliceEnergy.continuousOn
        (fun t _ => F.sliceEnergy_nonneg _ t)
          ⟨s, ⟨le_rfl, by linarith⟩, sliceEnergy_pos ha ht₀ h0 hs⟩
  have h3 : 0 < Real.pi ^ 2 := by positivity
  have h4 : ∫ t in s..(s + p), F.sliceEnergy (pathForm a) t = Real.pi ^ 2 / 2 * m := by
    have h5 : (Real.pi ^ 2)⁻¹ * ((∫ t in s..(s + p), F.sliceEnergy (pathForm a) t) + (0 - 0)) =
      F.chernSimonsDifference (a s) (a (s + p)) := h1.symm
    rw [← hm, ← h5]
    field_simp
    ring
  rw [h4] at h2 ⊢
  have h5 : (1 : ℝ) ≤ m := by exact_mod_cast (pos_iff_pos_of_mul_pos h2).1 (by positivity)
  nlinarith

end Line

open RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [IsNearlyDouble (𝓡 3) X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U}
  {e : OrientedFrame o} {R : Set X}

/-- **Gradient lines of short period have much energy.** -/
theorem TwinBundle.exists_le_integral_sliceEnergy (hU : IsFull U) (hR : IsOpen R)
    (hR' : IsPreconnected R) {x : U} (hx : x.1.1 ∈ R) : ∃ c > 0, ∀ (Y : TwinBundle T e R)
      {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {r L t t' : ℝ}, 0 < L → 2 * L ≤ r →
      Y.bundle.IsConnectionPath a → (∀ s ∈ Ioo (-r) (L + r), ∀ x,
        pathVelocity a s x = -(0 : SliceTerm Y.bundle).gradient (a s) x) →
      ¬(0 : SliceTerm Y.bundle).IsCritical (a 0) → t ∈ Icc 0 L → t' ∈ Icc 0 L → t ≠ t' →
      Y.bundle.IsIrreducibleOver R (a t) →
      IsTwin e {y : U | y.1.1 ∈ R} x 1 (Y.trivialization.connection (a t))
        (Y.trivialization.connection (a t')) →
          c * r ≤ L * ∫ s in (-r)..0, Y.bundle.sliceEnergy (pathForm a) s := by
  refine ⟨Real.pi ^ 2 / 8, by positivity, fun Y a r L t t' hL hr ha hv h0 ht ht' htt' hi htw => ?_⟩
  have hf : (0 : SliceTerm Y.bundle).IsFlowLine (Icc (-r) (L + r)) a := by
    refine ⟨ha, fun s hs x => ?_⟩
    have hd {f : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hf : Y.bundle.IsConnectionPath f) (s : ℝ) :
        DifferentiableAt ℝ (fun t => f t x) s :=
      (MetricBundle.hasDerivAt_cylinder (hf.isSmooth.isDiffAt (s, x))).differentiableAt
    have hc {f : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hf : Y.bundle.IsConnectionPath f) :
        Continuous fun t => f t x := continuous_iff_continuousAt.2 fun s => (hd hf s).continuousAt
    have h1 := closure_minimal (fun s hs => hv s hs x) (isClosed_eq (hc ha.velocity)
      (hc ((0 : SliceTerm Y.bundle).isConnectionPath_gradient ha)).neg)
    rw [closure_Ioo (by linarith)] at h1
    exact (hd ha s).hasDerivAt.congr_deriv (h1 hs)
  have hL' : Icc 0 L ⊆ Icc (-r) (L + r) := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨Φ, c, hΦ, h1, -⟩ := Y.exists_isBundleMap hU hR hR' hx (ha.isConnection t)
    (ha.isConnection t') hi htw
  obtain ⟨u, hu, h2⟩ := exists_gaugeTransform_eq hf hΦ (hL' ht) (hL' ht') h1
  set p := 2 * |t' - t|
  have hp : 0 < p := mul_pos two_pos (abs_pos.2 (sub_ne_zero.2 htt'.symm))
  have hpL : p ≤ 2 * L := by
    have h3 : |t' - t| ≤ L :=
      abs_sub_le_iff.2 ⟨by linarith [ht.1, ht'.2], by linarith [ht'.1, ht.2]⟩
    linarith
  have h3 := mul_le_integral ha.isConnection_pathForm.continuous_sliceEnergy
    (Y.bundle.sliceEnergy_nonneg _) hp (hpL.trans hr) (by positivity : 0 ≤ Real.pi ^ 2 / 2)
    fun s hs hs' => by
      have hsI : s ∈ Icc (-r) (L + r) := ⟨hs, by linarith⟩
      have hsI' : s + p ∈ Icc (-r) (L + r) := ⟨by linarith, by linarith⟩
      refine le_integral_sliceEnergy hf (hL' ⟨le_rfl, hL.le⟩) h0 hu hp hsI hsI' ?_
      obtain h | h := abs_choice (t' - t)
      · have h4 : p = 2 * (t' - t) := congrArg (2 * ·) h
        rw [h4] at hsI' ⊢
        exact .inr (h2 s hsI hsI')
      · have h4 : s + p + 2 * (t' - t) = s := by
          rw [show p = 2 * -(t' - t) from congrArg (2 * ·) h]
          ring
        have h5 := h2 (s + p) hsI' (h4.symm ▸ hsI)
        rw [h4] at h5
        exact .inl h5
  have h4 : 0 ≤ ∫ s in (-r)..0, Y.bundle.sliceEnergy (pathForm a) s :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => Y.bundle.sliceEnergy_nonneg _ s
  nlinarith

end FurtherProofs.Orbifold
