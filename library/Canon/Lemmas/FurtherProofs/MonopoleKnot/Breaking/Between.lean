/-
Between two times where energy concentrates, monopole trajectories are near one pair.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldDistance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.FieldLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.BoundedGauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Displacement
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Drift

/-!
# Trajectories between two times of concentration

Inside a segment with little energy near each time a trajectory hardly moves, in all norms, if it is
bounded at one time.  So trajectories which converge near the one end of such segments, to a path
with a limit, are near this limit far from the ends.

## Main results

* `FurtherProofs.MonopoleKnot.IsMorse.exists_forall_near`,
  `FurtherProofs.MonopoleKnot.IsMorse.exists_forall_near'`: the limits from the left and from the
  right.
-/

open scoped Manifold ContDiff Topology
open Set Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  [ConnectedSpace Y] (hM : IsMorse he u q Ω)
include hu hu0 hq hM

/-- **Trajectories hardly move inside quiet segments** in a gauge where they are bounded. -/
theorem IsMorse.exists_fieldNorm_sub_le : ∃ η > 0, ∀ (k : ℕ) (R ε : ℝ), 0 < ε → ∃ S : ℝ, 0 ≤ S ∧
    ∀ (z : ℝ → MonopoleFloer.Field Y) (a b : ℝ),
    IsFlowIn he u q Ω (Icc (a - 2) (b + 3)) z → (∀ t ∈ Icc a b, localEnergy e z t ≤ η) →
    (∃ r ∈ Icc (a + S) (b - S), fieldNorm e (k + 2) (z r) ≤ R) →
    ∀ s ∈ Icc (a + S) (b - S), ∀ t ∈ Icc (a + S) (b - S), s ≤ t →
      fieldNorm e k (z t - z s) ≤ ε := by
  obtain ⟨η, hη, δ, hδ, C, hC⟩ := hM.exists_localEnergy_le hu hu0 hq
  obtain ⟨δ', hδ', hD⟩ := hM.exists_pathNormNat_velocity_le hu hu0 hq
  refine ⟨η, hη, fun k R ε hε => ?_⟩
  obtain ⟨η', hη', C', hC'⟩ := hD (k + 2) R
  obtain ⟨B, hB, hB'⟩ := exists_fieldNorm_le_pathNormNat he k
  set E := fun S : ℝ => |C| * (η + η) * Real.exp (-δ * S)
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul (|C| * (η + η))
    rwa [mul_zero] at h
  have hE' : Tendsto (fun S => B * (|C'| * √(E S)) * (2 / δ')) atTop (𝓝 0) := by
    have h := ((hE.sqrt.const_mul |C'|).const_mul B).mul_const (2 / δ')
    simpa using h
  obtain ⟨S, hS0, hS1, hS2⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((hE.eventually_le_const hη').and (hE'.eventually_le_const hε))).exists
  refine ⟨S, hS0, fun z a b hz hq' hR s hs t ht hst => ?_⟩
  have hab : a + S ≤ b - S := hs.1.trans hs.2
  have hv := MonopoleFloer.isSmoothFamily_timeDeriv hz.1.1 1
  have hη0 (r : ℝ) : 0 ≤ localEnergy e z r := intervalIntegral.integral_nonneg (by linarith)
    fun _ _ => sq_nonneg _
  have h1 : ∀ r ∈ Icc (a + S) (b - S), localEnergy e z r ≤ E S := by
    intro r hr
    have ha := hq' a ⟨le_rfl, by linarith⟩
    have hb := hq' b ⟨by linarith, le_rfl⟩
    refine (hC z a b hz hq' r ⟨by linarith [hr.1], by linarith [hr.2]⟩).trans ?_
    have h3 : Real.exp (-δ * (r - a)) ≤ Real.exp (-δ * S) := Real.exp_le_exp.2 (by nlinarith [hr.1])
    have h4 : Real.exp (-δ * (b - r)) ≤ Real.exp (-δ * S) := Real.exp_le_exp.2 (by nlinarith [hr.2])
    calc _ ≤ |C| * (η * Real.exp (-δ * S) + η * Real.exp (-δ * S)) := by
          refine mul_le_mul (le_abs_self C) (add_le_add ?_ ?_) ?_ (abs_nonneg C)
          · exact mul_le_mul ha h3 (Real.exp_pos _).le hη.le
          · exact mul_le_mul hb h4 (Real.exp_pos _).le hη.le
          · have := hη0 a
            have := hη0 b
            positivity
      _ = E S := by ring
  have h2 : ∀ r ∈ Icc (a + S) (b - S), fieldNorm e k (timeDeriv 1 z r) ≤ B * (|C'| * √(E S)) *
      (Real.exp (-δ' * (r - (a + S))) + Real.exp (-δ' * (b - S - r))) := by
    intro r hr
    have h3 := hC' z (a + S) (b - S) (hz.mono (Icc_subset_Icc (by linarith) (by linarith)))
      (fun r hr => (h1 r hr).trans hS1) hR r hr
    have hv' : IsSmoothFamily fun s => timeDeriv 1 z (r + s) := by
      simpa only [add_comm] using isSmoothFamily_shift hv r
    have h4 := hB' _ hv' 0 ⟨le_rfl, zero_le_one⟩
    rw [add_zero] at h4
    refine h4.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (((pathNormNat_succ_le he hv' (k + 1)).1.trans h3).trans ?_) hB
    rw [mul_assoc |C'|, mul_add √(E S)]
    refine mul_le_mul (le_abs_self C') (add_le_add ?_ ?_) (by positivity) (abs_nonneg C')
    · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (h1 _ ⟨le_rfl, hab⟩)) (Real.exp_pos _).le
    · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (h1 _ ⟨hab, le_rfl⟩)) (Real.exp_pos _).le
  set K := B * (|C'| * √(E S))
  have hK : 0 ≤ K := by positivity
  have hG (r : ℝ) : HasDerivAt (fun r => K * ((Real.exp (-δ' * (b - S - r)) -
      Real.exp (-δ' * (r - (a + S)))) / δ')) (K * (Real.exp (-δ' * (r - (a + S))) +
        Real.exp (-δ' * (b - S - r)))) r := by
    have h3 := (((hasDerivAt_id r).const_sub (b - S)).const_mul (-δ')).exp
    have h4 := (((hasDerivAt_id r).sub_const (a + S)).const_mul (-δ')).exp
    refine (((h3.sub h4).div_const δ').const_mul K).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hc : Continuous fun r => K * (Real.exp (-δ' * (r - (a + S))) +
      Real.exp (-δ' * (b - S - r))) := by fun_prop
  refine (fieldNorm_sub_le_integral_timeDeriv he k hz.1.1 hst).trans ?_
  refine (intervalIntegral.integral_mono_on hst
    ((continuous_fieldNorm_family he hv k).intervalIntegrable _ _) (hc.intervalIntegrable _ _)
      fun r hr => h2 r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hG r) (hc.intervalIntegrable _ _)]
  refine le_trans ?_ hS2
  have h3 : Real.exp (-δ' * (b - S - t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.2])
  have h4 : Real.exp (-δ' * (s - (a + S))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hs.1])
  rw [← mul_sub, ← sub_div]
  gcongr
  linarith [Real.exp_pos (-δ' * (b - S - s)), Real.exp_pos (-δ' * (t - (a + S)))]

/-- **A trajectory that comes near a pair** inside a quiet segment stays near it. -/
theorem IsMorse.exists_forall_fieldNorm_le : ∃ η > 0, ∀ x, IsSmoothField x → ∀ (k : ℕ) (ε : ℝ),
    0 < ε → ∃ S : ℝ, 0 ≤ S ∧ ∀ (z : ℝ → MonopoleFloer.Field Y) (a b : ℝ),
    IsFlowIn he u q Ω (Icc (a - 2) (b + 3)) z → (∀ t ∈ Icc a b, localEnergy e z t ≤ η) →
    ∀ r ∈ Icc (a + S) (b - S), fieldNorm e (k + 2) (z r - x) ≤ ε / 2 →
      ∀ t ∈ Icc (a + S) (b - S), fieldNorm e k (z t - x) ≤ ε := by
  obtain ⟨η, hη, h⟩ := hM.exists_fieldNorm_sub_le hu hu0 hq
  refine ⟨η, hη, fun x hx k ε hε => ?_⟩
  obtain ⟨S, hS, h1⟩ := h k (ε / 2 + fieldNorm e (k + 2) x) (ε / 2) (half_pos hε)
  refine ⟨S, hS, fun z a b hz hE r hr hx' t ht => ?_⟩
  have hs := isSmoothField_slice hz.1.1
  have h2 := fieldNorm_add_le he (k + 2) (x := z r - x) ⟨(hs r).1.sub hx.1, (hs r).2.sub hx.2⟩ hx
  rw [sub_add_cancel] at h2
  have h3 := h1 z a b hz hE ⟨r, hr, h2.trans (add_le_add_left hx' _)⟩
  have h4 : fieldNorm e k (z t - z r) ≤ ε / 2 := by
    rcases le_total r t with hrt | hrt
    · exact h3 r hr t ht hrt
    · exact (fieldNorm_sub_comm he (hs t) (hs r) k).trans_le (h3 t ht r hr hrt)
  have h5 := fieldNorm_sub_le he (hs t) (hs r) hx k
  linarith [fieldNorm_mono (e := e) (k.le_add_right 2) (z r - x)]

/-- **Between two times of concentration**: trajectories which converge near the left one, to a path
that tends to `x`, are near `x`. -/
theorem IsMorse.exists_forall_near : ∃ η > 0, ∀ (z : ℕ → ℝ → MonopoleFloer.Field Y) (τ : ℕ → ℝ)
    (w : ℝ → MonopoleFloer.Field Y) (x : MonopoleFloer.Field Y), (∀ n, IsSmoothFamily (z n)) →
    IsSmoothFamily w → IsSmoothField x → TendsToPath e (Ici 0) (fun n s => z n (τ n + s)) w →
    TendsToField e atTop w x → ∀ (R : ℝ) (k : ℕ) (ε : ℝ), 0 < ε → ∃ S : ℝ, ∀ᶠ n in atTop, ∀ b : ℝ,
    IsFlowIn he u q Ω (Icc (τ n + R - 2) (b + 3)) (z n) →
    (∀ t ∈ Icc (τ n + R) b, localEnergy e (z n) t ≤ η) →
      ∀ t ∈ Icc (τ n + S) (b - S), fieldNorm e k (z n t - x) ≤ ε := by
  obtain ⟨η, hη, h⟩ := hM.exists_forall_fieldNorm_le hu hu0 hq
  refine ⟨η, hη, fun z τ w x hz hw hx hlim hwx R k ε hε => ?_⟩
  obtain ⟨S, hS, h1⟩ := h x hx k ε hε
  have h2 := (tendsToField_iff he (isSmoothField_slice hw) hx).1 hwx (k + 2)
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨T, hT0, hT, hTx⟩ := ((eventually_ge_atTop 0).and
    ((eventually_ge_atTop (R + S)).and (h2.eventually_le_const hε'))).exists
  have hs (n : ℕ) : IsSmoothFamily fun s => z n (τ n + s) := by
    simpa only [add_comm] using isSmoothFamily_shift (hz n) (τ n)
  refine ⟨max S T, ?_⟩
  filter_upwards [hlim.eventually_fieldNorm_le he hs hw (a := T) (b := T + 1) hT0
    (by simp only [mem_Ici]; linarith) le_rfl (k + 2) hε'] with n hn b hb hE t ht
  have hS' := le_max_left S T
  have hT' := le_max_right S T
  refine h1 (z n) (τ n + R) b hb hE (τ n + T) ⟨by linarith, by linarith [ht.1, ht.2]⟩ ?_ t
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 := fieldNorm_sub_le he (isSmoothField_slice (hz n) (τ n + T))
    (isSmoothField_slice hw T) hx (k + 2)
  linarith [hn T ⟨le_rfl, by linarith⟩]

/-- The same for the right one of two times of concentration. -/
theorem IsMorse.exists_forall_near' : ∃ η > 0, ∀ (z : ℕ → ℝ → MonopoleFloer.Field Y) (τ : ℕ → ℝ)
    (w : ℝ → MonopoleFloer.Field Y) (x : MonopoleFloer.Field Y), (∀ n, IsSmoothFamily (z n)) →
    IsSmoothFamily w → IsSmoothField x → TendsToPath e (Iic 0) (fun n s => z n (τ n + s)) w →
    TendsToField e atBot w x → ∀ (R : ℝ) (k : ℕ) (ε : ℝ), 0 < ε → ∃ S : ℝ, ∀ᶠ n in atTop, ∀ a : ℝ,
    IsFlowIn he u q Ω (Icc (a - 2) (τ n - R + 3)) (z n) →
    (∀ t ∈ Icc a (τ n - R), localEnergy e (z n) t ≤ η) →
      ∀ t ∈ Icc (a + S) (τ n - S), fieldNorm e k (z n t - x) ≤ ε := by
  obtain ⟨η, hη, h⟩ := hM.exists_forall_fieldNorm_le hu hu0 hq
  refine ⟨η, hη, fun z τ w x hz hw hx hlim hwx R k ε hε => ?_⟩
  obtain ⟨S, hS, h1⟩ := h x hx k ε hε
  have h2 := (tendsToField_iff he (isSmoothField_slice hw) hx).1 hwx (k + 2)
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨T, hT0, hT, hTx⟩ := ((eventually_le_atBot 0).and
    ((eventually_le_atBot (-R - S)).and (h2.eventually_le_const hε'))).exists
  have hs (n : ℕ) : IsSmoothFamily fun s => z n (τ n + s) := by
    simpa only [add_comm] using isSmoothFamily_shift (hz n) (τ n)
  refine ⟨max S (-T), ?_⟩
  filter_upwards [hlim.eventually_fieldNorm_le he hs hw (a := T - 1) (b := T)
    (by simp only [mem_Iic]; linarith) hT0 (by linarith) (k + 2) hε'] with n hn a ha hE t ht
  have hS' := le_max_left S (-T)
  have hT' := le_max_right S (-T)
  refine h1 (z n) a (τ n - R) ha hE (τ n + T) ⟨by linarith [ht.1, ht.2], by linarith⟩ ?_ t
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h3 := fieldNorm_sub_le he (isSmoothField_slice (hz n) (τ n + T))
    (isSmoothField_slice hw T) hx (k + 2)
  linarith [hn T ⟨by linarith, le_rfl⟩]

end FurtherProofs.MonopoleKnot
