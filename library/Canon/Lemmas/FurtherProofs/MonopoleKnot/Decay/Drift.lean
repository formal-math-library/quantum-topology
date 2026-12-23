/-
A trajectory of monopoles stays bounded along a quiet segment.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Displacement
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Energy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.Slow

/-!
# Quiet segments in a fixed gauge

Along a segment of a trajectory with little energy near each time the velocity decays exponentially
away from the ends, in all norms, if the trajectory is bounded at one time of the segment.

## Main results

* `FurtherProofs.MonopoleKnot.fieldNorm_sub_le_pathNormNat`: the way of a path within one unit of
  time.
* `FurtherProofs.MonopoleKnot.IsMorse.exists_pathNormNat_velocity_le`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A function whose steps are bounded by those of a small function while it is at most one. -/
private theorem exists_near_le_one {f H : ℝ → ℝ} {a b s t : ℝ} (hs : s ∈ Icc a b) (h0 : f s = 0)
    (hH : ∀ t ∈ Icc a b, |H t| ≤ 1 / 2)
    (h : ∀ t, a ≤ t → t + 1 ≤ b → (f t ≤ 1 ∨ f (t + 1) ≤ 1) →
      |f (t + 1) - f t| ≤ H (t + 1) - H t) (ht : t ∈ Icc a b) :
    ∃ r ∈ Icc (t - 1) (t + 2), f r ≤ 1 := by
  have hs' := abs_le.1 (hH s hs)
  have h1 (n : ℕ) (hn : s + n ≤ b) : f (s + n) ≤ H (s + n) - H s := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      push_cast at hn ⊢
      have h2 := ih (by linarith)
      have h3 := abs_le.1 (hH (s + n) ⟨by linarith [hs.1, n.cast_nonneg (α := ℝ)], by linarith⟩)
      have h4 := h (s + n) (by linarith [hs.1, n.cast_nonneg (α := ℝ)]) (by linarith)
        (.inl (by linarith))
      rw [← add_assoc]
      linarith [le_abs_self (f (s + n + 1) - f (s + n))]
  have h1' (n : ℕ) (hn : a ≤ s - n) : f (s - n) ≤ H s - H (s - n) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      push_cast at hn ⊢
      have h2 := ih (by linarith)
      have h3 := abs_le.1 (hH (s - n) ⟨by linarith, by linarith [hs.2, n.cast_nonneg (α := ℝ)]⟩)
      have h5 : s - (n + 1) + 1 = s - n := by ring
      have h4 := h (s - (n + 1)) hn (by linarith [hs.2, n.cast_nonneg (α := ℝ)])
        (.inr (by rw [h5]; linarith))
      rw [h5] at h4
      linarith [neg_abs_le (f (s - n) - f (s - (n + 1)))]
  rcases le_total s t with hst | hst
  · have h2 := Nat.floor_le (sub_nonneg.2 hst)
    have h3 := Nat.lt_floor_add_one (t - s)
    have h4 := h1 ⌊t - s⌋₊ (by linarith [ht.2])
    have h5 := abs_le.1 (hH (s + ⌊t - s⌋₊) ⟨by linarith [hs.1, Nat.cast_nonneg (α := ℝ) ⌊t - s⌋₊],
      by linarith [ht.2]⟩)
    exact ⟨s + ⌊t - s⌋₊, ⟨by linarith, by linarith⟩, by linarith⟩
  · have h2 := Nat.floor_le (sub_nonneg.2 hst)
    have h3 := Nat.lt_floor_add_one (s - t)
    have h4 := h1' ⌊s - t⌋₊ (by linarith [ht.1])
    have h5 := abs_le.1 (hH (s - ⌊s - t⌋₊) ⟨by linarith [ht.1],
      by linarith [hs.2, Nat.cast_nonneg (α := ℝ) ⌊s - t⌋₊]⟩)
    exact ⟨s - ⌊s - t⌋₊, ⟨by linarith, by linarith⟩, by linarith⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

section Window

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

omit [T2Space Y] in
/-- **The way of a path within one unit of time** is bounded by the norm of the velocity. -/
theorem fieldNorm_sub_le_pathNormNat (k : ℕ) {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) {r s t : ℝ} (hr : r ∈ Icc t (t + 1)) (hs : s ∈ Icc t (t + 1)) :
    fieldNorm e k (z s - z r) ≤ pathNormNat e k fun s => timeDeriv 1 z (t + s) := by
  wlog hrs : r ≤ s
  · rw [fieldNorm_sub_comm he (isSmoothField_slice hz s) (isSmoothField_slice hz r)]
    exact this he k hz hs hr (le_of_not_ge hrs)
  have hc : Continuous fun τ => fieldNorm e k (timeDeriv 1 z τ) :=
    continuous_fieldNorm_family he (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) k
  refine (fieldNorm_sub_le_integral_timeDeriv he k hz hrs).trans
    ((intervalIntegral.integral_mono_interval hr.1 hrs hs.2
      (f := fun τ => fieldNorm e k (timeDeriv 1 z τ)) (ae_of_all _ fun τ => Real.sqrt_nonneg _)
      (hc.intervalIntegrable _ _)).trans ?_)
  have hc' : Continuous fun s => fieldNorm e k (timeDeriv 1 z (t + s)) :=
    hc.comp (continuous_const.add continuous_id)
  have h2 := integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict (Ioc (0 : ℝ) 1)) (f := fun _ => 1)
    (g := fun s => fieldNorm e k (timeDeriv 1 z (t + s))) (memLp_const 1)
    ((memLp_two_iff_integrable_sq hc'.aestronglyMeasurable).2
      ((hc'.pow 2).intervalIntegrable 0 1).1)
  have h3 := intervalIntegral.integral_comp_add_left (a := 0) (b := 1)
    (fun τ => fieldNorm e k (timeDeriv 1 z τ)) t
  rw [add_zero] at h3
  rw [← h3, intervalIntegral.integral_of_le zero_le_one]
  simp only [one_mul, one_pow, integral_const, smul_eq_mul, mul_one, sub_zero, Real.sqrt_one,
    measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le zero_le_one] at h2
  refine h2.trans (Real.sqrt_le_sqrt ?_)
  have h4 := Finset.single_le_sum (f := fun j => ∫ s in Icc (0 : ℝ) 1,
    fieldNorm e (k - j) (timeDeriv j (fun s => timeDeriv 1 z (t + s)) s) ^ 2)
    (fun j _ => integral_nonneg fun s => sq_nonneg _) (Finset.mem_range.2 (Nat.succ_pos k))
  refine Eq.trans_le ?_ h4
  simp [timeDeriv, integral_Icc_eq_integral_Ioc]

end Window

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {Ω : Set (MonopoleFloer.Field Y)}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  [ConnectedSpace Y] (hM : IsMorse he u q Ω)
include hu hu0 hq hM

/-- **A bounded gauge stays bounded along a quiet segment.** -/
theorem IsMorse.exists_pathNormNat_velocity_le : ∃ δ > 0, ∀ (k : ℕ) (R : ℝ), ∃ η > 0,
    ∃ C : ℝ, ∀ (z : ℝ → MonopoleFloer.Field Y) (a b : ℝ),
    IsFlowIn he u q Ω (Icc (a - 2) (b + 3)) z →
    (∀ t ∈ Icc a b, localEnergy e z t ≤ η) → (∃ s ∈ Icc a b, fieldNorm e k (z s) ≤ R) →
    ∀ t ∈ Icc a b, pathNormNat e k (fun s => timeDeriv 1 z (t + s)) ≤
      C * (√(localEnergy e z a) * Real.exp (-δ * (t - a)) +
        √(localEnergy e z b) * Real.exp (-δ * (b - t))) := by
  obtain ⟨η₀, hη₀, δ₀, hδ₀, C₀, h0⟩ := hM.exists_localEnergy_le hu hu0 hq
  refine ⟨δ₀ / 2, half_pos hδ₀, fun k R => ?_⟩
  obtain ⟨C₁, h1⟩ := exists_pathNormNat_velocity_le_localEnergy (he := he) hu hu0 hq k 1 (R + 1)
  set δ := δ₀ / 2 with hδ
  have hδ' : 0 < δ := half_pos hδ₀
  set C := |C₁| * √|C₀|
  have hC : 0 ≤ C := by positivity
  have hexp : 0 < 1 - Real.exp (-δ) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos hδ'))
  set K := C / (1 - Real.exp (-δ)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min η₀ (min 1 ((2 * (K + 1))⁻¹ ^ 2)), by positivity, C,
    fun z a b hz hE ⟨s, hs, hsR⟩ => ?_⟩
  have hab : a ≤ b := hs.1.trans hs.2
  set A := √(localEnergy e z a)
  set B := √(localEnergy e z b)
  have hbd {t : ℝ} (ht : t ∈ Icc a b) : √(localEnergy e z t) ≤ (2 * (K + 1))⁻¹ :=
    (Real.sqrt_le_sqrt ((hE t ht).trans ((min_le_right _ _).trans (min_le_right _ _)))).trans_eq
      (Real.sqrt_sq (by positivity))
  have hlow (t : ℝ) : 0 ≤ localEnergy e z t :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  -- the velocity at times near which the trajectory is bounded
  have hv {t : ℝ} (ht : t ∈ Icc a b) (hr : ∃ r ∈ Icc (t - 1) (t + 2), fieldNorm e k (z r) ≤ R + 1) :
      pathNormNat e k (fun s => timeDeriv 1 z (t + s)) ≤
        C * (A * Real.exp (-δ * (t - a)) + B * Real.exp (-δ * (b - t))) := by
    refine (h1 z t (hz.1.mono (Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])))
      ((hE t ht).trans ((min_le_right _ _).trans (min_le_left _ _))) hr).trans ?_
    have h2 := h0 z a b hz (fun t ht => (hE t ht).trans (min_le_left _ _)) t ht
    have h3 (x y : ℝ) (hx : 0 ≤ x) : x * Real.exp (-δ₀ * y) = (√x * Real.exp (-δ * y)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx, ← Real.exp_nat_mul, hδ]
      ring_nf
    rw [h3 _ _ (hlow a), h3 _ _ (hlow b)] at h2
    have h4 : 0 ≤ A * Real.exp (-δ * (t - a)) := by positivity
    have h5 : 0 ≤ B * Real.exp (-δ * (b - t)) := by positivity
    have h6 : localEnergy e z t ≤
        |C₀| * (A * Real.exp (-δ * (t - a)) + B * Real.exp (-δ * (b - t))) ^ 2 :=
      h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)))
    rw [mul_assoc]
    refine mul_le_mul (le_abs_self _) ((Real.sqrt_le_sqrt h6).trans_eq ?_) (Real.sqrt_nonneg _)
      (abs_nonneg _)
    rw [Real.sqrt_mul (abs_nonneg _), Real.sqrt_sq (by positivity)]
  have hsub (r r' : ℝ) : fieldNorm e k (z r - z s) ≤
      fieldNorm e k (z r - z r') + fieldNorm e k (z r' - z s) :=
    fieldNorm_sub_le he (isSmoothField_slice hz.1.1 r) (isSmoothField_slice hz.1.1 r')
      (isSmoothField_slice hz.1.1 s) k
  have hle {r : ℝ} (hr : fieldNorm e k (z r - z s) ≤ 1) : fieldNorm e k (z r) ≤ R + 1 := by
    have h2 := isSmoothField_slice hz.1.1 r
    have h3 := isSmoothField_slice hz.1.1 s
    have h4 := fieldNorm_add_le he k (x := z r - z s) ⟨h2.1.sub h3.1, h2.2.sub h3.2⟩ h3
    rw [sub_add_cancel] at h4
    linarith
  refine fun t ht => hv ht ((exists_near_le_one (f := fun r => fieldNorm e k (z r - z s))
    (H := fun t => K * (B * Real.exp (-δ * (b - t)) - A * Real.exp (-δ * (t - a)))) hs
    (by simpa using fieldNorm_smul he k (isSmoothField_slice hz.1.1 s) 0) (fun t ht => ?_)
    (fun t hta htb h => ?_) ht).imp fun r hr => ⟨hr.1, hle hr.2⟩)
  · have h2 : Real.exp (-δ * (b - t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.2])
    have h3 : Real.exp (-δ * (t - a)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [ht.1])
    have h4 := mul_le_mul (hbd (left_mem_Icc.2 hab)) h3 (Real.exp_nonneg _) (by positivity)
    have h5 := mul_le_mul (hbd (right_mem_Icc.2 hab)) h2 (Real.exp_nonneg _) (by positivity)
    have h6 : 0 ≤ A * Real.exp (-δ * (t - a)) := by positivity
    have h7 : 0 ≤ B * Real.exp (-δ * (b - t)) := by positivity
    rw [abs_mul, abs_of_nonneg hK0]
    refine (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩ :
      _ ≤ (2 * (K + 1))⁻¹ * 1) hK0).trans ?_
    rw [mul_one, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  · have h2 : pathNormNat e k (fun s => timeDeriv 1 z (t + s)) ≤
        C * (A * Real.exp (-δ * (t - a)) + B * Real.exp (-δ * (b - t))) :=
      hv ⟨hta, by linarith⟩ (h.elim (fun h => ⟨t, ⟨by linarith, by linarith⟩, hle h⟩)
        fun h => ⟨t + 1, ⟨by linarith, by linarith⟩, hle h⟩)
    have h3 := (fieldNorm_sub_le_pathNormNat he k hz.1.1 (r := t) (s := t + 1) (t := t)
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩).trans h2
    have h4 := hsub (t + 1) t
    have h5 := hsub t (t + 1)
    rw [fieldNorm_sub_comm he (isSmoothField_slice hz.1.1 t)
      (isSmoothField_slice hz.1.1 (t + 1))] at h5
    refine (abs_le.2 ⟨by linarith, by linarith⟩ : _ ≤ fieldNorm e k (z (t + 1) - z t)).trans
      (h3.trans ?_)
    have h6 : Real.exp (-δ * (t + 1 - a)) = Real.exp (-δ) * Real.exp (-δ * (t - a)) := by
      rw [← Real.exp_add]
      ring_nf
    have h7 : Real.exp (-δ * (b - t)) = Real.exp (-δ) * Real.exp (-δ * (b - (t + 1))) := by
      rw [← Real.exp_add]
      ring_nf
    have h8 : K * (1 - Real.exp (-δ)) = C := div_mul_cancel₀ _ hexp.ne'
    have h9 : 0 ≤ B * Real.exp (-δ * (b - (t + 1))) := by positivity
    rw [h6, h7, ← h8]
    have h10 := mul_nonneg (mul_nonneg hK0 hexp.le) (mul_nonneg hexp.le h9)
    linarith

end FurtherProofs.MonopoleKnot
