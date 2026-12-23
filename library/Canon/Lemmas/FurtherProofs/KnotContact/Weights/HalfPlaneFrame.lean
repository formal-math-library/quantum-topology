/-
Frames of quaternions over the half plane.
-/
import Canon.Lemmas.KnotContact.WeightUnique
import Canon.Lemmas.Quaternion.AdPair

/-!
# Quaternion frames over the half plane

Imaginary unit quaternions over the closed half plane, with a limit at infinity, are the conjugates
of `i` by a continuous field of unit quaternions with a limit at infinity.  If `p` and `p'` are
imaginary units that are not opposite, then `p' + p` conjugates `p` to `p'`.  High up the given
field is almost constant, and finitely many such steps bring it down to the whole half plane.

## Main results

* `KnotContact.exists_adPair_fst_eq`
-/

open Filter Metric Quaternion Set Topology
open scoped Quaternion

noncomputable section

namespace KnotContact

/-- The field `P` is conjugate to `i` by a field of non-zero quaternions with a non-zero limit at
infinity. -/
private def HasLift (i : ℍ[ℝ]) (P : ℂ → ℍ[ℝ]) : Prop :=
  ∃ (w : ℂ → ℍ[ℝ]) (w₀ : ℍ[ℝ]), Continuous w ∧ w₀ ≠ 0 ∧ Tendsto w (cocompact ℂ) (𝓝 w₀) ∧
    ∀ z, w z ≠ 0 ∧ w z * i = P z * w z

/-- A unit quaternion times its conjugate is `1`. -/
private theorem mul_star_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    (p : ℍ[ℝ]) * star (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- Every square root of minus one is conjugate to `i` by a non-zero quaternion. -/
private theorem exists_mul_imI_eq {a : ℍ[ℝ]} (ha : a * a = -1) :
    ∃ q : ℍ[ℝ], q ≠ 0 ∧ q * ⟨0, 1, 0, 0⟩ = a * q := by
  have key : ∀ i j : ℍ[ℝ], i * i = -1 → j * j = -1 → j * i = -i * j →
      ∃ q : ℍ[ℝ], q ≠ 0 ∧ q * i = a * q := by
    intro i j hi hj hij
    by_cases h : a + i = 0
    · refine ⟨j, fun h0 ↦ ?_, ?_⟩
      · rw [h0, mul_zero] at hj
        simp at hj
      · rw [eq_neg_of_add_eq_zero_left h]
        exact hij
    · refine ⟨a + i, h, ?_⟩
      rw [add_mul, mul_add, ha, hi]
      exact add_comm _ _
  have hi : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = -1 := by ext <;> simp
  have hj : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = -1 := by ext <;> simp
  have hij : (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ =
      -(⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ := by ext <;> simp
  exact key ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ hi hj hij

/-- Square roots of minus one have norm one. -/
private theorem norm_eq_one_of_sq {a : ℍ[ℝ]} (ha : a * a = -1) : ‖a‖ = 1 := by
  have h := congrArg norm ha
  rw [norm_mul, norm_neg, norm_one] at h
  nlinarith [norm_nonneg a]

/-- Two square roots of minus one that are not opposite have a non-zero sum. -/
private theorem add_ne_zero_of_dist_lt {a b : ℍ[ℝ]} (hb : b * b = -1) (h : dist a b < 2) :
    a + b ≠ 0 := fun h0 ↦ by
  rw [eq_neg_of_add_eq_zero_left h0, dist_eq_norm, ← neg_add', norm_neg, ← two_smul ℝ b,
    norm_smul, norm_eq_one_of_sq hb] at h
  norm_num at h

/-- A quaternion divided by its norm. -/
private theorem inv_norm_smul_mem {w : ℍ[ℝ]} (hw : w ≠ 0) : ‖w‖⁻¹ • w ∈ sphere (0 : ℍ[ℝ]) 1 := by
  simp [norm_smul, norm_ne_zero_iff.2 hw]

/-- It conjugates like the quaternion itself. -/
private theorem conj_eq_of_mul_eq {i a w : ℍ[ℝ]} (hw : w ≠ 0) (h : w * i = a * w) :
    ‖w‖⁻¹ • w * i * star (‖w‖⁻¹ • w) = a := by
  have hs := mul_star_sphere ⟨_, inv_norm_smul_mem hw⟩
  rw [smul_mul_assoc, h, ← mul_smul_comm, mul_assoc]
  exact (congrArg (a * ·) hs).trans (mul_one a)

/-- A lift moves along with the field. -/
private theorem HasLift.of_dist_lt {i : ℍ[ℝ]} {P P' : ℂ → ℍ[ℝ]} (h : HasLift i P)
    (hP : Continuous P) (hP' : Continuous P') (hsq : ∀ z, P z * P z = -1)
    (hsq' : ∀ z, P' z * P' z = -1) {a : ℍ[ℝ]} (hsa : a * a = -1)
    (ha : Tendsto P (cocompact ℂ) (𝓝 a)) (ha' : Tendsto P' (cocompact ℂ) (𝓝 a))
    (hd : ∀ z, dist (P' z) (P z) < 2) : HasLift i P' := by
  obtain ⟨w, w₀, hw, hw₀, hlim, hne⟩ := h
  refine ⟨fun z ↦ (P' z + P z) * w z, (a + a) * w₀, (hP'.add hP).mul hw,
    mul_ne_zero (add_ne_zero_of_dist_lt hsa (by simp)) hw₀, (ha'.add ha).mul hlim,
    fun z ↦ ⟨mul_ne_zero (add_ne_zero_of_dist_lt (hsq z) (hd z)) (hne z).1, ?_⟩⟩
  dsimp only
  rw [mul_assoc, (hne z).2, ← mul_assoc, ← mul_assoc, add_mul, mul_add, hsq, hsq', add_comm]

/-- **Square roots of minus one over the half plane lift to the unit quaternions.** -/
theorem exists_adPair_fst_eq {p : ℂ → ℍ[ℝ]} {a : ℍ[ℝ]} (hp : ContinuousOn p upperHalf)
    (hsq : ∀ z ∈ upperHalf, p z * p z = -1) (ha : Tendsto p farEnd (𝓝 a)) :
    ∃ (q : ℂ → sphere (0 : ℍ[ℝ]) 1) (q₀ : sphere (0 : ℍ[ℝ]) 1), Continuous q ∧
      Tendsto q farEnd (𝓝 q₀) ∧ ∀ z ∈ upperHalf, (adPair (q z)).1 = p z := by
  have := farEnd_neBot
  -- the maps of the plane to the half plane, up by `t`
  let F : ℝ → ℂ → ℂ := fun t z ↦ (z.re : ℂ) + ((|z.im| + t : ℝ) : ℂ) * Complex.I
  have hFc (t : ℝ) : Continuous (F t) := by fun_prop
  have hFim (t : ℝ) (z : ℂ) : (F t z).im = |z.im| + t := by simp [F]
  have hFre (t : ℝ) (z : ℂ) : (F t z).re = z.re := by simp [F]
  have hFU {t : ℝ} (ht : 0 ≤ t) (z : ℂ) : F t z ∈ upperHalf :=
    (add_nonneg (abs_nonneg _) ht).trans_eq (hFim t z).symm
  have hFn {t : ℝ} (ht : 0 ≤ t) (z : ℂ) : ‖z‖ ≤ ‖F t z‖ ∧ t ≤ ‖F t z‖ := by
    constructor
    · rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply, hFim,
        hFre]
      exact Real.sqrt_le_sqrt (by nlinarith [abs_nonneg z.im, abs_mul_abs_self z.im])
    · refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      rw [hFim]
      linarith [abs_nonneg z.im]
  have hFF {z : ℂ} (hz : z ∈ upperHalf) : F 0 z = z :=
    Complex.ext (hFre _ _) ((hFim _ _).trans (by rw [add_zero, abs_of_nonneg hz]))
  have hlim {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun z ↦ p (F t z)) (cocompact ℂ) (𝓝 a) := by
    refine ha.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 (.of_forall (hFU ht))⟩)
    rw [← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_atTop_mono (fun z ↦ (hFn ht z).1) tendsto_norm_cobounded_atTop
  have hc {t : ℝ} (ht : 0 ≤ t) : Continuous fun z ↦ p (F t z) :=
    hp.comp_continuous (hFc t) (hFU ht)
  have hsq' {t : ℝ} (ht : 0 ≤ t) (z : ℂ) := hsq _ (hFU ht z)
  have hsa : a * a = -1 := tendsto_nhds_unique (ha.mul ha) <| tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_far 0] with z hz using (hsq z hz.1).symm
  -- high up the field is almost constant
  obtain ⟨R, hR⟩ : ∃ R, ∀ t, 0 ≤ t → R < t → HasLift ⟨0, 1, 0, 0⟩ fun z ↦ p (F t z) := by
    have h := ha.eventually (ball_mem_nhds a two_pos)
    rw [farEnd, ← cobounded_eq_cocompact] at h
    obtain ⟨R, -, hR⟩ := ((hasBasis_cobounded_compl_closedBall (0 : ℂ)).inf_principal
      upperHalf).eventually_iff.1 h
    refine ⟨R, fun t ht ht' ↦ HasLift.of_dist_lt (P := fun _ ↦ a) ?_ continuous_const (hc ht)
      (fun _ ↦ hsa) (hsq' ht) hsa tendsto_const_nhds (hlim ht) fun z ↦ hR ⟨?_, hFU ht z⟩⟩
    · obtain ⟨q, hq, hqa⟩ := exists_mul_imI_eq hsa
      exact ⟨fun _ ↦ q, q, continuous_const, hq, tendsto_const_nhds, fun _ ↦ ⟨hq, hqa⟩⟩
    · simpa using ht'.trans_le (hFn ht z).2
  obtain ⟨δ, hδ, hδ'⟩ := uniformContinuous_iff.1
    ((hc le_rfl).uniformContinuous_of_tendsto_cocompact (hlim le_rfl)) 2 two_pos
  have key (n : ℕ) : ∀ t, 0 ≤ t → R < t + n * (δ / 2) →
      HasLift ⟨0, 1, 0, 0⟩ fun z ↦ p (F t z) := by
    induction n with
    | zero => exact fun t ht h ↦ hR t ht (by simpa using h)
    | succ n ih =>
      intro t ht h
      have ht' : 0 ≤ t + δ / 2 := by positivity
      refine (ih (t + δ / 2) ht' (by push_cast at h; linarith)).of_dist_lt (hc ht') (hc ht)
        (hsq' ht') (hsq' ht) hsa (hlim ht') (hlim ht) fun z ↦ ?_
      have := hδ' (a := F t z) (b := F (t + δ / 2) z) ?_
      · rwa [hFF (hFU ht z), hFF (hFU ht' z)] at this
      · have e : F t z - F (t + δ / 2) z = -((δ / 2 : ℝ) * Complex.I) := by
          simp only [F]
          push_cast
          ring
        rw [dist_eq_norm, e, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        exact half_lt_self hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (R / (δ / 2))
  obtain ⟨w, w₀, hw, hw₀, hwl, hwp⟩ := key n 0 le_rfl (by
    rwa [zero_add, ← div_lt_iff₀ (by positivity)])
  refine ⟨fun z ↦ ⟨‖w z‖⁻¹ • w z, inv_norm_smul_mem (hwp z).1⟩,
    ⟨‖w₀‖⁻¹ • w₀, inv_norm_smul_mem hw₀⟩,
    ((hw.norm.inv₀ fun z ↦ norm_ne_zero_iff.2 (hwp z).1).smul hw).subtype_mk _,
    tendsto_subtype_rng.2 (((hwl.norm.inv₀ (norm_ne_zero_iff.2 hw₀)).smul hwl).mono_left
      inf_le_left), fun z hz ↦ ?_⟩
  exact (conj_eq_of_mul_eq (hwp z).1 (hwp z).2).trans (congrArg p (hFF hz))

end KnotContact
