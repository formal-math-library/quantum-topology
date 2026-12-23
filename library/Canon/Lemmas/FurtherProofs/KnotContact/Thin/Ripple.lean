/-
Small waves on the strands of a thin knot.
-/
import Canon.Lemmas.Braid.ConfLoop.Discretise
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Strands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Small waves

Any strands become wavy by small waves of a high frequency, wherever the waves begin, and these do
not change the homotopy class of the loop of configurations.  Strands in general position at the
rational angles become sliced.

## Main results

* `KnotContact.Thin.exists_isWavy`, `KnotContact.Thin.exists_isSliced`
* `KnotContact.Thin.confHomotopic_ripple`
-/

open Filter
open scoped ContDiff Topology

namespace KnotContact.Thin

open Braid

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- Continuous functions of the angle that are permuted by a full turn are bounded. -/
theorem exists_forall_abs_le {ι : Type*} [Finite ι] {σ : Equiv.Perm ι} {g : ι → ℝ → ℝ}
    (hg : ∀ i, Continuous (g i)) (hs : ∀ i θ, g i (θ + 2 * Real.pi) = g (σ i) θ) :
    ∃ C, ∀ i θ, |g i θ| ≤ C := by
  have h1 (i : ι) : ∃ C, ∀ θ ∈ Set.Icc 0 (2 * Real.pi), |g i θ| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg i).continuousOn
    exact ⟨C, hC⟩
  choose C hC using h1
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  refine ⟨B, fun i θ => forall_of_forall_Ico_single (π := σ) (P := fun i θ => |g i θ| ≤ B)
    (fun i θ => by rw [hs]) (fun θ hθ i => ?_) θ i⟩
  exact (hC i θ (Set.Ico_subset_Icc_self hθ)).trans (hB ⟨i, rfl⟩)

/-- At each angle the strands may be scaled and moved, and the angle may be reparametrised. -/
theorem isConfLoop_wave (h : IsConfLoop ρ r z) {β γ R τ : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hγ : ContDiff ℝ ∞ γ) (hR : ContDiff ℝ ∞ R) (hτ : ContDiff ℝ ∞ τ)
    (hβs : ∀ θ, β (θ + 2 * Real.pi) = β θ) (hγs : ∀ θ, γ (θ + 2 * Real.pi) = γ θ)
    (hRs : ∀ θ, R (θ + 2 * Real.pi) = R θ) (hτs : ∀ θ, τ (θ + 2 * Real.pi) = τ θ + 2 * Real.pi)
    (hR0 : ∀ θ, R θ ≠ 0) (hpos : ∀ i θ, 0 < β θ + R θ * r i (τ θ)) :
    IsConfLoop ρ (fun i θ => β θ + R θ * r i (τ θ)) (fun i θ => γ θ + R θ * z i (τ θ)) where
  contDiff_r i := hβ.add (hR.mul ((h.contDiff_r i).comp hτ))
  contDiff_z i := hγ.add (hR.mul ((h.contDiff_z i).comp hτ))
  pos := hpos
  inj θ i j hr hz := h.inj (τ θ) i j (mul_left_cancel₀ (hR0 θ) (add_left_cancel hr))
    (mul_left_cancel₀ (hR0 θ) (add_left_cancel hz))
  shift_r i θ := by rw [hβs, hRs, hτs, h.shift_r]
  shift_z i θ := by rw [hγs, hRs, hτs, h.shift_z]

theorem cos_two_mul_add_pi (m : ℕ) (θ : ℝ) :
    Real.cos (2 * m * (θ + Real.pi)) = Real.cos (2 * m * θ) :=
  (congrArg Real.cos (by ring)).trans (Real.cos_add_nat_mul_two_pi _ m)

theorem sin_four_mul_add_pi (m : ℕ) (θ : ℝ) :
    Real.sin (4 * m * (θ + Real.pi)) = Real.sin (4 * m * θ) :=
  (congrArg Real.sin (by push_cast; ring)).trans (Real.sin_add_nat_mul_two_pi _ (2 * m))

theorem sin_two_mul_add_pi (m : ℕ) (θ : ℝ) :
    Real.sin (2 * m * (θ + Real.pi)) = Real.sin (2 * m * θ) :=
  (congrArg Real.sin (by ring)).trans (Real.sin_add_nat_mul_two_pi _ m)

theorem add_two_pi (θ : ℝ) : θ + 2 * Real.pi = θ + Real.pi + Real.pi := by ring

/-- Small waves do not change the homotopy class of a loop of configurations, for a given bound of
the radii. -/
theorem confHomotopic_ripple_of_lt (h : IsConfLoop ρ r z) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr : ∀ i θ, r₀ ≤ r i θ) {a b : ℝ} {m : ℕ} (ha : 2 * |a| < m) (hb : 4 * |b| / r₀ < m) :
    ConfHomotopic ρ r z (ripple m a b r) (ripple m a 0 z) := by
  have hm : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) ha
  refine ⟨fun u i θ => u * (b / m) * Real.cos (2 * m * θ) +
    (1 + u * (a / m) * Real.cos (2 * m * θ)) * r i (θ - u * (Real.sin (4 * m * θ) / (4 * m))),
    fun u i θ => 0 + (1 + u * (a / m) * Real.cos (2 * m * θ)) *
      z i (θ - u * (Real.sin (4 * m * θ) / (4 * m))), fun i => ?_, fun i => ?_, fun u hu => ?_,
    ?_, ?_, ?_, ?_⟩
  · have := h.contDiff_r i
    fun_prop
  · have := h.contDiff_z i
    fun_prop
  · have hle (c θ : ℝ) : |u * (c / m) * Real.cos (2 * m * θ)| ≤ |c| / m := by
      rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hu.1, abs_of_pos hm]
      refine (mul_le_of_le_one_right (mul_nonneg hu.1 (by positivity))
        (Real.abs_cos_le_one _)).trans ?_
      exact mul_le_of_le_one_left (by positivity) hu.2
    have hR (θ : ℝ) : 1 / 2 ≤ 1 + u * (a / m) * Real.cos (2 * m * θ) := by
      have h1 := (abs_le.1 (hle a θ)).1
      have h2 : |a| / m ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hm two_pos]
        linarith
      linarith
    refine isConfLoop_wave h (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun θ => ?_) (fun θ => rfl) (fun θ => ?_) (fun θ => ?_)
      (fun θ => (lt_of_lt_of_le (by norm_num) (hR θ)).ne') fun i θ => ?_
    · simp only [add_two_pi, cos_two_mul_add_pi]
    · simp only [add_two_pi, cos_two_mul_add_pi]
    · simp only [add_two_pi, sin_four_mul_add_pi]
      ring
    · have h1 := (abs_le.1 (hle b θ)).1
      have h2 : |b| / m < r₀ / 4 := by
        rw [div_lt_div_iff₀ hm four_pos]
        rw [div_lt_iff₀ hr₀] at hb
        linarith
      have h3 := mul_le_mul (hR θ) (hr i (θ - u * (Real.sin (4 * m * θ) / (4 * m)))) hr₀.le
        (by linarith [hR θ])
      linarith
  · simp
  · simp
  · funext i θ
    simp [ripple]
  · funext i θ
    simp [ripple]

/-- Small waves do not change the homotopy class of a loop of configurations. -/
theorem confHomotopic_ripple (h : IsConfLoop ρ r z) (a b : ℝ) :
    ∀ᶠ m : ℕ in atTop, ConfHomotopic ρ r z (ripple m a b r) (ripple m a 0 z) := by
  obtain ⟨r₀, hr₀, hr⟩ := h.exists_pos_le
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * |a|),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (4 * |b| / r₀)] with m ha hb
  exact confHomotopic_ripple_of_lt h hr₀ hr ha hb

theorem hasDerivAt_sin_two_mul (m : ℕ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Real.sin (2 * m * θ)) (Real.cos (2 * m * θ) * (2 * m)) θ := by
  simpa using (hasDerivAt_id θ).const_mul (2 * m : ℝ) |>.sin

/-- A function whose derivative is `sin (2 m θ)` times a negative function is a wave. -/
theorem isWave_of_hasDerivAt {m : ℕ} (hm : 0 < m) {f g : ℝ → ℝ}
    (hf : ∀ θ, HasDerivAt f (Real.sin (2 * m * θ) * g θ) θ) (hg : Differentiable ℝ g)
    (h0 : ∀ θ, g θ < 0) : IsWave m f where
  deriv_mul_neg θ hθ := by
    rw [(hf θ).deriv, mul_right_comm]
    exact mul_neg_of_pos_of_neg (mul_self_pos.2 hθ) (h0 θ)
  deriv_deriv_mul_neg θ hθ := by
    have h1 : deriv f = fun θ => Real.sin (2 * m * θ) * g θ := funext fun θ => (hf θ).deriv
    have h2 : 0 < Real.cos (2 * m * θ) * Real.cos (2 * m * θ) := by
      have := Real.sin_sq_add_cos_sq (2 * m * θ)
      rw [hθ] at this
      nlinarith
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    rw [h1, ((hasDerivAt_sin_two_mul m θ).fun_mul (hg θ).hasDerivAt).deriv, hθ]
    nlinarith [mul_pos (mul_pos h2 hm') (neg_pos.2 (h0 θ))]

/-- The derivative of a function with small waves. -/
theorem hasDerivAt_ripple {m : ℕ} (hm : 0 < m) (a b : ℝ) {f : Fin n → ℝ → ℝ} {i : Fin n}
    (hf : Differentiable ℝ (f i)) (θ : ℝ) :
    HasDerivAt (ripple m a b f i) (Real.sin (2 * m * θ) * (-2 * b -
      2 * a * f i (θ - Real.sin (4 * m * θ) / (4 * m)) + 2 * (1 + a / m * Real.cos (2 * m * θ)) *
        Real.sin (2 * m * θ) * deriv (f i) (θ - Real.sin (4 * m * θ) / (4 * m)))) θ := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h1 : HasDerivAt (fun θ : ℝ => Real.cos (2 * m * θ)) (-Real.sin (2 * m * θ) * (2 * m)) θ := by
    simpa using ((hasDerivAt_id θ).const_mul (2 * m : ℝ)).cos
  have h2 : HasDerivAt (fun θ : ℝ => θ - Real.sin (4 * m * θ) / (4 * m))
      (2 * Real.sin (2 * m * θ) ^ 2) θ := by
    refine ((hasDerivAt_id θ).fun_sub
      (((hasDerivAt_id θ).const_mul (4 * m : ℝ)).sin.div_const (4 * m))).congr_deriv ?_
    have e : 4 * m * θ = 2 * (2 * m * θ) := by ring
    simp only [id_eq, mul_one]
    rw [e, Real.cos_two_mul, Real.cos_sq']
    field_simp
    ring
  refine ((h1.const_mul (b / m)).fun_add (((h1.const_mul (a / m)).const_add 1).fun_mul
    ((hf _).hasDerivAt.comp θ h2))).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

private theorem abs_div_mul_cos_le {a : ℝ} {m : ℕ} (h : 2 * |a| < m) (θ : ℝ) :
    |a / m * Real.cos (2 * m * θ)| ≤ 1 / 2 := by
  have hm : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) h
  rw [abs_mul, abs_div, abs_of_pos hm]
  refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
  rw [div_le_div_iff₀ hm two_pos]
  linarith

/-- Strands with small waves are wavy, for given bounds of the strands. -/
theorem isWavy_ripple (h : IsConfLoop ρ r z) {a B C δ : ℝ} {m : ℕ}
    (hconf : IsConfLoop ρ (ripple m a (a ^ 2) r) (ripple m a 0 z)) (hδ : 0 < δ)
    (hδs : ∀ θ i j, i ≠ j → δ ≤ |r i θ - r j θ| ∨ δ ≤ |z i θ - z j θ|)
    (hB : ∀ i θ, |deriv (r i) θ| ≤ B) (hC : ∀ i j θ,
      |(r i θ - r j θ) * (deriv (r i) θ - deriv (r j) θ) +
        (z i θ - z j θ) * (deriv (z i) θ - deriv (z j) θ)| ≤ C)
    (ha1 : 1 + 2 * |B| ≤ a) (haC : 4 * |C| < a * δ ^ 2) (ham : 2 * |a| < m) :
    IsWavy m ρ (ripple m a (a ^ 2) r) (ripple m a 0 z) := by
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) ham
  have hm : 0 < m := Nat.cast_pos.1 hm0
  have hdr (i : Fin n) := (contDiff_infty_iff_deriv.1 (h.contDiff_r i)).2
  have hdz (i : Fin n) := (contDiff_infty_iff_deriv.1 (h.contDiff_z i)).2
  have hrd (i : Fin n) : Differentiable ℝ (r i) := (h.contDiff_r i).differentiable (by simp)
  have hzd (i : Fin n) : Differentiable ℝ (z i) := (h.contDiff_z i).differentiable (by simp)
  have hrd' (i : Fin n) : Differentiable ℝ (deriv (r i)) := (hdr i).differentiable (by simp)
  have hzd' (i : Fin n) : Differentiable ℝ (deriv (z i)) := (hdz i).differentiable (by simp)
  have hr (i : Fin n) (θ : ℝ) := hasDerivAt_ripple hm a (a ^ 2) (hrd i) θ
  have hz (i : Fin n) (θ : ℝ) := hasDerivAt_ripple hm a 0 (hzd i) θ
  have hR := abs_div_mul_cos_le ham
  have hRs (θ c : ℝ) {x : ℝ} (hx : |x| ≤ c) :
      |2 * (1 + a / m * Real.cos (2 * m * θ)) * Real.sin (2 * m * θ) * x| ≤ 3 * c := by
    have h1 := abs_le.1 (hR θ)
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (1 + a / m * Real.cos (2 * m * θ)))]
    refine mul_le_mul ?_ hx (abs_nonneg x) (by norm_num)
    exact (mul_le_of_le_one_right (by linarith) (Real.abs_sin_le_one _)).trans (by linarith)
  set τ : ℝ → ℝ := fun θ => θ - Real.sin (4 * m * θ) / (4 * m)
  have hτ (θ : ℝ) : θ - Real.sin (4 * m * θ) / (4 * m) = τ θ := rfl
  have hτπ (θ : ℝ) : τ (θ + Real.pi) = τ θ + Real.pi := by
    simp only [τ, sin_four_mul_add_pi]
    ring
  have hτd : Differentiable ℝ τ := by fun_prop
  refine { hconf with
    deriv_r := fun i θ hθ => by rw [(hr i θ).deriv, hθ, zero_mul]
    deriv_z := fun i θ hθ => by rw [(hz i θ).deriv, hθ, zero_mul]
    distance := fun i j hij => ?_
    width := fun i j => ?_ }
  · refine isWave_of_hasDerivAt hm (g := fun θ => 2 * (1 + a / m * Real.cos (2 * m * θ)) *
      (2 * (1 + a / m * Real.cos (2 * m * θ)) * Real.sin (2 * m * θ) *
          ((r i (τ θ) - r j (τ θ)) * (deriv (r i) (τ θ) - deriv (r j) (τ θ)) +
            (z i (τ θ) - z j (τ θ)) * (deriv (z i) (τ θ) - deriv (z j) (τ θ))) -
        2 * a * ((r i (τ θ) - r j (τ θ)) ^ 2 + (z i (τ θ) - z j (τ θ)) ^ 2)))
      (fun θ => ?_) (by fun_prop) fun θ => ?_
    · refine ((((hr i θ).fun_sub (hr j θ)).fun_pow 2).fun_add
        (((hz i θ).fun_sub (hz j θ)).fun_pow 2)).congr_deriv ?_
      simp only [ripple, hτ]
      ring
    · have h1 : δ ^ 2 ≤ (r i (τ θ) - r j (τ θ)) ^ 2 + (z i (τ θ) - z j (τ θ)) ^ 2 := by
        rcases hδs (τ θ) i j hij with h | h
        · linarith [sq_le_sq' (by linarith [abs_nonneg (r i (τ θ) - r j (τ θ))]) h,
            sq_abs (r i (τ θ) - r j (τ θ)), sq_nonneg (z i (τ θ) - z j (τ θ))]
        · linarith [sq_le_sq' (by linarith [abs_nonneg (z i (τ θ) - z j (τ θ))]) h,
            sq_abs (z i (τ θ) - z j (τ θ)), sq_nonneg (r i (τ θ) - r j (τ θ))]
      have h2 := (abs_le.1 (hRs θ _ (hC i j (τ θ)))).2
      refine mul_neg_of_pos_of_neg (by linarith [(abs_le.1 (hR θ)).1]) ?_
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith [abs_nonneg B] : 0 ≤ a)
      linarith [le_abs_self C, abs_nonneg C]
  · refine isWave_of_hasDerivAt hm (g := fun θ =>
      2 * (1 + a / m * Real.cos (2 * m * θ)) * Real.sin (2 * m * θ) *
          (deriv (r i) (τ θ) + deriv (r j) (τ θ + Real.pi)) -
        2 * a * (r i (τ θ) + r j (τ θ + Real.pi)) - 4 * a ^ 2)
      (fun θ => ?_) (by fun_prop) fun θ => ?_
    · refine ((hr i θ).fun_add ((hr j (θ + Real.pi)).comp_add_const θ Real.pi)).congr_deriv ?_
      rw [hτ, hτ, hτπ, cos_two_mul_add_pi, sin_two_mul_add_pi]
      ring
    · have h2 := (abs_le.1 (hRs θ (2 * B) ((abs_add_le _ _).trans
        (by linarith [hB i (τ θ), hB j (τ θ + Real.pi)] :
          |deriv (r i) (τ θ)| + |deriv (r j) (τ θ + Real.pi)| ≤ 2 * B)))).2
      have h3 := h.pos i (τ θ)
      have h4 := h.pos j (τ θ + Real.pi)
      nlinarith [le_abs_self B, abs_nonneg B]

/-- **Small waves of a high frequency make strands wavy**, wherever the waves begin. -/
theorem exists_isWavy (h : IsConfLoop ρ r z) : ∃ a₀ : ℝ, ∀ a ≥ a₀, ∀ᶠ m : ℕ in atTop, ∀ t : ℝ,
    IsWavy m ρ (ripple m a (a ^ 2) fun i θ => r i (θ + t))
      (ripple m a 0 fun i θ => z i (θ + t)) := by
  have hdr (i : Fin n) := (contDiff_infty_iff_deriv.1 (h.contDiff_r i)).2
  have hdz (i : Fin n) := (contDiff_infty_iff_deriv.1 (h.contDiff_z i)).2
  have hsr (i : Fin n) (θ : ℝ) : deriv (r i) (θ + 2 * Real.pi) = deriv (r (ρ i)) θ := by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · θ) (funext (h.shift_r i))
  have hsz (i : Fin n) (θ : ℝ) : deriv (z i) (θ + 2 * Real.pi) = deriv (z (ρ i)) θ := by
    rw [← deriv_comp_add_const]
    exact congrArg (deriv · θ) (funext (h.shift_z i))
  obtain ⟨r₀, hr₀, hr⟩ := h.exists_pos_le
  obtain ⟨δ, hδ, hδs⟩ := h.exists_separation
  obtain ⟨B, hB⟩ := exists_forall_abs_le (fun i => (hdr i).continuous) hsr
  obtain ⟨C, hC⟩ := exists_forall_abs_le (ι := Fin n × Fin n) (σ := Equiv.prodCongr ρ ρ)
    (g := fun p θ => (r p.1 θ - r p.2 θ) * (deriv (r p.1) θ - deriv (r p.2) θ) +
      (z p.1 θ - z p.2 θ) * (deriv (z p.1) θ - deriv (z p.2) θ))
    (fun p => by
      have h1 := h.continuous_r p.1
      have h2 := h.continuous_r p.2
      have h3 := h.continuous_z p.1
      have h4 := h.continuous_z p.2
      have h5 := (hdr p.1).continuous
      have h6 := (hdr p.2).continuous
      have h7 := (hdz p.1).continuous
      have h8 := (hdz p.2).continuous
      fun_prop)
    (fun p θ => by simp only [h.shift_r, h.shift_z, hsr, hsz]; rfl)
  refine ⟨1 + 2 * |B| + 4 * |C| / δ ^ 2, fun a ha => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * |a|),
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (4 * |a ^ 2| / r₀)] with m ham ham' t
  have ha1 : 1 + 2 * |B| ≤ a := le_trans (by simp; positivity) ha
  have haC : 4 * |C| < a * δ ^ 2 := by
    rw [← div_lt_iff₀ (by positivity)]
    linarith [abs_nonneg B]
  have ht : IsConfLoop ρ (fun i θ => r i (θ + t)) fun i θ => z i (θ + t) := by
    simpa using isConfLoop_wave h (β := 0) (γ := 0) (R := 1) (τ := fun θ => θ + t) contDiff_const
      contDiff_const contDiff_const (by fun_prop) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun θ => by ring) (fun _ => one_ne_zero) fun i θ => by simpa using h.pos i (θ + t)
  refine isWavy_ripple ht (confHomotopic_ripple_of_lt ht hr₀ (fun i θ => hr i (θ + t)) ham
    ham').isConfLoop_right hδ (fun θ => hδs (θ + t)) (fun i θ => ?_) (fun i j θ => ?_) ha1 haC ham
  · simpa only [deriv_comp_add_const] using hB i (θ + t)
  · simpa only [deriv_comp_add_const] using hC (i, j) (θ + t)

/-- Strands with small waves are sliced, if they are in general position at the rational angles. -/
theorem exists_isSliced (h : IsConfLoop ρ r z) (h0 : ∀ q : ℚ, IsGeneralAt r z (q * Real.pi)) :
    ∃ a₀ : ℝ, ∀ a ≥ a₀, ∀ᶠ m : ℕ in atTop,
      IsSliced m ρ (ripple m a (a ^ 2) r) (ripple m a 0 z) := by
  obtain ⟨a₀, ha₀⟩ := exists_isWavy h
  refine ⟨a₀, fun a ha => ?_⟩
  filter_upwards [ha₀ a ha, tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * |a|)] with m h1 ham
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) ham
  have hm : 0 < m := Nat.cast_pos.1 hm0
  have hR := abs_div_mul_cos_le ham
  refine ⟨by simpa using h1 0, fun θ hθ => ?_⟩
  -- the zeros of the sine are rational angles, at which the angle is not moved
  have hθ4 : Real.sin (4 * m * θ) = 0 := by
    rw [show 4 * m * θ = 2 * (2 * m * θ) by ring, Real.sin_two_mul, hθ, mul_zero, zero_mul]
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hθ
  have hg : IsGeneralAt r z θ := by
    have := h0 (k / (2 * m))
    rwa [show ((k / (2 * m) : ℚ) : ℝ) * Real.pi = θ by
      push_cast
      field_simp
      linarith] at this
  have hR0 : 1 + a / m * Real.cos (2 * m * θ) ≠ 0 := by
    linarith [(abs_le.1 (hR θ)).1] |> ne_of_gt
  refine ⟨fun i j hij => hg.injective ?_, fun i j k hij hjk hki => ?_⟩
  · simpa [ripple, hθ4, hR0] using hij
  · have := (mul_right_injective₀ (mul_ne_zero hR0 hR0)).ne (hg.line i j k hij hjk hki)
    simp only [ripple, hθ4, zero_div, sub_zero]
    convert this using 1 <;> ring

end KnotContact.Thin
