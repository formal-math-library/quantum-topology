/-
Stretched exponential decay of the pair sums of the pieces of the spectral flow.
-/
import Canon.Lemmas.LatticeDynamics.FilterDecay
import Canon.Lemmas.FurtherTheorems.SpectralFlow.TermPieces

/-!
# Pair sums of the pieces

For a weight `W` bounded by `exp (-η u (γ |t|))`, where `u r = r / log (e + r) ^ 2`, and terms with
exponentially decaying pair sums, the bounds of the pieces of the spectral flow through two sites at
distance `d` add up to at most a multiple of `exp (-μ u (γ κ d / (8 v)))`, for every rate `μ < η`.

* `FurtherTheorems.SpectralFlow.exists_mul_logDampedExponent_le`: the exponent `u` grows sublinearly.
* `FurtherTheorems.SpectralFlow.exists_pieceDecay_le`: the decay of the pieces.
* `FurtherTheorems.SpectralFlow.exists_sum_pieceDecay_le`: the pair sums.
-/

open Finset MeasureTheory Real LatticeDynamics

namespace FurtherTheorems.SpectralFlow

/-- The exponent of stretched exponential decay grows more slowly than every linear function. -/
theorem exists_mul_logDampedExponent_le {μ s κ : ℝ} (hμ : 0 ≤ μ) (hs : 0 < s) (hκ : 0 < κ) :
    ∃ C, 0 ≤ C ∧ ∀ r, 0 ≤ r → μ * logDampedExponent (s * r) ≤ κ * r + C := by
  set R := exp (sqrt (μ * s / κ)) / s with hR
  have hR0 : 0 < R := by positivity
  refine ⟨μ * (s * R), by positivity, fun r hr => ?_⟩
  rcases le_total r R with h | h
  · have h1 : logDampedExponent (s * r) ≤ s * R :=
      (logDampedExponent_le_self (by positivity)).trans (mul_le_mul_of_nonneg_left h hs.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hμ
    have h3 := mul_nonneg hκ.le hr
    linarith
  · have h1 : sqrt (μ * s / κ) ≤ log (exp 1 + s * r) := by
      rw [le_log_iff_exp_le (by positivity)]
      have h2 : exp (sqrt (μ * s / κ)) = s * R := by rw [hR]; field_simp
      rw [h2]
      exact (mul_le_mul_of_nonneg_left h hs.le).trans (le_add_of_nonneg_left (exp_pos 1).le)
    have h3 : μ * s / κ ≤ log (exp 1 + s * r) ^ 2 := (sqrt_le_left ((sqrt_nonneg _).trans h1)).1 h1
    have hl : 0 < log (exp 1 + s * r) :=
      zero_lt_one.trans_le (one_le_log_exp_one_add (by positivity))
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [logDampedExponent, mul_div_assoc', div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hκ] at h3
    nlinarith [mul_le_mul_of_nonneg_right h3 hr]

/-- Stretched exponentials are summable against every power. -/
theorem summable_one_add_pow_mul_exp_neg (k : ℕ) {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    Summable fun n : ℕ => (1 + n : ℝ) ^ k * exp (-(ε * logDampedExponent (s * n))) := by
  obtain ⟨C, hC, h⟩ := exists_one_add_pow_mul_exp_neg_le (k + 2)
    (mul_pos hε (lt_min one_pos hs))
  have hsum : Summable fun n : ℕ => C * ((1 + n : ℝ) ^ 2)⁻¹ := by
    simpa [add_comm] using
      ((summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := 2)).2 one_lt_two)).mul_left C
  refine hsum.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_right_comm, ← pow_add]
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
    (h n n.cast_nonneg)
  rw [neg_le_neg_iff, mul_assoc]
  exact mul_le_mul_of_nonneg_left (logDampedExponent_mul_ge hs.le n.cast_nonneg) hε.le

/-- A function bounded by a stretched exponential has tails of every smaller rate. -/
theorem exists_setIntegral_abs_gt_le {W : ℝ → ℝ} (hW : Integrable W) {K η μ γ : ℝ} (hγ : 0 < γ)
    (hμ : 0 ≤ μ) (hμη : μ < η)
    (hdec : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent (γ * |t|)))) :
    ∃ C, 0 < C ∧ ∀ T, 0 ≤ T →
      ∫ t in {t | T < |t|}, |W t| ≤ C * exp (-(μ * logDampedExponent (γ * T))) := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hdec 0)) (exp_pos _)
  set ε := (η - μ) * min 1 γ
  have hε : 0 < ε := mul_pos (sub_pos.2 hμη) (lt_min one_pos hγ)
  have hint : Integrable fun t => exp (-(ε * logDampedExponent |t|)) :=
    integrable_comp_abs_of_integrableOn_Ioi (f := fun r => exp (-(ε * logDampedExponent r)))
      (by simpa using integrableOn_pow_mul_exp_neg 0 hε)
  set L := ∫ t, exp (-(ε * logDampedExponent |t|))
  have hL : 0 ≤ L := integral_nonneg fun _ => (exp_pos _).le
  refine ⟨K * L + 1, by positivity, fun T hT => ?_⟩
  have hms : MeasurableSet {t : ℝ | T < |t|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hle : ∀ t ∈ {t : ℝ | T < |t|}, |W t| ≤ K * exp (-(μ * logDampedExponent (γ * T))) *
      exp (-(ε * logDampedExponent |t|)) := fun t ht => by
    refine (hdec t).trans ?_
    rw [mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hK
    have h1 : logDampedExponent (γ * T) ≤ logDampedExponent (γ * |t|) :=
      logDampedExponent_le_logDampedExponent (by positivity)
        (mul_le_mul_of_nonneg_left (le_of_lt ht) hγ.le)
    have h2 := mul_le_mul_of_nonneg_left (logDampedExponent_mul_ge hγ.le (abs_nonneg t))
      (sub_pos.2 hμη).le
    have h3 := mul_le_mul_of_nonneg_left h1 hμ
    rw [← mul_assoc] at h2
    linarith
  calc ∫ t in {t | T < |t|}, |W t|
      ≤ ∫ t in {t | T < |t|}, K * exp (-(μ * logDampedExponent (γ * T))) *
          exp (-(ε * logDampedExponent |t|)) :=
        setIntegral_mono_on hW.abs.integrableOn (hint.const_mul _).integrableOn hms hle
    _ ≤ ∫ t, K * exp (-(μ * logDampedExponent (γ * T))) * exp (-(ε * logDampedExponent |t|)) :=
        setIntegral_le_integral (hint.const_mul _) (.of_forall fun t => by positivity)
    _ = K * L * exp (-(μ * logDampedExponent (γ * T))) := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (exp_pos _).le

/-- **The decay of the pieces** is that of the weight at the time `r n`, up to the rate. -/
theorem exists_pieceDecay_le {W : ℝ → ℝ} (hW : Integrable W) {K η μ γ r κ c : ℝ} (hγ : 0 < γ)
    (hμ : 0 ≤ μ) (hμη : μ < η)
    (hdec : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent (γ * |t|)))) (hr : 0 < r) (hκ : 0 < κ)
    (hc : 0 ≤ c) :
    ∃ C, 0 < C ∧ ∀ n : ℕ,
      pieceDecay W r κ c n ≤ C * exp (-(μ * logDampedExponent (γ * r * n))) := by
  obtain ⟨C₁, hC₁, htail⟩ := exists_setIntegral_abs_gt_le hW hγ hμ hμη hdec
  obtain ⟨C₂, hC₂, hlin⟩ := exists_mul_logDampedExponent_le hμ (mul_pos hγ hr) (half_pos hκ)
  set L := ∫ t, |W t|
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  set E := exp (μ * logDampedExponent (γ * r))
  have hE : 1 ≤ E := one_le_exp (mul_nonneg hμ (logDampedExponent_nonneg (by positivity)))
  refine ⟨L + (4 + 2 * c * L) * (C₁ + exp C₂) * E, by positivity, fun n => ?_⟩
  cases n with
  | zero =>
    rw [pieceDecay, Nat.cast_zero, mul_zero, show logDampedExponent 0 = 0 by
      simp [logDampedExponent], mul_zero, neg_zero, exp_zero, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ n =>
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 : tailBound W r κ n ≤
        (C₁ + exp C₂) * exp (-(μ * logDampedExponent (γ * r * n))) := by
      rw [tailBound, add_mul]
      refine add_le_add ((htail _ (by positivity)).trans_eq (by rw [mul_assoc γ r])) ?_
      rw [← exp_add, exp_le_exp]
      linarith [hlin n hn]
    have h2 : exp (-(μ * logDampedExponent (γ * r * n))) ≤
        E * exp (-(μ * logDampedExponent (γ * r * (n + 1 : ℕ)))) := by
      rw [← exp_add, exp_le_exp]
      have h3 := logDampedExponent_add_le (show 0 ≤ γ * r * n by positivity)
        (show 0 ≤ γ * r by positivity)
      rw [show γ * r * (n + 1 : ℕ) = γ * r * n + γ * r by push_cast; ring]
      linarith [mul_le_mul_of_nonneg_left h3 hμ]
    rw [pieceDecay]
    calc (4 + 2 * c * L) * tailBound W r κ n
        ≤ (4 + 2 * c * L) * ((C₁ + exp C₂) *
            (E * exp (-(μ * logDampedExponent (γ * r * (n + 1 : ℕ)))))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
            (by positivity)
      _ = (4 + 2 * c * L) * (C₁ + exp C₂) * E *
            exp (-(μ * logDampedExponent (γ * r * (n + 1 : ℕ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL) (exp_pos _).le

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V)

/-- **Pair sums of the pieces.** The constant depends on the geometry, the weight, the velocity and
the decay of the terms only. -/
theorem exists_sum_pieceDecay_le {W : ℝ → ℝ} (hW : Integrable W) {K η μ γ r κ ρ c : ℝ} (hγ : 0 < γ)
    (hμ : 0 ≤ μ) (hμη : μ < η)
    (hdec : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent (γ * |t|)))) (hr : 0 < r) (hκ : 0 < κ)
    (hρ : 0 < ρ) (hc : 0 ≤ c) :
    ∃ C, 0 < C ∧ ∀ (w : Finset V → ℝ), (∀ Y, 0 ≤ w Y) → ∀ M, 0 ≤ M →
      (∀ (x y : V) (T : Finset (Finset V)), (∀ Y ∈ T, x ∈ Y ∧ y ∈ Y) →
        ∑ Y ∈ T, w Y ≤ M * exp (-(ρ * G.dist x y))) →
      ∀ (x y : V) (T : Finset (Finset V × ℕ)),
        (∀ q ∈ T, x ∈ thicken G q.1 q.2 ∧ y ∈ thicken G q.1 q.2) →
        ∑ q ∈ T, w q.1 * pieceDecay W r κ c q.2 ≤
          M * (C * exp (-(μ * logDampedExponent (γ * r / 4 * G.dist x y)))) := by
  obtain ⟨η', hη'μ, hη'η⟩ := exists_between hμη
  have hη' : 0 ≤ η' := hμ.trans hη'μ.le
  obtain ⟨C₁, hC₁, hdecay⟩ := exists_pieceDecay_le hW hγ hη' hη'η hdec hr hκ hc
  obtain ⟨C₂, hC₂, hlin⟩ := exists_mul_logDampedExponent_le hμ
    (show 0 < γ * r / 4 by positivity) (half_pos hρ)
  have hs : 0 < γ * r := mul_pos hγ hr
  set p : ℕ → ℝ := fun n => pieceDecay W r κ c n * (1 + n : ℝ) ^ (2 * G.dim) with hp
  set q : ℕ → ℝ := fun n =>
    (1 + n : ℝ) ^ (2 * G.dim) * exp (-((η' - μ) * logDampedExponent (γ * r * n))) with hq
  have hqsum : Summable q := summable_one_add_pow_mul_exp_neg _ (sub_pos.2 hη'μ) hs
  have hpnn : ∀ n, 0 ≤ p n := fun n => mul_nonneg (pieceDecay_nonneg W r κ hc n) (by positivity)
  have hpq : ∀ n : ℕ, p n ≤ C₁ * exp (-(μ * logDampedExponent (γ * r * n))) * q n := fun n => by
    refine (mul_le_mul_of_nonneg_right (hdecay n) (by positivity)).trans_eq ?_
    rw [hq, show -(η' * logDampedExponent (γ * r * n)) = -(μ * logDampedExponent (γ * r * n)) +
      -((η' - μ) * logDampedExponent (γ * r * n)) by ring, exp_add]
    ring
  have hexp1 : ∀ n : ℕ, exp (-(μ * logDampedExponent (γ * r * n))) ≤ 1 := fun n =>
    exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hμ (logDampedExponent_nonneg (by positivity))))
  have hqnn : ∀ n, 0 ≤ q n := fun n => by positivity
  have hpsum : Summable p := (hqsum.mul_left C₁).of_nonneg_of_le hpnn fun n =>
    (hpq n).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC₁.le (hexp1 n)) (hqnn n))
  set S := ∑' n, p n
  have hS : 0 ≤ S := tsum_nonneg hpnn
  set Q := ∑' n, q n
  have hQ : 0 ≤ Q := tsum_nonneg hqnn
  refine ⟨(G.growth ^ 2 + 1) * (exp C₂ * S + C₁ * Q + 1), by positivity,
    fun w hw M hM hpair x y T hT => ?_⟩
  set e := exp (-(μ * logDampedExponent (γ * r / 4 * G.dist x y)))
  have hd : (0 : ℝ) ≤ G.dist x y := Nat.cast_nonneg _
  refine (sum_thicken_pair_le G hw hM hρ.le hpair (pieceDecay_nonneg W r κ hc) hpsum x y T
    hT).trans ?_
  have h1 : exp (-(ρ / 2 * G.dist x y)) ≤ exp C₂ * e := by
    rw [← exp_add, exp_le_exp]
    linarith [hlin _ hd]
  have h2 : (∑' n : ℕ, if G.dist x y < 4 * n then p n else 0) ≤ C₁ * e * Q := by
    rw [← tsum_mul_left]
    have hle : ∀ n : ℕ, (if G.dist x y < 4 * n then p n else 0) ≤ C₁ * e * q n := fun n => by
      split_ifs with h
      · refine (hpq n).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
            (logDampedExponent_le_logDampedExponent (by positivity) ?_) hμ))) hC₁.le) (hqnn n))
        have h3 : (G.dist x y : ℝ) ≤ 4 * n := by exact_mod_cast h.le
        nlinarith
      · exact mul_nonneg (by positivity) (hqnn n)
    exact ((hqsum.mul_left _).of_nonneg_of_le (fun n => by
      split_ifs <;> [exact hpnn n; exact le_rfl]) hle).tsum_le_tsum hle (hqsum.mul_left _)
  have hg : G.growth ^ 2 ≤ G.growth ^ 2 + 1 := le_add_of_nonneg_right zero_le_one
  calc M * G.growth ^ 2 * (exp (-(ρ / 2 * G.dist x y)) * S +
        ∑' n : ℕ, if G.dist x y < 4 * n then p n else 0)
      ≤ M * (G.growth ^ 2 + 1) * (exp C₂ * e * S + C₁ * e * Q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hg hM)
          (add_le_add (mul_le_mul_of_nonneg_right h1 hS) h2)
          (add_nonneg (mul_nonneg (exp_pos _).le hS) (tsum_nonneg fun n => by
            split_ifs <;> [exact hpnn n; exact le_rfl])) (by positivity)
    _ = M * ((G.growth ^ 2 + 1) * (exp C₂ * S + C₁ * Q) * e) := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right zero_le_one) (by positivity)) (exp_pos _).le) hM

end FurtherTheorems.SpectralFlow
