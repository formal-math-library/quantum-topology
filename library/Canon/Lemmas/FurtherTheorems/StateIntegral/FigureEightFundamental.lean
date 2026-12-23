/-
The state integral of the figure-eight knot factorises through two fundamental solutions.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightLine
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightPair
import Canon.Lemmas.FurtherTheorems.StateIntegral.LineIntegral

/-!
# The factorisation of the state integral of the figure-eight knot

The state integral of the figure-eight knot with integer parameters is bilinear in the two solutions
of its q-difference equations that extend the series `G⁰` and `G¹`, and in the same two series at
`exp (-2 π i / b²)`.

## Main results

* `FurtherTheorems.StateIntegral.FigureEight.exists_isFundamentalPair`
-/

noncomputable section

open Complex

open scoped Real

namespace FurtherTheorems.StateIntegral.FigureEight

variable {b : ℂ} {D : NeumannZagierDatum Bool}

/-- **The value of the state integral** in terms of the coefficients of the sums over translates. -/
theorem eq_of_hasStateIntegral {l m : Bool → ℤ} {v τ σ : ℂ} (hτ : τ = b ^ 2) (hσ : σ = -τ⁻¹)
    (hτ₀ : 0 < τ.im) (h : HasStateIntegral (Matrix.of fun _ _ => 1) 1 (fun j => l j - 1 / 2)
      (fun j => m j + 1 / 2) b v) {w w' : Fin 2 → ℂ}
    (hw : ∀ i, ∃ N : ℕ, ∀ M ≥ N, jet ((1 + τ) / 2) i (translateSum τ (l false) (l true) M) =
      weight τ (l false) (l true) * eulerProduct τ ((1 + τ) / 2) ^ 2 * w i)
    (hw' : ∀ i, ∃ N : ℕ, ∀ M ≥ N, jet ((1 + σ) / 2) i (translateSum σ (m false) (m true) M) =
      weight σ (m false) (m true) * eulerProduct σ ((1 + σ) / 2) ^ 2 * w' i) :
    v = exp (π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b)) * (exp (-(π * I / 4)) / 2 *
      (wave (-τ / 8) * wave (σ / 8) * wave σ ^ (m false * m true) *
        (b⁻¹ * w 0 * w' 1 - b * w 1 * w' 0))) := by
  have hb := h.1
  have him : 0 < b.im := by
    rw [hτ, pow_two, mul_im] at hτ₀
    by_contra! h0
    nlinarith
  obtain ⟨y, h₁, h₂, h₃, h₄, hv⟩ := exists_eq_integral_lineIntegrand h
  have key := integral_lineIntegrand_eq hb him h₂ h₁ h₃ h₄ hτ hσ hw hw'
  have hπ : (π : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ofReal_ne_zero.2 Real.pi_ne_zero)
  have e : exp (-(π * I * (((b + b⁻¹) / 2 - frequency b (l true) (m true)) ^ 2 + 1 / 4))) =
      exp (π * I * (b + b⁻¹) * ∑ j, (l j * b - m j / b)) *
        exp (-(π * I * (((b + b⁻¹) / 2) ^ 2 + 1 / 4 + (b + b⁻¹) *
          frequency b (l false) (m false) + frequency b (l true) (m true) ^ 2))) := by
    rw [← exp_add, Fintype.sum_bool, frequency, frequency]
    ring_nf
  rw [hv, e, mul_assoc]
  congr 1
  refine mul_left_cancel₀ (mul_ne_zero (by simp : (4 : ℂ) ≠ 0) hπ) ?_
  rw [← mul_assoc, key]
  ring

open FigureEightDescendant (gZero gOne)

/-- The values of the two solutions determine the sums over translates. -/
theorem exists_jet_eq {τ : ℂ} (hτ : 0 < τ.im) {w : Fin 2 → (Bool → ℤ) → ℂ}
    (h₀ : ∀ k, w 0 (pair k 0) = gZero (wave τ) k ∧ w 1 (pair k 0) = gOne (wave τ) k)
    (h₁ : ∀ i a b, w i (pair a b) - w i (pair (a + 1) b) =
      -wave τ ^ (a + 1) * w i (pair (a + 1) (b + 1)))
    (h₂ : ∀ i a b, w i (pair a b) - w i (pair a (b + 1)) =
      -wave τ ^ (b + 1) * w i (pair (a + 1) (b + 1))) (l : Bool → ℤ) (i : Fin 2) :
    ∃ N : ℕ, ∀ M ≥ N, jet ((1 + τ) / 2) i (translateSum τ (l false) (l true) M) =
      weight τ (l false) (l true) * eulerProduct τ ((1 + τ) / 2) ^ 2 * w i l := by
  have := exists_jet_translateSum hτ (w := fun i a b => w i (pair a b))
    (fun k => Fin.forall_fin_two.2 (h₀ k)) h₁ h₂ (l true) i (l false)
  simpa only [pair_eta] using this

/-- **The two fundamental solutions of the figure-eight knot**: both in `q` and in `q⁻¹` they extend
the series `G⁰` and `G¹`. -/
theorem exists_isFundamentalPair (hD : HasMatrices D) :
    ∃ W W' : Fin 2 → (Bool → ℤ) → LaurentSeries ℂ, IsFundamentalPair D W W' ∧
      ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → ∀ (k : ℤ) (i : Fin 2),
        HasSum (fun n : ℤ => (W i (pair k 0)).coeff n * q ^ n) (![gZero q k, gOne q k] i) ∧
        HasSum (fun n : ℤ => (W' i (pair (-k) 0)).coeff n * q ^ n)
          (![gZero q k, gOne q k] i) := by
  obtain ⟨W, W', hW, hW', h⟩ := exists_bases_and_values hD
  set C : ℂ := exp (-(π * I / 4)) / 2 with hC
  have hC₀ : C ≠ 0 := div_ne_zero (exp_ne_zero _) two_ne_zero
  refine ⟨W, W', ⟨by rw [hD.B]; decide, hW, hW', !![0, C; -C, 0], ![-1, 1], 0, fun _ => -1 / 8,
    fun _ => 1 / 8, ?_, fun b l m v hτ hv => ?_⟩, fun q hq hq₁ k i => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
    simp [hC₀]
  · set τ := b ^ 2 with hτb
    set σ := -τ⁻¹ with hσ
    have hσ₀ : 0 < σ.im := im_neg_inv_pos hτ
    obtain ⟨w, h₀, h₁, h₂, hs⟩ := h (wave τ) (wave_ne_zero τ) (norm_wave_lt_one hτ)
    obtain ⟨w', h₀', h₁', h₂', hs'⟩ := h (wave σ) (wave_ne_zero σ) (norm_wave_lt_one hσ₀)
    refine ⟨fun i => wave (-τ / 8) * w i l,
      fun i => wave (σ / 8) * (wave σ ^ (m false * m true) * w' i m), fun i => ?_, fun i => ?_, ?_⟩
    · refine ((hs i l).1.mul_left (wave (-τ / 8))).congr_fun fun k => ?_
      rw [← wave_int_mul, mul_left_comm, ← wave_add, wave]
      push_cast
      ring_nf
    · refine ((hs' i m).2.mul_left (wave (σ / 8))).congr_fun fun k => ?_
      rw [← wave_int_mul, mul_left_comm, ← wave_add, wave, hσ]
      push_cast
      ring_nf
    · rw [eq_of_hasStateIntegral hτb hσ hτ ((hasStateIntegral_datum_iff hD).1 hv)
        (exists_jet_eq hτ h₀ h₁ h₂ l) (exists_jet_eq hσ₀ h₀' h₁' h₂' m)]
      congr 1
      simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, add_zero, zpow_neg_one,
        zpow_one]
      ring
  · obtain ⟨w, hw, -, -, hs⟩ := h q hq hq₁
    have e : ∀ i, w i (pair k 0) = ![gZero q k, gOne q k] i := Fin.forall_fin_two.2 (hw k)
    have e' : pair (-k) 0 = -pair k 0 := by
      funext j
      cases j <;> rfl
    have h₂ := (hs i (pair k 0)).2
    rw [show pair k 0 true = 0 from rfl, mul_zero, zpow_zero, one_mul] at h₂
    rw [e] at h₂
    exact ⟨e i ▸ (hs i _).1, e' ▸ h₂⟩

end FurtherTheorems.StateIntegral.FigureEight

end
