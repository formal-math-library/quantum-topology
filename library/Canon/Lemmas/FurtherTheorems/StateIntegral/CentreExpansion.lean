/-
The first two coefficients of the sums over translates at the centre of the parallelogram.
-/
import Canon.Lemmas.KnotResurgence.FigureEightDescendantDeformed
import Canon.Lemmas.FurtherTheorems.StateIntegral.TranslateSum

/-!
# The sums over translates at the centre of the parallelogram

At the zero of the theta function the value and the derivative of the sums over translates are the
series `G⁰` and `G¹` of Garoufalidis, Gu and Mariño, up to one factor, when the second parameter is
`0`.  The relations of the sums give them at the other parameters.
-/

noncomputable section

open Complex Filter Topology

open FigureEightDescendant (gZero gOne deformedSeries deformedTerm deformedTail)

open scoped Real

namespace FurtherTheorems.StateIntegral

/-- The first two coefficients at `c` of `exp (π i (z - c)) f z`, the second one over `π i`. -/
def jet (c : ℂ) (i : Fin 2) (f : ℂ → ℂ) : ℂ := ![f c, deriv f c / (π * I) + f c] i

theorem jet_add_mul {c : ℂ} {f g : ℂ → ℂ} (hf : DifferentiableAt ℂ f c)
    (hg : DifferentiableAt ℂ g c) (α : ℂ) (i : Fin 2) :
    jet c i (fun z => f z + α * g z) = jet c i f + α * jet c i g := by
  fin_cases i
  · rfl
  · simp only [jet, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [deriv_fun_add hf (hg.const_mul α), deriv_const_mul_field]
    ring

theorem jet_const_mul {c : ℂ} (f : ℂ → ℂ) (α : ℂ) (i : Fin 2) :
    jet c i (fun z => α * f z) = α * jet c i f := by
  fin_cases i
  · rfl
  · simp only [jet, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [deriv_const_mul_field]
    ring

variable {τ : ℂ} (hτ : 0 < τ.im)

include hτ

/-- The terms with two negative translations do not contribute. -/
theorem jet_term {a b n : ℤ} (hn : n < 0) (hb : n + b < 0) (i : Fin 2) :
    jet ((1 + τ) / 2) i (term τ a b n) = 0 := by
  have h1 := eulerProduct_centre hτ hn
  have h2 : eulerProduct τ ((1 + τ) / 2 + (n + b) * τ) = 0 := by
    exact_mod_cast eulerProduct_centre hτ hb
  have h0 : term τ a b n ((1 + τ) / 2) = 0 := by rw [term, h2, mul_zero]
  have hE := differentiable_eulerProduct hτ
  have d1 : DifferentiableAt ℂ (fun z => wave ((a + n) * z + (a * n + (n ^ 2 + b ^ 2) / 2) * τ) *
      eulerProduct τ (z + n * τ)) ((1 + τ) / 2) :=
    ((differentiable_wave.comp (by fun_prop)).mul (hE.comp (by fun_prop))) _
  have d2 : DifferentiableAt ℂ (fun z => eulerProduct τ (z + (n + b) * τ)) ((1 + τ) / 2) :=
    (hE.comp (by fun_prop : Differentiable ℂ fun z : ℂ => z + (n + b) * τ)) _
  have h3 : deriv (term τ a b n) ((1 + τ) / 2) = 0 := by
    refine (deriv_fun_mul d1 d2).trans ?_
    rw [h1, h2]
    simp
  fin_cases i
  · exact h0
  · simp [jet, h0, h3]

omit hτ in
/-- The products at the centre. -/
theorem eulerProduct_eq_deformedTail (n : ℕ) (u : ℂ) :
    eulerProduct τ ((1 + τ) / 2 + u + n * τ) = deformedTail (wave τ) n (π * I * u) := by
  refine tprod_congr fun j => ?_
  have e : wave u = exp (2 * (π * I * u)) := by
    rw [wave]
    ring_nf
  rw [show (1 + τ) / 2 + u + n * τ + (j + 1 / 2) * τ = 1 / 2 + ((n + 1 + j : ℕ) * τ + u) by
    push_cast; ring, wave_add, wave_half, wave_add, wave_nat_mul, e]
  ring

/-- The factor that the solutions of the q-difference equations leave out. -/
def weight (τ : ℂ) (a b : ℤ) : ℂ := wave (a / 2 + (a + b ^ 2) / 2 * τ)

omit hτ in
/-- The terms with non-negative translation are those of the deformed series. -/
theorem term_eq_deformedTerm (hne : eulerProduct τ ((1 + τ) / 2) ≠ 0) (k : ℤ) (n : ℕ) (u : ℂ) :
    term τ k 0 n ((1 + τ) / 2 + u) =
      weight τ k 0 * eulerProduct τ ((1 + τ) / 2) ^ 2 * deformedTerm (wave τ) k n (π * I * u) := by
  have h0 : eulerProduct τ ((1 + τ) / 2) = deformedTail (wave τ) 0 0 := by
    have := eulerProduct_eq_deformedTail (τ := τ) 0 0
    simpa using this
  have hT : ((n * (n + 1) / 2 : ℕ) : ℂ) = n * (n + 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd two_ne_zero]
    push_cast
    ring
  rw [term, deformedTerm, ← h0]
  generalize n * (n + 1) / 2 = N at hT
  have e : wave ((k + (n : ℤ)) * ((1 + τ) / 2 + u) +
      (k * (n : ℤ) + ((n : ℤ) ^ 2 + (0 : ℤ) ^ 2) / 2) * τ) =
      weight τ k 0 * ((-1) ^ n * wave τ ^ ((N : ℤ) + k * n) *
        exp (π * I * u * (2 * k + 2 * n))) := by
    rw [show exp (π * I * u * (2 * k + 2 * n)) = wave ((k + n) * u) by
      rw [wave]; ring_nf, ← wave_int_mul, ← wave_half, ← wave_nat_mul, weight, ← wave_add,
      ← wave_add, ← wave_add]
    congr 1
    push_cast
    rw [hT]
    ring
  rw [e, Int.cast_zero, add_zero, Int.cast_natCast, eulerProduct_eq_deformedTail]
  field_simp

theorem eulerProduct_centre_ne_zero : eulerProduct τ ((1 + τ) / 2) ≠ 0 := by
  have := eulerProduct_eq_deformedTail (τ := τ) 0 0
  rw [add_zero, Nat.cast_zero, zero_mul, add_zero, mul_zero] at this
  rw [this]
  exact FigureEightDescendant.deformedTail_zero_ne_zero (norm_wave_lt_one hτ) 0

/-- The coefficients for the second parameter `0`. -/
theorem jet_translateSum_zero (k : ℤ) (M : ℕ) (i : Fin 2) :
    jet ((1 + τ) / 2) i (translateSum τ k 0 M) =
      weight τ k 0 * eulerProduct τ ((1 + τ) / 2) ^ 2 *
        ![gZero (wave τ) k, gOne (wave τ) k] i := by
  have hq := norm_wave_lt_one hτ
  induction M with
  | zero =>
    have e (u : ℂ) : translateSum τ k 0 0 ((1 + τ) / 2 + u) = weight τ k 0 *
        eulerProduct τ ((1 + τ) / 2) ^ 2 * deformedSeries (wave τ) k (π * I * u) := by
      rw [translateSum, deformedSeries, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [Nat.cast_zero, sub_zero, term_eq_deformedTerm (eulerProduct_centre_ne_zero hτ)]
    have e0 := e 0
    rw [add_zero, mul_zero, FigureEightDescendant.deformedSeries_zero hq] at e0
    fin_cases i
    · exact e0
    · have h1 : deriv (translateSum τ k 0 0) ((1 + τ) / 2) = weight τ k 0 *
          eulerProduct τ ((1 + τ) / 2) ^ 2 * (π * I * (gOne (wave τ) k - gZero (wave τ) k)) := by
        have h2 := deriv_comp_const_add (translateSum τ k 0 0) ((1 + τ) / 2) 0
        rw [add_zero] at h2
        rw [← h2, funext e, deriv_const_mul_field,
          ← FigureEightDescendant.deriv_deformedSeries (wave_ne_zero τ) hq]
        have h3 := deriv_comp_mul_left (π * I) (deformedSeries (wave τ) k) 0
        rw [mul_zero, smul_eq_mul] at h3
        rw [h3]
      have hπ : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
      simp only [jet, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1, e0]
      field_simp
      ring
  | succ M ih =>
    have e : translateSum τ k 0 (M + 1) = fun z => term τ k 0 (-(M + 1 : ℕ)) z +
        1 * translateSum τ k 0 M z := funext fun z => by rw [translateSum_succ hτ, one_mul]
    rw [e, jet_add_mul (differentiable_term hτ _ _ _ _) (differentiable_translateSum hτ _ _ _ _),
      jet_term hτ (by lia) (by lia), ih, zero_add, one_mul]

omit hτ in
/-- The weight at a neighbour in both directions. -/
theorem weight_succ_succ (a b : ℤ) :
    weight τ (a + 1) (b + 1) = -wave τ ^ (b + 1) * weight τ a b := by
  rw [weight, weight, ← wave_int_mul, ← neg_one_mul, ← wave_half, ← wave_add, ← wave_add]
  push_cast
  ring_nf

omit hτ in
/-- The weight at a neighbour in the first direction. -/
theorem weight_succ (a b : ℤ) : wave (-(τ / 2)) * weight τ (a + 1) b = -weight τ a b := by
  rw [weight, weight, ← neg_one_mul (wave _), ← wave_half, ← wave_add, ← wave_add]
  push_cast
  ring_nf

/-- **The coefficients for all parameters**, in terms of solutions `w` of the q-difference equations
that start with `G⁰` and `G¹`. -/
theorem exists_jet_translateSum {w : Fin 2 → ℤ → ℤ → ℂ}
    (h0 : ∀ k i, w i k 0 = ![gZero (wave τ) k, gOne (wave τ) k] i)
    (h1 : ∀ i a b, w i a b - w i (a + 1) b = -wave τ ^ (a + 1) * w i (a + 1) (b + 1))
    (h2 : ∀ i a b, w i a b - w i a (b + 1) = -wave τ ^ (b + 1) * w i (a + 1) (b + 1))
    (b : ℤ) (i : Fin 2) : ∀ a, ∃ N : ℕ, ∀ M ≥ N, jet ((1 + τ) / 2) i (translateSum τ a b M) =
      weight τ a b * eulerProduct τ ((1 + τ) / 2) ^ 2 * w i a b := by
  have hd := differentiable_translateSum hτ
  have hq := wave_ne_zero τ
  induction b using Int.induction_on with
  | zero => exact fun a => ⟨0, fun M _ => by rw [jet_translateSum_zero hτ, h0]⟩
  | succ b ih =>
    intro a
    obtain ⟨N, hN⟩ := ih (a - 1)
    obtain ⟨N', hN'⟩ := ih a
    refine ⟨max N N' + 1, fun M hM => ?_⟩
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by lia⟩
    have e : (fun z => translateSum τ (a - 1) b M z + wave (-(τ / 2)) * translateSum τ a b M z) =
        fun z => wave (((a - 1 : ℤ) - b) * τ) * translateSum τ a (b + 1) (M + 1) z :=
      funext fun z => by
        have := translateSum_add (a := a - 1) (b := b) hτ M z
        rwa [sub_add_cancel] at this
    have h := congrArg (jet ((1 + τ) / 2) i) e
    rw [jet_add_mul (hd _ _ _ _) (hd _ _ _ _), jet_const_mul, hN M (by lia), hN' M (by lia)] at h
    have w1 := weight_succ (τ := τ) (a - 1) b
    have w2 := weight_succ_succ (τ := τ) (a - 1) b
    have w3 := h1 i (a - 1) b
    rw [sub_add_cancel] at w1 w2 w3
    have w4 : wave (((a - 1 : ℤ) - b) * τ) * wave τ ^ ((b : ℤ) + 1) = wave τ ^ a := by
      rw [← wave_int_mul, ← wave_int_mul, ← wave_add]
      push_cast
      ring_nf
    refine mul_left_cancel₀ (wave_ne_zero (((a - 1 : ℤ) - b) * τ)) ?_
    rw [← h, w2]
    linear_combination (eulerProduct τ ((1 + τ) / 2) ^ 2 * w i a b) * w1 +
      weight τ (a - 1) b * eulerProduct τ ((1 + τ) / 2) ^ 2 * w3 +
      weight τ (a - 1) b * eulerProduct τ ((1 + τ) / 2) ^ 2 * w i a (b + 1) * w4
  | pred b ih =>
    intro a
    obtain ⟨N, hN⟩ := ih (a + 1)
    obtain ⟨N', hN'⟩ := ih a
    refine ⟨max N N', fun M hM => ?_⟩
    have e : translateSum τ a (-b - 1) M = fun z => translateSum τ (a + 1) (-b) M z +
        wave (-((-b - 1 : ℤ) + 1 / 2) * τ) * translateSum τ a (-b) M z := funext fun z => by
      have := translateSum_eq (a := a) (b := -b - 1) hτ M z
      rwa [sub_add_cancel] at this
    have w1 := weight_succ_succ (τ := τ) a (-b - 1)
    have w2 := h2 i a (-b - 1)
    have w3 : wave (-((-b - 1 : ℤ) + 1 / 2) * τ) * weight τ a (-b) = weight τ a (-b - 1) := by
      rw [weight, weight, ← wave_add]
      push_cast
      ring_nf
    rw [sub_add_cancel] at w1 w2
    rw [e, jet_add_mul (hd _ _ _ _) (hd _ _ _ _), hN M (by lia), hN' M (by lia), w1]
    linear_combination eulerProduct τ ((1 + τ) / 2) ^ 2 * w i a (-b) * w3 -
      weight τ a (-b - 1) * eulerProduct τ ((1 + τ) / 2) ^ 2 * w2

end FurtherTheorems.StateIntegral

end
