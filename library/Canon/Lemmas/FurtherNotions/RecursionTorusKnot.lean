/-
The sign of `y` in the topological recursion, and the curve of a torus knot with its function `Y`.
-/
import Canon.Lemmas.FurtherTheory.SpectralCurve.TorusKnotAmplitude
import Canon.Lemmas.TopologicalRecursion.Reparametrise

/-!
# The sign of `y`

For the curve of a torus knot Brini, Eynard and Mariño take `y = log Y` with `Y = U^γ V^δ`.  The
library also uses the inverse of their `V`, which changes the sign of `y`.

## Main results

* `FurtherNotions.Recursion.neg`: the invariants of the curve with `-y`.
* `FurtherNotions.Recursion.torusKnot_neg`: the two functions `y` on the curve of a torus knot.
* `FurtherNotions.Recursion.exists_torusKnot`: the curve of a torus knot has invariants.
-/

noncomputable section

namespace FurtherNotions.Recursion

open Filter TopologicalRecursion Homfly.TorusKnot
open scoped Topology

variable {dx dy : ℂ → ℂ} {R : Finset ℂ} {σ : ℂ → ℂ → ℂ} {ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ}

/-- The sign of `y` enters the invariant `ω_(g,n)` as `(-1)^n`. -/
theorem neg (h : IsGenusZeroInvariants dx dy R σ ω) :
    IsGenusZeroInvariants dx (-dy) R σ fun g n p => (-1) ^ n * ω g n p := by
  have h1 := h.rescale one_ne_zero (neg_ne_zero.2 one_ne_zero : (-1 : ℂ) ≠ 0) 0
  have hR : R.map (Equiv.divRight₀ (1 : ℂ) one_ne_zero).toEmbedding = R := by
    ext a
    simp
  have hs : ∀ g n : ℕ, (-1 : ℂ) ^ (2 - 2 * (g : ℤ) - n) = (-1) ^ n := fun g n => by
    rw [show 2 - 2 * (g : ℤ) - n = n + 2 * (1 - g - n) by ring,
      zpow_add₀ (neg_ne_zero.2 one_ne_zero), zpow_mul, zpow_natCast]
    simp
  simpa [hR, hs, Pi.neg_def] using h1

/-- The logarithmic derivative of the inverse of a function. -/
theorem logDeriv_fun_inv (f : ℂ → ℂ) (x : ℂ) : logDeriv (fun t => (f t)⁻¹) x = -logDeriv f x := by
  rw [logDeriv_apply, logDeriv_apply]
  rcases eq_or_ne (f x) 0 with h0 | h0
  · simp [h0]
  by_cases hf : DifferentiableAt ℂ f x
  · rw [deriv_fun_inv'' hf h0]
    field_simp
  · have hf' : ¬ DifferentiableAt ℂ (fun t => (f t)⁻¹) x := fun h =>
      hf (by simpa using h.fun_inv (inv_ne_zero h0))
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hf']
    simp

/-- The function `Y = U^γ V^δ` and the inverse of `V` give opposite `y`. -/
theorem neg_logDeriv_eq_spectralDy (γ δ : ℤ) (l : ℂˣ) :
    -logDeriv (fun s => s ^ γ * conifoldV l s ^ δ) = spectralDy (-γ) δ l := by
  funext s
  rw [Pi.neg_apply, ← logDeriv_fun_inv, spectralDy]
  congr 1
  funext t
  rw [mul_inv, zpow_neg, inv_zpow]

variable {P Q : ℕ} {l : ℂˣ} {γ δ : ℤ}

/-- The invariants for `y = log Y`, up to a sign, are those for `y = log (U^(-γ) V^(-δ))`. -/
theorem torusKnot_neg (h : IsGenusZeroInvariants (spectralDx P Q l)
      (logDeriv fun s => s ^ γ * conifoldV l s ^ δ) R σ ω) :
    IsGenusZeroInvariants (spectralDx P Q l) (spectralDy (-γ) δ l) R σ
      fun g n p => (-1) ^ n * ω g n p :=
  neg_logDeriv_eq_spectralDy γ δ l ▸ neg h

/-- **The curve of a torus knot** has two ramification points, conjugations at them and
invariants, for generic `λ = l²`. -/
theorem exists_torusKnot (hP : 0 < P) (hQ : 0 < Q) (hdet : (P : ℤ) * δ - Q * γ = 1)
    (hl : (l : ℂ) ^ 2 ≠ 1)
    (hD : ((Q : ℂ) * (1 - (l : ℂ) ^ 2) - P * (1 + (l : ℂ) ^ 2)) ^ 2 -
      4 * (l : ℂ) ^ 2 * (P : ℂ) ^ 2 ≠ 0) :
    ∃ (R : Finset ℂ) (σ : ℂ → ℂ → ℂ) (ω : ℕ → (n : ℕ) → (Fin n → ℂ) → ℂ), R.card = 2 ∧
      IsGenusZeroInvariants (spectralDx P Q l) (logDeriv fun s => s ^ γ * conifoldV l s ^ δ) R σ
        ω := by
  obtain ⟨R, hcard, hR, hd⟩ := exists_ramificationPoints hP hQ hl hD
  have hσ : ∀ a : ℂ, ∃ s : ℂ → ℂ, a ∈ R → IsDeckInvolution (spectralDx P Q l) a s := fun a => by
    by_cases ha : a ∈ R
    · obtain ⟨s, hs⟩ := exists_isDeckInvolution (analyticAt_spectralDx_of_mem hR ha)
        ((hR a).1 ha).2.2.2 (hd a ha)
      exact ⟨s, fun _ => hs⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose σ hσ using hσ
  obtain ⟨ω, hω⟩ := exists_isGenusZeroInvariants hR hP hQ hl (c := -γ) (d := δ)
    (by linear_combination hdet) hσ
  have h := neg hω
  rw [← neg_logDeriv_eq_spectralDy, neg_neg] at h
  exact ⟨R, σ, _, hcard, h⟩

end FurtherNotions.Recursion
