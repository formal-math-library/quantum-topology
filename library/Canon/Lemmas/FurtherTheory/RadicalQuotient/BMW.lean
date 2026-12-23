import Canon.Lemmas.BMW.MarkovModel.Assembly
import Canon.Lemmas.BMW.MarkovModel.Bratteli
import Canon.Lemmas.BMW.MarkovModel.Orthogonal
import Canon.Lemmas.BMW.MarkovModel.Positive
import Canon.Lemmas.FurtherTheory.RadicalQuotient.Basic

/-!
# Wenzl's C*-quotients of the Birman–Murakami–Wenzl algebras of type B and D

At `q = exp (π i / ℓ)`, `r = q ^ (m - 1)` with `ℓ ≥ m + 1` every algebra `C_n(r, q)` has a
C*-quotient by the radical of its Markov trace for the adjoint `g ↦ g⁻¹`, `e ↦ e`.

## Main result

* `FurtherTheory.RadicalQuotient.exists_bmw_orthogonal`.
-/

open scoped ComplexConjugate

namespace FurtherTheory.RadicalQuotient

open BWMAlgebra BMW

-- the inner product of the Hilbert space, as in the representation theorem
attribute [local instance 2000] InnerProductSpace.toInner

/-- At the root of unity the loop value of `O(m)` is a real number greater than one. -/
theorem exists_loopValue_eq {m ℓ : ℕ} (hm : 3 ≤ m) (hl : m + 1 ≤ ℓ) {q r : ℂˣ}
    (hq : (q : ℂ) = Complex.exp ((Real.pi / ℓ : ℝ) * Complex.I))
    (hr : (r : ℂ) = (q : ℂ) ^ (m - 1)) :
    (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 ∧ ∃ x : ℝ, 1 < x ∧ loopValue (r : ℂ) q = x := by
  set θ : ℝ := Real.pi / ℓ with hθ
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hθ0 : 0 < θ := by positivity
  have hπ : θ * ℓ = Real.pi := div_mul_cancel₀ _ hℓ.ne'
  have hsin : ∀ k : ℕ, 1 ≤ k → k < ℓ → 0 < Real.sin (θ * k) := fun k h1 h2 => by
    have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
    have h2' : (k : ℝ) < ℓ := by exact_mod_cast h2
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by rw [← hπ]; exact mul_lt_mul_of_pos_left h2' hθ0)
  have hs : 0 < Real.sin θ := by simpa using hsin 1 le_rfl (by omega)
  have hpow : ∀ j : ℕ, (q : ℂ) ^ j - ((q : ℂ) ^ j)⁻¹ =
      2 * Complex.I * (Real.sin (θ * (j : ℕ)) : ℂ) := fun j => by
    rw [hq, ← Complex.exp_nat_mul, ← Complex.exp_neg, Complex.ofReal_sin]
    push_cast
    rw [show (j : ℂ) * ((θ : ℂ) * Complex.I) = (θ * j : ℂ) * Complex.I by ring,
      ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have hden : (q : ℂ) - (q : ℂ)⁻¹ = 2 * Complex.I * (Real.sin θ : ℂ) := by
    simpa using hpow 1
  have hη : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by
    rw [hden]
    exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 hs.ne')
  refine ⟨hη, Real.sin (θ * (m - 1 : ℕ)) / Real.sin θ + 1, ?_, ?_⟩
  · linarith [div_pos (hsin (m - 1) (by omega) (by omega)) hs]
  · rw [loopValue, hr, hpow, hden,
      mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    push_cast
    ring

/-- **Wenzl's C*-quotients for `O(m)`.** -/
theorem exists_bmw_orthogonal {m ℓ : ℕ} (hm : 3 ≤ m) (hl : m + 1 ≤ ℓ) {q r : ℂˣ}
    (hq : (q : ℂ) = Complex.exp ((Real.pi / ℓ : ℝ) * Complex.I))
    (hr : (r : ℂ) = (q : ℂ) ^ (m - 1)) :
    ∃ (tr : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₗ[ℂ] ℂ)
      (st : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →
        BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n),
      IsMarkovTrace r q tr ∧ (∀ n, IsUnitaryAdjoint r q n (st n)) ∧
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : ∀ n : ℕ, BWMAlgebra ℂ r (loopValue (r : ℂ) q) ((q : ℂ)⁻¹ - q) n →ₐ[ℂ] (H →L[ℂ] H)),
        ∀ n, Subfactor.IsRadicalCStarQuotient (tr n) (st n) (π n) := by
  obtain ⟨hη, x, hx1, hx⟩ := exists_loopValue_eq hm hl hq hr
  have hqc : conj (q : ℂ) = (q : ℂ)⁻¹ := by
    rw [hq, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      Complex.exp_neg]
  have hrc : conj (r : ℂ) = (r : ℂ)⁻¹ := by rw [hr, map_pow, hqc, inv_pow]
  have hx0 : loopValue (r : ℂ) q ≠ 0 := by
    rw [hx]; exact Complex.ofReal_ne_zero.2 (by linarith)
  have hx2 : loopValue (r : ℂ) q ^ 2 ≠ 1 := by
    rw [hx, ← Complex.ofReal_pow, Ne, Complex.ofReal_eq_one]
    intro h
    nlinarith
  classical
  let Γ := Orthogonal.walkGraph hm hl hq hr
  obtain ⟨tr, st, htr, -, hst, hpos, -, H, _, _, _, π, Ω, M, P, -, hstar, -, -, hker, hfin, -⟩ :=
    exists_positive_markovTrace (mult := fun a b => if b ∈ Γ.nbr a then 1 else 0) hrc hqc hη hx0 hx2
      fun B _ _ _ _ M => ⟨fun n a ha => (M.tr_star_mul_self_nonneg Γ
          (Orthogonal.isPositive_walkGraph hm hl hq hr) hx0 hη hrc hqc ha).1,
        M.isBratteliDiagram_level Γ hx0 hη Function.injective_id (fun _ => (Set.image_id _).symm)
          fun _ _ => rfl⟩
  exact ⟨tr, st, htr, hst, H, inferInstance, inferInstance, inferInstance, π, fun n =>
    ⟨(hst n).map_add_smul, (hst n).map_mul, (hst n).involutive, hpos n, hker n, hstar n, hfin n⟩⟩

end FurtherTheory.RadicalQuotient
