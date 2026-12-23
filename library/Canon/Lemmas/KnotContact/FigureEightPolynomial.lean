/-
The augmentation polynomial of the figure-eight knot.
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

/-!
# The augmentation polynomial of the figure-eight knot is irreducible

`(V μ - 1) μ² V² λ³ + V (1 - 2 μ + 2 V² μ⁴ - V² μ⁵) λ² + (-1 + 2 V μ - 2 V² μ⁴ + V³ μ⁵) λ +
μ² V (1 - μ)` has coprime coefficients and, at `μ = 2`, no factor of degree one in `λ`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `KnotContact.prime_figureEightPoly`: it is prime over `ℂ`;
* `KnotContact.irreducible_figureEightPoly_int`: it is irreducible over `ℤ`.
-/

noncomputable section

-- the iterated polynomial rings need one more step of pending instance search
set_option maxSynthPendingDepth 4

namespace KnotContact

open MvPolynomial

/-- The augmentation polynomial of the figure-eight knot at `U = 1`, in `(λ, μ, V)`. -/
def figureEightPoly (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  (X 2 * X 1 - 1) * X 1 ^ 2 * X 2 ^ 2 * X 0 ^ 3 +
    X 2 * (1 - 2 * X 1 + 2 * X 2 ^ 2 * X 1 ^ 4 - X 2 ^ 2 * X 1 ^ 5) * X 0 ^ 2 +
      (-1 + 2 * X 2 * X 1 - 2 * X 2 ^ 2 * X 1 ^ 4 + X 2 ^ 3 * X 1 ^ 5) * X 0 +
        X 1 ^ 2 * X 2 * (1 - X 1)

/-- Changing the coefficients of the polynomial of the figure-eight knot. -/
theorem map_figureEightPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (figureEightPoly R) = figureEightPoly S := by
  simp [figureEightPoly, map_ofNat]

/-- The polynomial of the figure-eight knot at a point. -/
theorem aeval_figureEightPoly {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Fin 3 → S) :
    aeval p (figureEightPoly R) = (p 2 * p 1 - 1) * p 1 ^ 2 * p 2 ^ 2 * p 0 ^ 3 +
      p 2 * (1 - 2 * p 1 + 2 * p 2 ^ 2 * p 1 ^ 4 - p 2 ^ 2 * p 1 ^ 5) * p 0 ^ 2 +
        (-1 + 2 * p 2 * p 1 - 2 * p 2 ^ 2 * p 1 ^ 4 + p 2 ^ 3 * p 1 ^ 5) * p 0 +
          p 1 ^ 2 * p 2 * (1 - p 1) := by
  simp [figureEightPoly, map_ofNat]

open Polynomial in
/-- A cubic with coprime coefficients and no factor of degree one is irreducible. -/
theorem irreducible_cubic_of_no_linear_factor {D : Type*} [CommRing D] [IsDomain D]
    {c₀ c₁ c₂ c₃ : D} (h₃ : c₃ ≠ 0) (hgcd : ∀ r, r ∣ c₀ → r ∣ c₁ → IsUnit r)
    (hlin : ∀ α β γ δ ε : D, α * γ = c₃ → α * δ + β * γ = c₂ → α * ε + β * δ = c₁ →
      β * ε = c₀ → False) :
    Irreducible (Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀) := by
  set Q := Polynomial.C c₃ * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
    Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀ with hQ
  have h3 : Q.natDegree = 3 := natDegree_cubic h₃
  refine ⟨fun h => ?_, fun f g hfg => ?_⟩
  · have := natDegree_eq_zero_of_isUnit h
    omega
  have hne : f * g ≠ 0 := hfg ▸ fun h => by simp [h] at h3
  have hsum : f.natDegree + g.natDegree = 3 := by
    rw [← natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), ← hfg, h3]
  have key : ∀ f g : D[X], Q = f * g → f.natDegree = 0 → IsUnit f := by
    intro f g hfg hf
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hf
    refine isUnit_C.2 (hgcd r ?_ ?_)
    · have := congrArg (fun p => p.coeff 0) hfg
      simp [hQ] at this
      exact ⟨_, this⟩
    · have := congrArg (fun p => p.coeff 1) hfg
      simp [hQ, Polynomial.coeff_X_pow] at this
      exact ⟨_, this⟩
  have key1 : ∀ f g : D[X], Q = f * g → f.natDegree = 1 → g.natDegree = 2 → False := by
    intro f g hfg hf hg
    obtain ⟨α, β, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hf.le
    have hg' := g.as_sum_range_C_mul_X_pow' (by omega : g.natDegree < 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one,
      pow_one] at hg'
    have e : Q = Polynomial.C (α * g.coeff 2) * Polynomial.X ^ 3 +
        Polynomial.C (α * g.coeff 1 + β * g.coeff 2) * Polynomial.X ^ 2 +
          Polynomial.C (α * g.coeff 0 + β * g.coeff 1) * Polynomial.X +
            Polynomial.C (β * g.coeff 0) := by
      rw [hfg]
      conv_lhs => rw [hg']
      simp only [map_mul, map_add]
      ring
    have e₀ := congrArg (fun p => p.coeff 0) e
    have e₁ := congrArg (fun p => p.coeff 1) e
    have e₂ := congrArg (fun p => p.coeff 2) e
    have e₃ := congrArg (fun p => p.coeff 3) e
    simp [hQ, Polynomial.coeff_X_pow, Polynomial.coeff_X, -map_mul, -map_add] at e₀ e₁ e₂ e₃
    exact hlin α β _ _ _ e₃.symm e₂.symm e₁.symm e₀.symm
  rcases (show f.natDegree = 0 ∨ g.natDegree = 0 ∨ (f.natDegree = 1 ∧ g.natDegree = 2) ∨
    (f.natDegree = 2 ∧ g.natDegree = 1) by omega) with h | h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl (key f g hfg h)
  · exact Or.inr (key g f (by rw [hfg, mul_comm]) h)
  · exact (key1 f g hfg h h').elim
  · exact (key1 g f (by rw [hfg, mul_comm]) h' h).elim

open scoped Polynomial in
/-- The cubic at `μ = 2` has no factor of degree one over `ℂ[V]`. -/
theorem no_linear_factor_at_two {α β γ δ ε : ℂ[X]}
    (h₃ : α * γ = 4 * Polynomial.X ^ 2 * (2 * Polynomial.X - 1))
    (h₂ : α * δ + β * γ = -3 * Polynomial.X)
    (h₁ : α * ε + β * δ =
      32 * Polynomial.X ^ 3 - 32 * Polynomial.X ^ 2 + 4 * Polynomial.X - 1)
    (h₀ : β * ε = -4 * Polynomial.X) : False := by
  have hX : (Polynomial.X : ℂ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hdvd : ∀ {p : ℂ[X]}, p.eval 0 = 0 → ∃ p', p = Polynomial.X * p' := fun {p} hp =>
    Polynomial.X_dvd_iff.2 (by rwa [Polynomial.coeff_zero_eq_eval_zero])
  have hlin : ∀ {p q : ℂ[X]}, p * q = 4 * (2 * Polynomial.X - 1) →
      (∃ k, p = Polynomial.C k) ∨ ∃ k, q = Polynomial.C k := by
    intro p q h
    have h4 : (4 * (2 * Polynomial.X - 1) : ℂ[X]).natDegree = 1 := by compute_degree!
    have hne : p * q ≠ 0 := fun h0 => by simp [← h, h0] at h4
    rw [← h, Polynomial.natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at h4
    rcases (show p.natDegree = 0 ∨ q.natDegree = 0 by omega) with h0 | h0
    · exact Or.inl ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
    · exact Or.inr ⟨_, Polynomial.eq_C_of_natDegree_eq_zero h0⟩
  have hconst : ∀ {p q : ℂ[X]}, p * q = -4 → ∃ k, p = Polynomial.C k := by
    intro p q h
    have h4 : ((-4 : ℂ[X])).natDegree = 0 := by compute_degree!
    have hne : p * q ≠ 0 := fun h0 => by rw [h] at h0; norm_num at h0
    rw [← h, Polynomial.natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)] at h4
    exact ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (by omega)⟩
  have a₃ := congrArg (Polynomial.eval 0) h₃
  have a₂ := congrArg (Polynomial.eval 0) h₂
  have a₁ := congrArg (Polynomial.eval 0) h₁
  have a₀ := congrArg (Polynomial.eval 0) h₀
  simp at a₃ a₂ a₁ a₀
  by_cases hα : α.eval 0 = 0
  · -- the root of this factor has a pole at `V = 0`
    rw [hα, zero_mul, zero_add] at a₁
    have hβ : β.eval 0 ≠ 0 := fun h => by simp [h] at a₁
    obtain ⟨α, rfl⟩ := hdvd hα
    obtain ⟨γ, rfl⟩ := hdvd (p := γ) (by
      rw [hα, zero_mul, zero_add] at a₂
      exact (mul_eq_zero.1 a₂).resolve_left hβ)
    obtain ⟨ε, rfl⟩ := hdvd ((a₀).resolve_left hβ)
    have g₀ : β * ε = -4 := mul_left_cancel₀ hX (by linear_combination h₀)
    have g₂ : α * δ + β * γ = -3 := mul_left_cancel₀ hX (by linear_combination h₂)
    have g₃ : α * γ = 4 * (2 * Polynomial.X - 1) :=
      mul_left_cancel₀ (pow_ne_zero 2 hX) (by linear_combination h₃)
    obtain ⟨b, rfl⟩ := hconst g₀
    obtain ⟨e, rfl⟩ := hconst (q := Polynomial.C b) (by rwa [mul_comm])
    have p₃ := congrArg (Polynomial.eval 0) g₃
    have p₂ := congrArg (Polynomial.eval 0) g₂
    have p₁ := congrArg (Polynomial.eval 0) h₁
    have p₀ := congrArg (Polynomial.eval 0) g₀
    have q₃ := congrArg (Polynomial.eval (1 / 2)) g₃
    have q₂ := congrArg (Polynomial.eval (1 / 2)) g₂
    have q₁ := congrArg (Polynomial.eval (1 / 2)) h₁
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_neg] at p₃ p₂ p₁ p₀ q₃ q₂ q₁
    rcases hlin g₃ with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp only [Polynomial.eval_C] at p₃ p₂ p₁ q₃ q₂ q₁
    · have hk : k ≠ 0 := fun h => by simp [h] at p₃
      have hγ : γ.eval (1 / 2) = 0 :=
        (mul_eq_zero.1 (by linear_combination q₃ : k * γ.eval (1 / 2) = 0)).resolve_left hk
      have hb : b ^ 2 = 0 := by
        linear_combination k * b * q₁ - k ^ 2 / 4 * p₀ - b ^ 2 * q₂ + b ^ 3 * hγ -
          (k * b * p₂ - k ^ 2 * p₁ - b ^ 2 * p₃)
      exact hβ (by simpa using hb)
    · have hk : k ≠ 0 := fun h => by simp [h] at p₃
      have hαh : α.eval (1 / 2) = 0 :=
        (mul_eq_zero.1 (by linear_combination q₃ : α.eval (1 / 2) * k = 0)).resolve_right hk
      have hδ : α.eval 0 * δ.eval 0 = 0 := by
        linear_combination p₂ - q₂ + δ.eval (1 / 2) * hαh
      rcases mul_eq_zero.1 hδ with h | h
      · simp [h] at p₃
      · simp [h] at p₁
  · -- the root of this factor vanishes at `V = 0`
    obtain ⟨γ, rfl⟩ := hdvd (a₃.resolve_left hα)
    simp at a₂
    obtain ⟨δ, rfl⟩ := hdvd (a₂.resolve_left hα)
    simp at a₁
    have hε : ε.eval 0 ≠ 0 := fun h => by simp [h] at a₁
    obtain ⟨β, rfl⟩ := hdvd (a₀.resolve_right hε)
    have g₃' : α * γ = 4 * Polynomial.X * (2 * Polynomial.X - 1) :=
      mul_left_cancel₀ hX (by linear_combination h₃)
    obtain ⟨γ, rfl⟩ := hdvd (p := γ) (by
      have := congrArg (Polynomial.eval 0) g₃'
      simp at this
      exact this.resolve_left hα)
    have g₃ : α * γ = 4 * (2 * Polynomial.X - 1) :=
      mul_left_cancel₀ hX (by linear_combination g₃')
    have g₀ : β * ε = -4 := mul_left_cancel₀ hX (by linear_combination h₀)
    have g₂ : α * δ + β * Polynomial.X ^ 2 * γ = -3 :=
      mul_left_cancel₀ hX (by linear_combination h₂)
    obtain ⟨b, rfl⟩ := hconst g₀
    obtain ⟨e, rfl⟩ := hconst (q := Polynomial.C b) (by rwa [mul_comm])
    have p₃ := congrArg (Polynomial.eval 0) g₃
    have p₂ := congrArg (Polynomial.eval 0) g₂
    have p₁ := congrArg (Polynomial.eval 0) h₁
    have p₀ := congrArg (Polynomial.eval 0) g₀
    have q₃ := congrArg (Polynomial.eval (1 / 2)) g₃
    have q₂ := congrArg (Polynomial.eval (1 / 2)) g₂
    have q₁ := congrArg (Polynomial.eval (1 / 2)) h₁
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one,
      Polynomial.eval_neg] at p₃ p₂ p₁ p₀ q₃ q₂ q₁
    rcases hlin g₃ with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp only [Polynomial.eval_C] at p₃ p₂ p₁ q₃ q₂ q₁
    · have hk : k ≠ 0 := fun h => by simp [h] at p₃
      have hγ : γ.eval (1 / 2) = 0 :=
        (mul_eq_zero.1 (by linear_combination q₃ : k * γ.eval (1 / 2) = 0)).resolve_left hk
      have he : e ≠ 0 := fun h => by simp [h] at p₀
      have hb : b - 4 * k = 0 :=
        (mul_eq_zero.1 (by linear_combination p₀ - 4 * p₁ : (b - 4 * k) * e = 0)).resolve_right he
      exact one_ne_zero (α := ℂ) (by
        linear_combination p₁ + δ.eval (1 / 2) / 4 * hb + q₂ - b / 4 * hγ - q₁)
    · have hk : k ≠ 0 := fun h => by simp [h] at p₃
      have hαh : α.eval (1 / 2) = 0 :=
        (mul_eq_zero.1 (by linear_combination q₃ : α.eval (1 / 2) * k = 0)).resolve_right hk
      have hα0 : α.eval 0 ≠ 0 := fun h => by simp [h] at p₃
      have hke : k - 4 * e = 0 :=
        (mul_eq_zero.1 (by linear_combination p₃ - 4 * p₁ : α.eval 0 * (k - 4 * e) = 0)).resolve_left
          hα0
      exact (by norm_num : (4 : ℂ) ≠ 0) (by
        linear_combination b * hke + 4 * p₀ - 4 * q₂ + 4 * δ.eval (1 / 2) * hαh)

open scoped Polynomial in
/-- The polynomial of the figure-eight knot is irreducible over the complex numbers. -/
theorem irreducible_figureEightPoly : Irreducible (figureEightPoly ℂ) := by
  -- the variables `μ`, `V` from inside, then `λ`
  let μ : ℂ[X][X] := Polynomial.C Polynomial.X
  let V : ℂ[X][X] := Polynomial.X
  let ψ : MvPolynomial (Fin 3) ℂ →+* ℂ[X][X][X] :=
    eval₂Hom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C))
      ![Polynomial.X, Polynomial.C μ, Polynomial.C V]
  let φ : ℂ[X][X][X] →+* MvPolynomial (Fin 3) ℂ := Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1))
      (MvPolynomial.X 2)) (MvPolynomial.X 0)
  have hφψ : φ.comp ψ = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [φ, ψ]) fun i => ?_
    fin_cases i <;> simp [φ, ψ, μ, V]
  have hψ : ψ (figureEightPoly ℂ) =
      Polynomial.C ((V * μ - 1) * μ ^ 2 * V ^ 2) * Polynomial.X ^ 3 +
        Polynomial.C (V * (1 - 2 * μ + 2 * V ^ 2 * μ ^ 4 - V ^ 2 * μ ^ 5)) * Polynomial.X ^ 2 +
        Polynomial.C (-1 + 2 * V * μ - 2 * V ^ 2 * μ ^ 4 + V ^ 3 * μ ^ 5) * Polynomial.X +
        Polynomial.C (μ ^ 2 * V * (1 - μ)) := by
    simp [figureEightPoly, ψ, map_ofNat, sub_eq_add_neg]
  let ev : ℂ[X][X] →+* ℂ[X] := Polynomial.mapRingHom (Polynomial.evalRingHom 2)
  have evμ : ev μ = 2 := by simp [ev, μ, map_ofNat]
  have evV : ev V = Polynomial.X := by simp [ev, V]
  have hirr : Irreducible (ψ (figureEightPoly ℂ)) := by
    rw [hψ]
    refine irreducible_cubic_of_no_linear_factor (fun h => ?_) (fun r h0 h1 => ?_)
      fun α β γ δ ε h₃ h₂ h₁ h₀ => ?_
    · have e := congrArg (fun p => Polynomial.eval (1 : ℂ) (ev p)) h
      simp [evμ, evV] at e
      norm_num at e
    · by_contra hu
      obtain ⟨q, hq, hqr⟩ := WfDvdMonoid.exists_irreducible_factor hu (fun h => by
        have e := congrArg (fun p : ℂ[X][X] => Polynomial.eval (0 : ℂ) (ev p))
          (zero_dvd_iff.1 (h ▸ h1))
        simp [evμ, evV] at e)
      have hpt : ∀ x : ℂ, Polynomial.eval₂RingHom (Polynomial.evalRingHom x) 0 q ≠ 0 := by
        intro x h
        obtain ⟨d, hd⟩ := hqr.trans h1
        have e := congrArg (Polynomial.eval₂RingHom (Polynomial.evalRingHom x) 0) hd
        rw [map_mul, h, zero_mul] at e
        simp [μ, V] at e
      have hne : ∀ p : ℂ[X][X], q ∣ p → Irreducible p →
          (∃ x, Polynomial.eval₂RingHom (Polynomial.evalRingHom x) 0 p = 0) → False := by
        intro p hp hpi ⟨x, hx⟩
        obtain ⟨d, hd⟩ := (hq.associated_of_dvd hpi hp).symm.dvd
        exact hpt x (by rw [hd, map_mul, hx, zero_mul])
      have hμ : Irreducible μ :=
        (Polynomial.prime_C_iff.2 Polynomial.prime_X).irreducible
      have hV : Irreducible V := Polynomial.irreducible_X
      have h1μ : Irreducible (1 - μ) := by
        have : (1 - μ) = Polynomial.C (-(Polynomial.X - Polynomial.C 1)) := by simp [μ]
        rw [this]
        exact (Polynomial.prime_C_iff.2
          ((Associated.refl (Polynomial.X - Polynomial.C (1 : ℂ))).neg_right.prime
            (Polynomial.prime_X_sub_C 1))).irreducible
      rcases hq.prime.dvd_or_dvd (hqr.trans h0) with h | h
      · rcases hq.prime.dvd_or_dvd h with h | h
        · exact hne μ (hq.prime.dvd_of_dvd_pow h) hμ ⟨0, by simp [μ]⟩
        · exact hne V h hV ⟨0, by simp [V]⟩
      · exact hne _ h h1μ ⟨1, by simp [μ]⟩
    · refine no_linear_factor_at_two (α := ev α) (β := ev β) (γ := ev γ) (δ := ev δ) (ε := ev ε)
        ?_ ?_ ?_ ?_ <;>
        simp only [← map_mul, ← map_add, h₃, h₂, h₁, h₀] <;>
        simp [evμ, evV, map_ofNat] <;> ring
  refine ⟨fun h => hirr.not_isUnit (h.map ψ), fun f g hfg => ?_⟩
  have hinv : ∀ x, φ (ψ x) = x := fun x => DFunLike.congr_fun hφψ x
  rcases hirr.isUnit_or_isUnit (by rw [hfg, map_mul]) with h | h
  · exact Or.inl (hinv f ▸ h.map φ)
  · exact Or.inr (hinv g ▸ h.map φ)

/-- The polynomial of the figure-eight knot is prime over the complex numbers. -/
theorem prime_figureEightPoly : Prime (figureEightPoly ℂ) :=
  irreducible_figureEightPoly.prime

/-- An integer that divides the polynomial of the figure-eight knot is a unit. -/
theorem isUnit_of_C_dvd_figureEightPoly {d : ℤ} (h : C d ∣ figureEightPoly ℤ) : IsUnit d := by
  obtain ⟨f, hf⟩ := h
  have := congrArg (aeval (![1, 0, 0] : Fin 3 → ℤ)) hf
  rw [aeval_figureEightPoly, map_mul] at this
  simp at this
  exact IsUnit.of_mul_eq_one (-eval (![1, 0, 0] : Fin 3 → ℤ) f) (by linear_combination this)

/-- The polynomial of the figure-eight knot is irreducible over the integers. -/
theorem irreducible_figureEightPoly_int : Irreducible (figureEightPoly ℤ) := by
  have hι : Function.Injective (map (Int.castRingHom ℂ) : MvPolynomial (Fin 3) ℤ → _) :=
    map_injective _ Int.cast_injective
  refine ⟨fun h => irreducible_figureEightPoly.not_isUnit
    (map_figureEightPoly (Int.castRingHom ℂ) ▸ h.map _), fun f g hfg => ?_⟩
  have key : ∀ f g : MvPolynomial (Fin 3) ℤ, figureEightPoly ℤ = f * g →
      IsUnit (map (Int.castRingHom ℂ) f) → IsUnit f := by
    intro f g h hu
    obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu
    have hd : f = C (coeff 0 f) := by
      refine hι ?_
      have e := congrArg (coeff 0) hc
      rw [coeff_map, coeff_zero_C] at e
      rw [map_C, e, hc]
    exact hd ▸ (isUnit_of_C_dvd_figureEightPoly ⟨g, by rw [← hd, h]⟩).map C
  rcases irreducible_figureEightPoly.isUnit_or_isUnit
      (by rw [← map_figureEightPoly (Int.castRingHom ℂ), hfg, map_mul]) with h | h
  · exact Or.inl (key f g hfg h)
  · exact Or.inr (key g f (by rw [hfg, mul_comm]) h)

end KnotContact
