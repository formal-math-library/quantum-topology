/-
Polynomials without variable factors are determined by their zeros in the torus.
-/
import Canon.Lemmas.FurtherTheory.AugmentationSlice.Pullback
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Zero sets and the torus

* `FurtherTheory.not_X_dvd_map_of_not_X_dvd`: extending the coefficients creates no variable
  factor.
* `FurtherTheory.zeroLocus_eq_purePart_of_forall_ne_zero`: a hypersurface without coordinate
  hyperplanes is the codimension-one part of the closure of a subset of the torus as soon as
  both agree on the torus.
-/

noncomputable section

namespace FurtherTheory

open MvPolynomial

/-- A variable divides a polynomial with integer coefficients when it divides it over `ℂ`. -/
theorem not_X_dvd_map_of_not_X_dvd {σ : Type*} {A : MvPolynomial σ ℤ} {i : σ}
    (h : ¬ X i ∣ A) : ¬ X i ∣ map (Int.castRingHom ℂ) A := by
  classical
  refine fun hd => h ?_
  rw [X_dvd_iff_modMonomial_eq_zero] at hd ⊢
  ext m
  have := congrArg (coeff m) hd
  by_cases hm : Finsupp.single i 1 ≤ m
  · rw [coeff_modMonomial_of_le _ hm, coeff_zero]
  · rw [coeff_modMonomial_of_not_le _ hm, coeff_map, coeff_zero] at this
    rw [coeff_modMonomial_of_not_le _ hm, coeff_zero]
    simpa using this

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [IsAlgClosed K] {d : ℕ}

omit [Fintype σ] [IsAlgClosed K] in
/-- No variable divides every polynomial that vanishes on a subset of the torus that is not
dense. -/
theorem exists_mem_not_X_dvd {V : Set (σ → K)} (hV : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (hne : vanishingIdeal K V ≠ ⊥) (i : σ) : ∃ g ∈ vanishingIdeal K V, ¬ X i ∣ g := by
  obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  induction hk : g.totalDegree using Nat.strong_induction_on generalizing g with
  | _ k ih =>
    by_cases hd : X i ∣ g
    · obtain ⟨c, rfl⟩ := hd
      obtain ⟨hX, hc⟩ := mul_ne_zero_iff.1 hg0
      refine ih c.totalDegree ?_ c (fun x hx => ?_) hc rfl
      · rw [← hk, totalDegree_mul_of_isDomain hX hc, totalDegree_X]
        omega
      · have := hg x hx
        rw [map_mul, aeval_X, mul_eq_zero] at this
        exact this.resolve_left (hV x hx i)
    · exact ⟨g, hg, hd⟩

/-- If a prime other than the variables vanishes in the torus only where `g` does, it divides
`g`. -/
theorem dvd_of_forall_ne_zero {f g : MvPolynomial σ K} (hf : Prime f) (hX : ∀ i, ¬ f ∣ X i)
    (h : ∀ y : σ → K, (∀ i, y i ≠ 0) → aeval y f = 0 → aeval y g = 0) : f ∣ g := by
  have hm : g * ∏ i, X i ∈ vanishingIdeal K (zeroLocus K (Ideal.span {f})) := by
    intro y hy
    by_cases hy' : ∀ i, y i ≠ 0
    · rw [map_mul, h y hy' (hy f (Ideal.mem_span_singleton_self f)), zero_mul]
    · push Not at hy'
      obtain ⟨i, hi⟩ := hy'
      rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi), mul_zero]
  have hprime : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).2 hf
  rw [vanishingIdeal_zeroLocus_eq_radical, hprime.radical, Ideal.mem_span_singleton] at hm
  refine (hf.dvd_or_dvd hm).resolve_right fun hp => ?_
  obtain ⟨i, -, hi⟩ := hf.exists_mem_finset_dvd hp
  exact hX i hi

/-- A hypersurface that contains no coordinate hyperplane is the part of codimension one of the
closure of a subset of the torus when it is so within the torus. -/
theorem zeroLocus_eq_purePart_of_forall_ne_zero (hd : Fintype.card σ = d + 1)
    {A : MvPolynomial σ K} (hA : ∀ i, ¬ X i ∣ A) {V : Set (σ → K)}
    (hV : ∀ x ∈ V, ∀ i, x i ≠ 0)
    (h : ∀ p : σ → K, (∀ i, p i ≠ 0) → (aeval p A = 0 ↔ p ∈ purePart K d V)) :
    zeroLocus K (Ideal.span {A}) = purePart K d V := by
  obtain ⟨i₀⟩ : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have hA0 : A ≠ 0 := fun e => hA i₀ (e ▸ dvd_zero _)
  refine Set.Subset.antisymm (fun x hx => ?_) fun x hx g hg => ?_
  · obtain ⟨f, hf, hfA, hfx⟩ :=
      exists_prime_dvd_aeval_eq_zero hA0 (hx A (Ideal.mem_span_singleton_self A))
    have hfX : ∀ i, ¬ f ∣ X i := fun i hi =>
      hA i ((hf.associated_of_dvd (X_prime (i := i)) hi).symm.dvd.trans hfA)
    have hAy : ∀ y : σ → K, aeval y f = 0 → aeval y A = 0 := fun y hy => by
      obtain ⟨c, rfl⟩ := hfA
      rw [map_mul, hy, zero_mul]
    by_cases hne : vanishingIdeal K V = ⊥
    · refine absurd (isUnit_of_dvd_one (dvd_of_forall_ne_zero (g := 1) hf hfX fun y hy hfy => ?_))
        hf.not_isUnit
      have := (h y hy).1 (hAy y hfy)
      rw [purePart_eq_empty_of_vanishingIdeal_eq_bot hd hne] at this
      exact this.elim
    refine (mem_purePart_iff_exists_prime hd hne x).2 ⟨f, hf, hfx, fun a ha => ?_⟩
    refine dvd_of_forall_ne_zero hf hfX fun y hy hfy => ?_
    obtain ⟨p, -, hpy, hp⟩ := (mem_purePart_iff_exists_prime hd hne y).1 ((h y hy).1 (hAy y hfy))
    obtain ⟨c, rfl⟩ := hp a ha
    rw [map_mul, hpy, zero_mul]
  · by_cases hne : vanishingIdeal K V = ⊥
    · rw [purePart_eq_empty_of_vanishingIdeal_eq_bot hd hne] at hx
      exact hx.elim
    obtain ⟨f, hf, hfx, hdvd⟩ := (mem_purePart_iff_exists_prime hd hne x).1 hx
    have hfA : f ∣ A := by
      refine dvd_of_forall_ne_zero hf (fun i hi => ?_) fun y hy hfy =>
        (h y hy).2 ((mem_purePart_iff_exists_prime hd hne y).2 ⟨f, hf, hfy, hdvd⟩)
      obtain ⟨g', hg', hX'⟩ := exists_mem_not_X_dvd hV hne i
      exact hX' ((hf.associated_of_dvd (X_prime (i := i)) hi).symm.dvd.trans (hdvd g' hg'))
    obtain ⟨c, rfl⟩ := (hfA.trans (Ideal.mem_span_singleton.1 hg))
    rw [map_mul, hfx, zero_mul]

end FurtherTheory
