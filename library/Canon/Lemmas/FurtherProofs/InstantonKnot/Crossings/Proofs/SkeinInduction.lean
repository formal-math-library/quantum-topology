/-
Skein functions on the circle closures of knots, and the Alexander polynomial.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Braid.ClosedBraid.SameCycle
import Canon.Lemmas.Braid.ClosureStrands
import Canon.Lemmas.Braid.ConwayRealisation
import Canon.Lemmas.LaurentPolynomial.SeifertDeterminant
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventCircles
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.BraidInduction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Crossing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Proofs.SplitLink
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SignedBox
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SplitClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.UnknotClosure

/-!
# Skein functions and the Alexander polynomial

The twist at a crossing of a closed braid is a surgery on its circle closures, and another surgery
along the same circle gives the circle closures of the smoothing.  So a skein function takes on a
circle closure with first Betti number `b` of the closure of a braid `β` the value
`-z ^ (b - 3) ∇(z)`, where `∇` is the Conway polynomial of `β` and `z = t ^ (1 / 2) - t ^ (-1 / 2)`.

## Main results

* `InstantonKnot.Marked.IsSkeinFunction.mul_pow_three`: the value on closed braids.
* `InstantonKnot.Marked.IsSkeinFunction.eq_neg_alexander`: the value on knots.
-/

open Braid Braid.BraidGroup Knot LaurentPolynomial
open Burau (conwayPolynomial)
open scoped Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A Laurent polynomial in `t` written in the variable `t ^ (1 / 2)`. -/
private abbrev double : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))

variable {χ : Marked → ℤ[T;T⁻¹]} {n : ℕ}

private theorem double_sub_two_add : double (T 1 - 2 + T (-1)) = (T 1 - T (-1)) ^ 2 := by
  have h : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  rw [map_add, map_sub, map_ofNat, mapDomainRingHom_mulLeft_two_apply,
    mapDomainRingHom_mulLeft_two_apply, mapDomain_two_mul_T, mapDomain_two_mul_T,
    show (2 * 1 : ℤ) = 1 + 1 by rfl, show (2 * -1 : ℤ) = -1 + -1 by rfl, T_add, T_add]
  linear_combination 2 * h

/-- The smoothing of a crossing of a closed braid changes the parity of the number of components. -/
private theorem even_add_iff_of_isClosure {m m₀ : ℕ} {α γ : BraidGroup n} {i : Fin (n - 1)}
    {s : ℤˣ} {L : Link (𝓡 3) R3 m} {L₀ : Link (𝓡 3) R3 m₀}
    (h : IsClosure (α * σ i ^ (s : ℤ) * γ) L) (h₀ : IsClosure (α * γ) L₀) :
    Even (m + n) ↔ ¬ Even (m₀ + n) := by
  have h1 := GlFoam.even_card_cycles_add_card_iff (toPerm n (α * σ i ^ (s : ℤ) * γ))
  have h2 := GlFoam.even_card_cycles_add_card_iff (toPerm n (α * γ))
  rw [h.card_eq, Fintype.card_fin] at h1
  rw [h₀.card_eq, Fintype.card_fin] at h2
  have h3 : Equiv.Perm.sign (toPerm n (σ i ^ (s : ℤ))) = -1 := by
    have h4 : Equiv.Perm.sign (adjSwap n i) = -1 :=
      Equiv.Perm.sign_swap fun h => by simp [Fin.ext_iff] at h
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [toPerm_σ, h4]
  rw [h1, h2, map_mul, map_mul, map_mul, map_mul, h3, map_mul, map_mul, mul_neg_one, neg_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (toPerm n α) * Equiv.Perm.sign (toPerm n γ)) with
    h | h <;> simp [h]

/-- The function has the expected value on the circle closures of the closures of a braid. -/
private def HasValue (χ : Marked → ℤ[T;T⁻¹]) (n : ℕ) (β : BraidGroup n) : Prop :=
  ∀ (_ : NeZero n) {m : ℕ} {L : Link (𝓡 3) R3 m}, IsClosure β L →
    ∀ {A : Marked}, A.Closes L.toSphere → 3 ≤ A.betti → Even (A.betti + m) →
      double (χ A) * (T 1 - T (-1)) ^ 3 =
        -(T 1 - T (-1)) ^ A.betti * Polynomial.aeval (T 1 - T (-1)) (conwayPolynomial β)

private theorem HasValue.of_markovEquiv {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y)
    (hx : HasValue χ x.1 x.2) : HasValue χ y.1 y.2 := by
  intro hy m L hL A hA
  have : NeZero x.1 := ⟨fun h0 => hy.out (h.fst_eq_zero_iff.1 h0)⟩
  rw [← Burau.conwayPolynomial_spec.1 x.1 y.1 x.2 y.2 h]
  exact hx this (h.isClosure_iff.2 hL) hA

/-- The circle closures of the unknot. -/
private theorem hasValue_one (hχ : Marked.IsSkeinFunction χ) : HasValue χ 1 1 := by
  intro _ m L hL A hA hb he
  obtain rfl : m = 1 := hL.card_eq.symm.trans ClosedBraid.isClosure_one_unknot.card_eq
  have h1 := (hA.of_equivalent
    (Link.equivalent_toSphere_iff.2 (hL.equivalent ClosedBraid.isClosure_one_unknot))).isProduct
  obtain ⟨k, hk⟩ : ∃ k, A.betti = 2 * k + 3 := by
    obtain ⟨l, hl⟩ := he
    exact ⟨l - 2, by omega⟩
  rw [hχ.isProduct h1, Burau.conwayPolynomial_one_strand, hk, map_one, mul_one, map_neg, map_pow,
    double_sub_two_add, show (2 * k + 3 - 3) / 2 = k by omega, pow_add, pow_mul, neg_mul]

/-- The circle closures of split links. -/
private theorem hasValue_inclSucc (hχ : Marked.IsSkeinFunction χ) (α : BraidGroup (n + 1)) :
    HasValue χ (n + 2) (inclSucc (n + 1) α) := by
  intro _ m L hL A hA _ _
  have h0 : conwayPolynomial (inclSucc (n + 1) α) = 0 := by
    cases n with
    | zero =>
      have := subsingleton_of_le_one (n := 1) le_rfl
      rw [Subsingleton.elim α 1, map_one]
      exact Burau.conwayPolynomial_two_one
    | succ n => exact conwayPolynomial_inclSucc α
  rw [hχ.apply_eq_zero_of_isSplitLink (isSplitLink_of_isClosure_inclSucc α hL) hA, h0, map_zero,
    map_zero, zero_mul, mul_zero]

/-- The surgery triangle at a crossing. -/
private theorem HasValue.crossing (hχ : Marked.IsSkeinFunction χ) {α γ : BraidGroup n}
    {i : Fin (n - 1)} {s : ℤˣ} (h₀ : HasValue χ n (α * γ))
    (h : HasValue χ n (α * σ i ^ (-(s : ℤ)) * γ)) : HasValue χ n (α * σ i ^ (s : ℤ) * γ) := by
  intro hn m L' hL' A hA' hb he
  obtain ⟨m', L, a, b, Φ, hbox, hL, htw, ⟨m₀, L₀, hL₀, hsm⟩, hΦ⟩ :=
    exists_isBox_crossing_of_sign i α γ s
  obtain rfl : m = m' := hL'.card_eq.symm.trans hL.card_eq
  have hA := hA'.of_equivalent (Link.equivalent_toSphere_iff.2 (hL'.equivalent hL))
  obtain ⟨L₁, hL₁⟩ := hbox.exists_twistedLink
  obtain ⟨B, C, hB, hC, hbB, hbC, h1, h2⟩ := hA.exists_crossing hbox s hΦ hL₁ hsm
  have e1 := h hn (htw L₁ hL₁) hB (hbB ▸ hb) (hbB ▸ he)
  have e2 := h₀ hn hL₀ hC (by omega) (by
    have hp := even_add_iff_of_isClosure hL hL₀
    rw [Nat.even_iff, Nat.even_iff] at hp
    rw [Nat.even_iff] at he ⊢
    omega)
  have e3 := congrArg (Polynomial.aeval (T 1 - T (-1) : ℤ[T;T⁻¹]))
    (Burau.conwayPolynomial_mul_σ_mul_sub α γ i)
  rw [map_sub, map_mul, Polynomial.aeval_X] at e3
  rw [hbB] at e1
  rw [hbC, pow_succ] at e2
  rcases Int.units_eq_one_or s with rfl | rfl
  · have e4 := congrArg double (hχ.triangle_thd (h1 rfl) hbC)
    rw [map_sub] at e4
    simp only [Units.val_one, zpow_one, zpow_neg] at e1 ⊢
    linear_combination (T 1 - T (-1)) ^ 3 * e4 + e1 + e2 + (T 1 - T (-1)) ^ A.betti * e3
  · have e4 := congrArg double (hχ.triangle_snd (h2 rfl) hbC)
    rw [map_sub] at e4
    simp only [Units.val_neg, Units.val_one, zpow_one, zpow_neg, neg_neg] at e1 ⊢
    linear_combination -(T 1 - T (-1)) ^ 3 * e4 + e1 - e2 - (T 1 - T (-1)) ^ A.betti * e3

/-- **The value of a skein function** on a circle closure with first Betti number `b` of the closure
of a braid is `-z ^ (b - 3)` times the Conway polynomial of the braid. -/
theorem Marked.IsSkeinFunction.mul_pow_three (hχ : Marked.IsSkeinFunction χ) [NeZero n]
    {β : BraidGroup n} {m : ℕ} {L : Link (𝓡 3) R3 m} (hL : IsClosure β L) {A : Marked}
    (hA : A.Closes L.toSphere) (hb : 3 ≤ A.betti) (he : Even (A.betti + m)) :
    AddMonoidAlgebra.mapDomain (fun k : ℤ => 2 * k) (χ A) * (T 1 - T (-1)) ^ 3 =
      -(T 1 - T (-1)) ^ A.betti * Polynomial.aeval (T 1 - T (-1)) (conwayPolynomial β) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  refine forall_braidGroup_of_skein (P := HasValue χ) (fun x y => HasValue.of_markovEquiv)
    (hasValue_one hχ) (fun n => hasValue_inclSucc hχ) (fun n α γ i h₀ => ⟨fun h => ?_, fun h => ?_⟩)
    k β inferInstance hL hA hb he
  · simpa using HasValue.crossing hχ (s := -1) h₀ (by simpa using h)
  · simpa using HasValue.crossing hχ (s := 1) h₀ (by simpa using h)

/-- **Skein functions and the Alexander polynomial.**  On a circle closure of a knot with first
Betti number `3` a skein function is minus the normalised Alexander polynomial. -/
theorem Marked.IsSkeinFunction.eq_neg_alexander (hχ : Marked.IsSkeinFunction χ)
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {A : Marked}
    (hA : A.Closes K) (hb : A.betti = 3) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) : χ A = -Δ := by
  obtain ⟨L, n, β, hK, hβ⟩ := Alexander.exists_isClosure_of_knot K
  have := hβ.neZero
  have h1 := hχ.mul_pow_three hβ (hA.of_equivalent hK.equivalent) hb.ge (by rw [hb]; decide)
  rw [hb, Burau.aeval_conwayPolynomial_of_even β
    (Burau.even_sub_toAdd_exponentSum_of_isCycleOn β ⟨Set.bijOn_univ.2 (Equiv.bijective _),
      fun i _ j _ => hβ.sameCycle_toPerm i j⟩),
    ← Alexander.IsConwayNormalized.eq_alexander_of_isClosure hΔ.2 hΔ.1 hK hβ] at h1
  have hz : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
    have h' := congrArg LaurentPolynomial.degree (sub_eq_zero.1 h)
    rw [degree_T, degree_T] at h'
    exact absurd (WithBot.coe_injective h') (by decide)
  refine AddMonoidAlgebra.mapDomain_injective (mul_right_injective₀ (two_ne_zero (α := ℤ)))
    (mul_right_cancel₀ (pow_ne_zero 3 hz) (h1.trans ?_))
  show _ = double (-Δ) * _
  rw [map_neg, neg_mul, neg_mul, mul_comm]
  rfl

end FurtherProofs.InstantonKnot
