/-
The parity of the dots on a foam of Khovanov with a non-zero value.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovFoam
import Mathlib.Algebra.BigOperators.Fin

/-!
# Dots and singular curves

A pre-foam with a non-zero value has, modulo two, as many dots as singular circles.

## Main results

* `KhovanovFoam.PreFoam.even_dots_add_card`: the parity.
* `KhovanovFoam.neg_one_pow_card_mul_value`: a sign given by the singular curves of a foam is one
  given by its dots.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation

namespace PreFoam

variable (P : PreFoam)

/-- A pre-foam with a non-zero value has, modulo two, as many dots as singular circles. -/
theorem even_dots_add_card (h : P.value ≠ 0) : Even (∑ f, P.dots f + Nat.card P.Circle) := by
  classical
  obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : ∀ C, ∑ i, (2 - (n C i : ℕ)) = 3 := fun C => by
    have hC : thetaValue (fun i => n C i) ≠ 0 := fun h0 => hn (mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ C) (by rw [h0, neg_zero])) _)
    have key : ∀ n : Fin 3 → Fin 3, thetaValue (fun i => n i) ≠ 0 → ∑ i, (2 - (n i : ℕ)) = 3 := by
      decide
    exact key _ hC
  have h2 : ∀ f, Even (P.dots f + P.cutDots n f) := fun f => by
    have hf : surfaceValue (P.genus f) (P.dots f + P.cutDots n f) ≠ 0 := fun h0 =>
      hn (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ f) h0))
    unfold surfaceValue at hf
    split_ifs at hf with h h
    · exact h.2 ▸ even_two
    · exact h.2 ▸ Even.zero
    · exact absurd rfl hf
  have h3 : ∑ f, P.cutDots n f = 3 * Nat.card P.Circle := by
    unfold cutDots
    rw [Finset.sum_comm, Nat.card_eq_fintype_card, ← Finset.card_univ, mul_comm, ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_congr rfl fun C _ => Finset.sum_comm.trans (Eq.trans ?_ (h1 C))
    exact Finset.sum_congr rfl fun i _ =>
      Fintype.sum_ite_eq (P.annulus C i) fun _ => 2 - (n C i : ℕ)
  have h4 := Finset.even_sum (s := Finset.univ) _ fun f _ => h2 f
  rw [Finset.sum_add_distrib, h3] at h4
  rw [Nat.even_iff] at h4 ⊢
  omega

end PreFoam

/-- The value of a closed foam is zero unless there are, modulo two, as many dots as singular
curves. -/
theorem neg_one_pow_card_mul_value {T : ℕ} (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ)
    (dots : Fin T → ℕ) : (-1 : ℤ) ^ Nat.card (SingularCurve vertex) * value vertex dots =
      (-1) ^ (∑ t, dots t) * value vertex dots := by
  classical
  by_cases h : value vertex dots = 0
  · rw [h, mul_zero, mul_zero]
  let _ : Fintype (Facet vertex) := Fintype.ofFinite _
  have h1 := (preFoam vertex dots).even_dots_add_card h
  have h2 : ∑ f, (preFoam vertex dots).dots f = ∑ t, dots t :=
    Finset.sum_fiberwise Finset.univ (facetOf vertex) dots
  rw [h2] at h1
  rw [neg_one_pow_congr (Nat.even_add.1 h1)]

end KhovanovFoam
