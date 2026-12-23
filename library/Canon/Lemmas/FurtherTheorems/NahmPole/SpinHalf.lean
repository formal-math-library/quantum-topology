/-
Spin one half does not occur without spin zero.
-/
import Canon.Lemmas.Analysis.NahmPole.CasimirLadder

/-!
# Spin one half in a Lie algebra with an invariant inner product

Let a triple of `su(2)` act on a Lie algebra with an invariant inner product by the bracket.  A
vector `x` of spin one half spans with its images `r, s, y` a copy of the quaternions, on which the
three combinations `[x, r] - [y, s]`, `[x, s] - [r, y]` and `[x, y] - 4 [s, r]` are annihilated by
the triple.  If only zero is, the Jacobi identity makes `4 |[x, r]|² + 4 |[x, s]|² + |[x, y]|²`
vanish, while the inner product of `[x, y]` with the third element of the triple is half the square
of the norm of `x`.  So no vector has spin one half, and the Casimir is at least two.

## Main results

* `FurtherTheorems.NahmPole.eq_zero_of_casimir_eq`: without spin zero there is no spin one half.
* `FurtherTheorems.NahmPole.two_mul_le_casimir_of_centralizer`: the Casimir is at least two.
-/

open NahmPole
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.NahmPole

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {β : V →ₗ[ℝ] V →ₗ[ℝ] V}

/-- The Jacobi identity in the form `⟪[x, a], [b, c]⟫ + ⟪[x, b], [c, a]⟫ + ⟪[x, c], [a, b]⟫ = 0`. -/
theorem inner_bracket_cyclic (hskew : ∀ x p q, ⟪β x p, q⟫ = -⟪p, β x q⟫)
    (hanti : ∀ x y, β x y = -β y x) (hjac : ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z))
    (x a b c : V) :
    ⟪β x a, β b c⟫ + ⟪β x b, β c a⟫ + ⟪β x c, β a b⟫ = 0 := by
  have h : ∀ p q, ⟪β x p, q⟫ = ⟪x, β p q⟫ := fun p q => by
    rw [hanti x p, inner_neg_left, hskew, neg_neg]
  rw [h, h, h, ← inner_add_right, ← inner_add_right, hjac a b c, hanti b (β c a), hanti a c,
    hanti c (β a b)]
  simp [hanti b (β c a)]

variable [FiniteDimensional ℝ V]

/-- **Without spin zero there is no spin one half.**  A triple in a Lie algebra with an invariant
inner product that commutes with nothing but zero has no vector with Casimir three quarters. -/
theorem eq_zero_of_casimir_eq (hskew : ∀ x p q, ⟪β x p, q⟫ = -⟪p, β x q⟫)
    (hanti : ∀ x y, β x y = -β y x) (hjac : ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z))
    {t : Fin 3 → V} (hb : IsTriple fun a => β (t a)) (h0 : ∀ p, (∀ a, β (t a) p = 0) → p = 0)
    {z : V} (hz : casimir (fun a => β (t a)) z = (3 / 4 : ℝ) • z) : z = 0 := by
  by_contra hz0
  obtain ⟨x, y, r, s, hx0, ⟨x0, y0, r0, s0⟩, ⟨x1, y1, r1, s1⟩, x2, y2, r2, s2⟩ :=
    exists_spin_half (fun a => hskew (t a)) hb hz hz0
  have hself : ∀ p, β p p = 0 := fun p => by
    have := hanti p p
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have key : ∀ p, β (t 0) p = 0 → β (t 1) p = 0 → β (t 2) p = 0 → p = 0 := fun p e0 e1 e2 =>
    h0 p fun a => by fin_cases a <;> assumption
  -- three combinations of brackets are annihilated by the triple
  obtain ⟨e1, e2, e3⟩ : β x r - β y s = 0 ∧ β x s - β r y = 0 ∧ β x y - (4 : ℝ) • β s r = 0 := by
    refine ⟨key _ ?_ ?_ ?_, key _ ?_ ?_ ?_, key _ ?_ ?_ ?_⟩ <;>
      simp only [map_sub, map_neg, map_smul, hjac (t _), x0, y0, r0, s0, x1, y1, r1, s1, x2, y2, r2,
        s2, LinearMap.smul_apply, LinearMap.neg_apply, hself, hanti s, hanti r x, hanti r y,
        hanti y x] <;>
      module
  have hxy : β x y = 0 := by
    have := inner_bracket_cyclic hskew hanti hjac x r y s
    rw [← sub_eq_zero.1 e1, ← sub_eq_zero.1 e2,
      show β s r = (1 / 4 : ℝ) • β x y by rw [sub_eq_zero.1 e3]; module,
      real_inner_smul_right] at this
    refine inner_self_eq_zero (𝕜 := ℝ) |>.1 ?_
    nlinarith [real_inner_self_nonneg (x := β x r), real_inner_self_nonneg (x := β x s),
      real_inner_self_nonneg (x := β x y)]
  have : ⟪β x y, t 2⟫ = (1 / 2 : ℝ) * ⟪x, x⟫ := by
    rw [hanti, inner_neg_left, hskew, neg_neg, hanti, y2, ← neg_smul, real_inner_smul_right]
    norm_num
  rw [hxy, inner_zero_left] at this
  exact hx0 (inner_self_eq_zero (𝕜 := ℝ) |>.1 (by linarith))

/-- **The Casimir is at least two** for a triple that commutes with nothing but zero in a Lie
algebra with an invariant inner product. -/
theorem two_mul_le_casimir_of_centralizer (hskew : ∀ x p q, ⟪β x p, q⟫ = -⟪p, β x q⟫)
    (hanti : ∀ x y, β x y = -β y x) (hjac : ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z))
    {t : Fin 3 → V} (hb : IsTriple fun a => β (t a)) (h0 : ∀ p, (∀ a, β (t a) p = 0) → p = 0)
    (p : V) : 2 * ⟪p, p⟫ ≤ ⟪p, casimir (fun a => β (t a)) p⟫ :=
  two_mul_le_casimir_of_eigenvalue (fun a => hskew (t a)) hb h0
    (fun _ => eq_zero_of_casimir_eq hskew hanti hjac hb h0) p

end FurtherTheorems.NahmPole
