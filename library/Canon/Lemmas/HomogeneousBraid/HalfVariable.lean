/-
The coloured Jones function in `T = q ^ (1 / 2)` and its recurrence polynomials.
-/
import Canon.Lemmas.HomogeneousBraid.Unnormalized
import Canon.Lemmas.QHolonomic.SquaredVariable
import Canon.Lemmas.QHolonomic.AJParity
import Canon.Lemmas.QHolonomic.IntegralRecurrence

/-!
# The variable `q ^ (1 / 2)`

The coloured Jones function of a word lies in `ℚ[t², t⁻²]`; at `t² = e ^ (ħ / 2)` it is its
expansion at `t = e ^ (ħ / 4)`.  A recurrence polynomial in `T = t²` kills it at all but finitely
many colours, hence kills the series whose values it gives there.

* `HomogeneousBraid.exists_eval₂_sq_eq_wordFunction`: the function in the variable `T`.
* `HomogeneousBraid.operatorSupport`, `HomogeneousBraid.operatorCoeff`: the monomials of an
  operator.
* `HomogeneousBraid.exists_forall_sum_evalColour_eq_zero`: the recursion of the series.

Lemma-level file: no notion of the library is defined here.
-/

open LaurentPolynomial

namespace HomogeneousBraid

variable (t : ℚ[T;T⁻¹]ˣ)

/-- The coloured Jones function of a word is a function of `t²`. -/
theorem exists_eval₂_sq_eq_wordFunction (ht : (t : ℚ[T;T⁻¹]) = T 1) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) (n : ℤ) :
    ∃ x, eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) x = ColoredJones.wordFunction ℚ m w n := by
  obtain ⟨x, y, hxy⟩ :=
    QHolonomic.exists_eval₂_sq_add t ht (ColoredJones.wordFunction ℚ m w n)
  set τ : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹] := eval₂ C (-t) with hτ
  set σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
    eval₂ (Int.castRingHom ℤ[T;T⁻¹]) (-(isUnit_T (R := ℤ) 1).unit) with hσ
  have hστ : τ.comp (eval₂ (Int.castRingHom ℚ[T;T⁻¹]) t) =
      (eval₂ (Int.castRingHom ℚ[T;T⁻¹]) t).comp σ := by
    refine QHolonomic.laurent_ringHom_ext ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, eval₂_T, zpow_one, ht, hτ, eval₂_T, zpow_one,
      hσ, eval₂_T, zpow_one, Units.val_neg, Units.val_neg, IsUnit.unit_spec, map_neg, eval₂_T,
      zpow_one]
  have hfix : τ (ColoredJones.wordFunction ℚ m w n) = ColoredJones.wordFunction ℚ m w n := by
    rw [QHolonomic.wordFunction_eq_eval₂_intCast t ht, ← RingHom.comp_apply, hστ,
      RingHom.comp_apply, ColoredJones.map_wordFunction_of_map_T σ (by
        rw [hσ, eval₂_T, zpow_one, Units.val_neg, IsUnit.unit_spec])]
  have heven : ∀ z, τ (eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) z) = eval₂ C (t ^ 2) z := by
    intro z
    induction z using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T k a =>
      rw [QHolonomic.eval₂_sq_C_mul_T t ht, hτ, eval₂_C_mul_T, Even.neg_zpow (even_two_mul k),
        QHolonomic.laurent_val_zpow t ht]
  rw [hxy, map_add, map_mul, heven, heven, hτ, eval₂_T, zpow_one, Units.val_neg, ht] at hfix
  have hy : eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) y = 0 := by
    have h1 : T 1 * eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) y = 0 := by
      linear_combination (norm := skip) (C (1 / 2 : ℚ)) * hfix.symm
      have h2 : C (1 / 2 : ℚ) * (2 : ℚ[T;T⁻¹]) = 1 := by
        rw [← map_ofNat (C : ℚ →+* ℚ[T;T⁻¹]) 2, ← map_mul]
        norm_num
      linear_combination -(T 1 * eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) y) * h2
    exact (isUnit_T 1).mul_right_eq_zero.1 h1
  exact ⟨x, by rw [hxy, hy, mul_zero, add_zero]⟩

/-- At `t² = e ^ (ħ / 2)` the function of `t²` is its expansion at `t = e ^ (ħ / 4)`. -/
theorem expandAtExp_eq_expExpansion (ht : (t : ℚ[T;T⁻¹]) = T 1) {m : ℕ}
    {w : List (Fin (m - 1) × Bool)} {n : ℤ} {x : ℚ[T;T⁻¹]}
    (hx : eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) x = ColoredJones.wordFunction ℚ m w n) :
    expandAtExp x = expExpansion (1 / 4) (ColoredJones.wordFunction ℤ m w n) := by
  set e : ℚ[T;T⁻¹] →+* PowerSeries ℚ := eval₂ PowerSeries.C (PowerSeries.expUnitB (1 / 4)) with he
  have h1 : ∀ z, e (eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) z) = expandAtExp z := by
    intro z
    induction z using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | C_mul_T k a =>
      rw [QHolonomic.eval₂_sq_C_mul_T t ht, expandAtExp_C_mul_T, he, eval₂_C_mul_T,
        PowerSeries.expUnit_zpow]
      congr 3
      push_cast
      ring
  have h2 : e.comp (eval₂ (Int.castRingHom ℚ[T;T⁻¹]) t) = expExpansion (1 / 4) := by
    refine QHolonomic.laurent_ringHom_ext ?_
    rw [RingHom.comp_apply, eval₂_T, zpow_one, ht, he, eval₂_T,
      LaurentPolynomial.expExpansion_T_eq_expUnit, zpow_one]
    norm_num
  rw [← h1, hx, QHolonomic.wordFunction_eq_eval₂_intCast t ht, ← RingHom.comp_apply, h2]

/-- The monomials `T ^ e M ^ i L ^ j` of an operator, as triples `(j, i, e)`. -/
noncomputable def operatorSupport (α : Polynomial (Polynomial ℚ[T;T⁻¹])) :
    Finset (ℤ × ℤ × ℤ) :=
  (α.support.sigma fun j => (α.coeff j).support.sigma fun i =>
      ((α.coeff j).coeff i).coeff.support).map
    ⟨fun p => ((p.1 : ℤ), (p.2.1 : ℤ), p.2.2), fun p q h => by
      obtain ⟨a, b, c⟩ := p
      obtain ⟨a', b', c'⟩ := q
      simp only [Prod.mk.injEq, Nat.cast_inj] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl⟩

/-- The coefficient of the monomial `(j, i, e)` of an operator. -/
noncomputable def operatorCoeff (α : Polynomial (Polynomial ℚ[T;T⁻¹])) (a : ℤ × ℤ × ℤ) : ℚ :=
  ((α.coeff a.1.toNat).coeff a.2.1.toNat).coeff a.2.2

/-- The sum over the monomials of an operator. -/
theorem sum_operatorSupport {M : Type*} [AddCommMonoid M]
    (α : Polynomial (Polynomial ℚ[T;T⁻¹])) (g : ℤ × ℤ × ℤ → ℚ → M) :
    ∑ a ∈ operatorSupport α, g a (operatorCoeff α a) =
      ∑ j ∈ α.support, ∑ i ∈ (α.coeff j).support,
        ((α.coeff j).coeff i).coeff.sum fun e c => g ((j : ℤ), (i : ℤ), e) c := by
  rw [operatorSupport, Finset.sum_map, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => rfl

/-- **The recursion of the series.**  A recurrence polynomial of the function in `T` kills the
series with the values of that function at all but finitely many colours. -/
theorem exists_forall_sum_evalColour_eq_zero (ht : (t : ℚ[T;T⁻¹]) = T 1) {m : ℕ}
    (w : List (Fin (m + 1 - 1) × Bool)) (J : ℤ → ℚ[T;T⁻¹])
    (hJ : ∀ n, eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n) =
      ColoredJones.wordFunction ℚ (m + 1) w n)
    {α : Polynomial (Polynomial ℚ[T;T⁻¹])} (hα : QHolonomic.IsRecurrencePolynomial t J α)
    {W : PowerSeries (PowerSeries ℚ)}
    (hW : ∀ n : ℤ, evalColour n (W * PowerSeries.C halfColour) =
      MelvinMorton.expHalfSub *
        expExpansion (1 / 4) (ColoredJones.wordFunction ℤ (m + 1) w n)) :
    ∃ N₀ : ℕ, ∀ n : ℤ, N₀ ≤ n.natAbs →
      ∑ a ∈ operatorSupport α, PowerSeries.C (operatorCoeff α a) *
        ((PowerSeries.expUnitB ((a.2.1 : ℚ) * n + (a.2.2 : ℚ) / 2) : (PowerSeries ℚ)ˣ) :
          PowerSeries ℚ) * evalColour ((n : ℚ) + a.1) (W * PowerSeries.C halfColour) = 0 := by
  obtain ⟨-, ⟨s, hs, hs'⟩, -⟩ := (QHolonomic.isRecurrencePolynomial_iff_forall_eval t J α).1 hα
  have hfin : {n : ℤ | s.IsRoot ((t ^ (2 * n) : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹])}.Finite := by
    refine ((Polynomial.finite_setOfPred_isRoot hs).preimage ?_)
    intro a _ b _ hab
    have h := congrArg LaurentPolynomial.degree hab
    dsimp only at h
    rw [QHolonomic.laurent_val_zpow t ht, QHolonomic.laurent_val_zpow t ht, degree_T, degree_T,
      WithBot.coe_inj] at h
    omega
  obtain ⟨B, hB⟩ := (hfin.image Int.natAbs).bddAbove
  refine ⟨B + 1, fun n hn => ?_⟩
  have hzero : (α.sum fun j a =>
      a.eval ((t ^ (2 * n) : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) * J (n + j)) = 0 := by
    refine (mul_eq_zero.1 (hs' n)).resolve_left fun h => ?_
    have := hB ⟨n, h, rfl⟩
    omega
  rw [sum_operatorSupport α fun a c => PowerSeries.C c *
    ((PowerSeries.expUnitB ((a.2.1 : ℚ) * n + (a.2.2 : ℚ) / 2) : (PowerSeries ℚ)ˣ) :
      PowerSeries ℚ) * evalColour ((n : ℚ) + a.1) (W * PowerSeries.C halfColour)]
  have h := congrArg (fun z => MelvinMorton.expHalfSub * expandAtExp z) hzero
  rw [map_zero, mul_zero] at h
  rw [← h, Polynomial.sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : ∀ p : ℚ[T;T⁻¹], (p.coeff.sum fun e c => PowerSeries.C c *
      ((PowerSeries.expUnitB ((e : ℚ) / 2) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) =
        expandAtExp p := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, ← hp, ← hq, AddMonoidAlgebra.coeff_add]
      exact Finsupp.sum_add_index' (by simp) (by intros; rw [map_add, add_mul])
    | C_mul_T k a =>
      rw [expandAtExp_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
      exact Finsupp.sum_single_index (by simp)
  rw [map_mul, map_mul, ← hp, Finsupp.sum, Finsupp.sum,
    expandAtExp_eq_expExpansion t ht (hJ (n + j)), Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hT : expandAtExp (((t ^ (2 * n) : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ i) =
      ((PowerSeries.expUnitB ((i : ℚ) * n) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
    rw [QHolonomic.laurent_val_zpow t ht, T_pow, ← one_mul (T _), ← map_one C,
      expandAtExp_C_mul_T, map_one, one_mul]
    congr 2
    push_cast
    ring
  have hv := hW (n + j)
  push_cast at hv ⊢
  rw [hv, hT, PowerSeries.expUnit_add, Units.val_mul]
  ring

end HomogeneousBraid
