/-
Four parabolic punctures of a real representation without elliptic elements.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

/-!
# The sign of a sphere with four punctures

The fundamental group of a sphere with four punctures is free on three generators `a`, `b`, `c`, and
the loops round the punctures are conjugate to `a`, `b`, `c` and `a * b * c`.  Let these go to
matrices `A`, `B`, `C` of `SL(2, ℝ)` with trace `2` and to their product, with trace `-2`.  Then the
traces `X`, `Y`, `Z` of `A * B`, `B * C` and `A * C` satisfy the equation
`X ^ 2 + Y ^ 2 + Z ^ 2 + X * Y * Z = 4`.  If no element other than `1` goes to `1` or to an elliptic
matrix, each of them is at least `6` in absolute value.  A change of the generators then halves the
largest of the three, which cannot go on for ever.  So the product has trace `2` for a Fuchsian
group.

## Main results

* `FurtherNotions.SphereFour.trace_ne_neg_two`: the sign.
-/

open Matrix
open scoped MatrixGroups

namespace FurtherNotions.SphereFour

/-- Three numbers on the cubic surface: the exchange of the largest halves the bound. -/
private theorem abs_exchange_le {X Y Z N : ℝ} (h : X ^ 2 + Y ^ 2 + Z ^ 2 + X * Y * Z = 4)
    (hX : 6 ≤ |X|) (hY : 6 ≤ |Y|) (hXZ : |X| ≤ |Z|) (hYZ : |Y| ≤ |Z|) (hZ : |Z| ≤ 2 * N) :
    |X| ≤ N ∧ |Y| ≤ N ∧ |-(X * Y) - Z| ≤ N := by
  have h1 : |X| * |Y| * |Z| = |X| ^ 2 + |Y| ^ 2 + |Z| ^ 2 - 4 := by
    have h2 : X * Y * Z = -(|X| ^ 2 + |Y| ^ 2 + |Z| ^ 2 - 4) := by
      rw [sq_abs, sq_abs, sq_abs]; linarith
    rw [← abs_mul, ← abs_mul, h2, abs_neg, abs_of_nonneg]
    nlinarith
  have h3 : |-(X * Y) - Z| * |Z| = |X| ^ 2 + |Y| ^ 2 - 4 := by
    have h2 : (-(X * Y) - Z) * Z = |X| ^ 2 + |Y| ^ 2 - 4 := by
      rw [sq_abs, sq_abs]; linarith
    rw [← abs_mul, h2, abs_of_nonneg]
    nlinarith
  generalize |X| = x at *
  generalize |Y| = y at *
  generalize |-(X * Y) - Z| = w at *
  generalize |Z| = z at *
  have h4 : x * y ≤ 3 * z := by
    by_contra hc
    push Not at hc
    nlinarith
  have h5 : 2 * x ≤ z := by nlinarith
  have h6 : 2 * y ≤ z := by nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  by_contra hc
  push Not at hc
  nlinarith

/-- The determinant of a matrix of determinant one, in its entries. -/
private theorem det_entries (A : SL(2, ℝ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  rw [← Matrix.det_fin_two, A.2]

/-- Two matrices of trace `2` whose product has trace `2` commute. -/
private theorem mul_comm_of_trace {A B : SL(2, ℝ)} (hA : A.1.trace = 2) (hB : B.1.trace = 2)
    (hAB : (A * B).1.trace = 2) : A * B = B * A := by
  have dA := det_entries A
  have dB := det_entries B
  rw [Matrix.trace_fin_two] at hA hB
  rw [SpecialLinearGroup.coe_mul, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two] at hAB
  have h11 : A 1 1 = 2 - A 0 0 := by linear_combination hA
  have h11' : B 1 1 = 2 - B 0 0 := by linear_combination hB
  rw [h11] at dA hAB
  rw [h11'] at dB hAB
  have e1 : (A 0 1 * B 1 0 - B 0 1 * A 1 0) ^ 2 = 0 := by grind
  have e2 : (A 0 0 * B 0 1 + A 0 1 * (2 - B 0 0) -
    (B 0 0 * A 0 1 + B 0 1 * (2 - A 0 0))) ^ 2 = 0 := by grind
  have e3 : (A 1 0 * B 0 0 + (2 - A 0 0) * B 1 0 -
    (B 1 0 * A 0 0 + (2 - B 0 0) * A 1 0)) ^ 2 = 0 := by grind
  rw [sq_eq_zero_iff] at e1 e2 e3
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h11, h11'] <;>
    first | linear_combination e1 | linear_combination e2 | linear_combination e3 |
      linear_combination -e1

/-- The trace of a product does not depend on the order. -/
private theorem trace_mul_comm (A B : SL(2, ℝ)) : (A * B).1.trace = (B * A).1.trace := by
  rw [SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← SpecialLinearGroup.coe_mul]

/-- The traces of `A * B⁻¹` and `A * B` add up to the product of the traces. -/
private theorem trace_mul_inv (A B : SL(2, ℝ)) :
    (A * B⁻¹).1.trace = A.1.trace * B.1.trace - (A * B).1.trace := by
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The traces of the products of two generators lie on a cubic surface. -/
private theorem cubic {A B C : SL(2, ℝ)} (hA : A.1.trace = 2) (hB : B.1.trace = 2)
    (hC : C.1.trace = 2) (hABC : (A * B * C).1.trace = -2) :
    (A * B).1.trace ^ 2 + (B * C).1.trace ^ 2 + (A * C).1.trace ^ 2 +
      (A * B).1.trace * (B * C).1.trace * (A * C).1.trace = 4 := by
  have dA := det_entries A
  have dB := det_entries B
  have dC := det_entries C
  simp only [SpecialLinearGroup.coe_mul, Matrix.trace_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two] at *
  grind

/-- The trace of `A * C` after the exchange. -/
private theorem trace_exchange {A B C : SL(2, ℝ)} (hA : A.1.trace = 2) (hB : B.1.trace = 2)
    (hC : C.1.trace = 2) (hABC : (A * B * C).1.trace = -2) :
    (A * (B * C * B⁻¹)).1.trace = -((A * B).1.trace * (B * C).1.trace) - (A * C).1.trace := by
  have dA := det_entries A
  have dB := det_entries B
  have dC := det_entries C
  simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at *
  grind

/-- The trace of the product of two generators avoids the interval from `-6` to `6`. -/
private theorem six_le_abs_trace {G : Type*} [Group G] {θ : G →* SL(2, ℝ)}
    (hθ : ∀ g, g ≠ 1 → θ g ≠ 1 ∧ 4 ≤ (θ g).1.trace ^ 2) {a b c : G} (ha : (θ a).1.trace = 2)
    (hb : (θ b).1.trace = 2) (hc : (θ c).1.trace = 2) (habc : (θ (a * b * c)).1.trace = -2)
    (h1 : a * b ≠ b * a) (h2 : a * b * c ≠ c * (a * b)) (h3 : a * b ≠ 1) (h4 : a * b⁻¹ ≠ 1)
    (h5 : a * b * c * c ≠ 1) : 6 ≤ |(θ (a * b)).1.trace| := by
  have e1 : (θ (a * b⁻¹)).1.trace = 4 - (θ (a * b)).1.trace := by
    rw [map_mul, map_inv, trace_mul_inv, ha, hb, ← map_mul]
    norm_num
  have e2 : (θ (a * b * c * c)).1.trace = -4 - (θ (a * b)).1.trace := by
    have h := trace_mul_inv (θ (a * b * c)) (θ c)
    rw [← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_right, habc, hc] at h
    linear_combination h
  have f1 := (hθ _ h3).2
  have f2 := (hθ _ h4).2
  have f3 := (hθ _ h5).2
  rw [e1] at f2
  rw [e2] at f3
  have g1 : (θ (a * b)).1.trace ≠ 2 := fun h => by
    refine (hθ (a * b * (b * a)⁻¹) fun h0 => h1 (mul_inv_eq_one.1 h0)).1 ?_
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul,
      mul_comm_of_trace ha hb (by rw [← map_mul, h])]
  have g2 : (θ (a * b)).1.trace ≠ -2 := fun h => by
    refine (hθ (a * b * c * (c * (a * b))⁻¹) fun h0 => h2 (mul_inv_eq_one.1 h0)).1 ?_
    have h6 := mul_comm_of_trace (A := -θ (a * b)) (B := θ c)
      (by rw [SpecialLinearGroup.coe_neg, Matrix.trace_neg, h, neg_neg]) hc (by
        rw [neg_mul, SpecialLinearGroup.coe_neg, Matrix.trace_neg, ← map_mul, habc, neg_neg])
    rw [neg_mul, mul_neg, neg_inj] at h6
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul θ (a * b), h6, map_mul θ c]
  generalize (θ (a * b)).1.trace = X at *
  rw [le_abs]
  by_contra hc
  push Not at hc
  obtain ⟨k1, k2⟩ := hc
  rcases lt_or_gt_of_ne g1 with k3 | k3 <;> rcases lt_or_gt_of_ne g2 with k4 | k4 <;> nlinarith

/-- The homomorphisms with trace `-2` at the last puncture and without elliptic elements. -/
private structure IsOdd (θ : FreeGroup (Fin 3) →* SL(2, ℝ)) : Prop where
  large : ∀ g, g ≠ 1 → θ g ≠ 1 ∧ 4 ≤ (θ g).1.trace ^ 2
  zero : (θ (.of 0)).1.trace = 2
  one : (θ (.of 1)).1.trace = 2
  two : (θ (.of 2)).1.trace = 2
  prod : (θ (.of 0 * .of 1 * .of 2)).1.trace = -2

/-- A change of the generators. -/
private theorem IsOdd.comp {θ : FreeGroup (Fin 3) →* SL(2, ℝ)} (h : IsOdd θ)
    {σ τ : FreeGroup (Fin 3) →* FreeGroup (Fin 3)} (hσ : ∀ i, τ (σ (.of i)) = .of i)
    (h0 : (θ (σ (.of 0))).1.trace = 2) (h1 : (θ (σ (.of 1))).1.trace = 2)
    (h2 : (θ (σ (.of 2))).1.trace = 2) (h3 : (θ (σ (.of 0 * .of 1 * .of 2))).1.trace = -2) :
    IsOdd (θ.comp σ) := by
  have hinj : ∀ g, τ (σ g) = g := fun g => DFunLike.congr_fun
    (FreeGroup.ext_hom (τ.comp σ) (MonoidHom.id _) hσ) g
  exact ⟨fun g hg => h.large _ fun h0 => hg (by rw [← hinj g, h0, map_one]), h0, h1, h2, h3⟩

/-- The generators in cyclic order. -/
private theorem IsOdd.rotate {θ : FreeGroup (Fin 3) →* SL(2, ℝ)} (h : IsOdd θ) :
    IsOdd (θ.comp (FreeGroup.lift ![.of 1, .of 2, .of 0])) := by
  refine h.comp (τ := FreeGroup.lift ![.of 2, .of 0, .of 1])
    (fun i => by fin_cases i <;> simp) ?_ ?_ ?_ ?_
  · simpa using h.one
  · simpa using h.two
  · simpa using h.zero
  · have h3 := h.prod
    rw [mul_assoc, map_mul, trace_mul_comm, ← map_mul] at h3
    simpa using h3

/-- The exchange of the last two generators. -/
private theorem IsOdd.exchange {θ : FreeGroup (Fin 3) →* SL(2, ℝ)} (h : IsOdd θ) :
    IsOdd (θ.comp (FreeGroup.lift ![.of 0, .of 1 * .of 2 * (.of 1)⁻¹, .of 1])) := by
  refine h.comp (τ := FreeGroup.lift ![.of 0, .of 2, (.of 2)⁻¹ * .of 1 * .of 2])
    (fun i => by fin_cases i <;> simp [mul_assoc]) ?_ ?_ ?_ ?_
  · simpa using h.zero
  · have h2 := h.two
    rw [← mul_one (θ (.of 2)), ← inv_mul_cancel (θ (.of 1)), ← mul_assoc, trace_mul_comm,
      ← mul_assoc, ← map_mul, ← map_inv, ← map_mul] at h2
    simpa using h2
  · simpa using h.one
  · simpa [mul_assoc] using h.prod

/-- The trace of the product of the first two generators. -/
private theorem IsOdd.six_le {θ : FreeGroup (Fin 3) →* SL(2, ℝ)} (h : IsOdd θ) :
    6 ≤ |(θ (.of 0) * θ (.of 1)).1.trace| := by
  rw [← map_mul]
  exact six_le_abs_trace h.large h.zero h.one h.two h.prod (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- The descent. -/
private theorem not_isOdd_of_le (n : ℕ) : ∀ θ : FreeGroup (Fin 3) →* SL(2, ℝ), IsOdd θ →
    |(θ (.of 0) * θ (.of 1)).1.trace| ≤ 2 ^ n → |(θ (.of 1) * θ (.of 2)).1.trace| ≤ 2 ^ n →
      |(θ (.of 0) * θ (.of 2)).1.trace| ≤ 2 ^ n → False := by
  induction n with
  | zero =>
    intro θ h h1 _ _
    have h6 := h.six_le
    rw [pow_zero] at h1
    linarith
  | succ n ih =>
    have key : ∀ θ : FreeGroup (Fin 3) →* SL(2, ℝ), IsOdd θ →
        |(θ (.of 0) * θ (.of 1)).1.trace| ≤ |(θ (.of 0) * θ (.of 2)).1.trace| →
        |(θ (.of 1) * θ (.of 2)).1.trace| ≤ |(θ (.of 0) * θ (.of 2)).1.trace| →
        |(θ (.of 0) * θ (.of 2)).1.trace| ≤ 2 ^ (n + 1) → False := by
      intro θ h h1 h2 h3
      have hABC : (θ (.of 0) * θ (.of 1) * θ (.of 2)).1.trace = -2 := by simpa using h.prod
      obtain ⟨e1, e2, e3⟩ := abs_exchange_le (N := 2 ^ n) (cubic h.zero h.one h.two hABC) h.six_le
        (by simpa using h.rotate.six_le) h1 h2 (by rwa [pow_succ'] at h3)
      rw [← trace_exchange h.zero h.one h.two hABC] at e3
      exact ih _ h.exchange (by simpa using e3) (by simpa using e2) (by simpa using e1)
    intro θ h h1 h2 h3
    have c10 := trace_mul_comm (θ (.of 1)) (θ (.of 0))
    have c20 := trace_mul_comm (θ (.of 2)) (θ (.of 0))
    have c21 := trace_mul_comm (θ (.of 2)) (θ (.of 1))
    have k0 := key θ h
    have k1 := key _ h.rotate
    have k2 := key _ h.rotate.rotate
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, c10, c20, c21] at k1 k2
    rcases le_total |(θ (.of 0) * θ (.of 1)).1.trace| |(θ (.of 0) * θ (.of 2)).1.trace| with h4 | h4
    · rcases le_total |(θ (.of 1) * θ (.of 2)).1.trace| |(θ (.of 0) * θ (.of 2)).1.trace|
        with h5 | h5
      · exact k0 h4 h5 h3
      · exact k2 h5 (h4.trans h5) h2
    · rcases le_total |(θ (.of 1) * θ (.of 2)).1.trace| |(θ (.of 0) * θ (.of 1)).1.trace|
        with h5 | h5
      · exact k1 h5 h4 h1
      · exact k2 (h4.trans h5) h5 h2

/-- **The sign of a sphere with four punctures**: if a homomorphism of the free group on three
generators to `SL(2, ℝ)` has no elliptic value and sends the generators to matrices of trace `2`,
then the trace of their product is not `-2`. -/
theorem trace_ne_neg_two {θ : FreeGroup (Fin 3) →* SL(2, ℝ)}
    (hθ : ∀ g, g ≠ 1 → θ g ≠ 1 ∧ 4 ≤ (θ g).1.trace ^ 2) (h : ∀ i, (θ (.of i)).1.trace = 2) :
    (θ (.of 0 * .of 1 * .of 2)).1.trace ≠ -2 := fun h3 => by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|(θ (.of 0) * θ (.of 1)).1.trace| +
    |(θ (.of 1) * θ (.of 2)).1.trace| + |(θ (.of 0) * θ (.of 2)).1.trace|) one_lt_two
  have h01 := abs_nonneg ((θ (.of 0) * θ (.of 1)).1.trace)
  have h12 := abs_nonneg ((θ (.of 1) * θ (.of 2)).1.trace)
  have h02 := abs_nonneg ((θ (.of 0) * θ (.of 2)).1.trace)
  exact not_isOdd_of_le n θ ⟨hθ, h 0, h 1, h 2, h3⟩ (by linarith) (by linarith) (by linarith)

end FurtherNotions.SphereFour
