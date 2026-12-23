/-
The cyclic order of the projective line and the circular order of `ℝ ∪ {∞}`.
-/
import Canon.Lemmas.Checks.FockGoncharov.CircularOrder
import Canon.Skein.Teichmuller.FockGoncharov.CyclicSet

/-!
# The cyclic order of the projective line

The projective line is `ℝ ∪ {∞}`.  A tuple of its points is in positive order when the points are
distinct and every three of them, in the order of their indices, are in the circular order of
`ℝ ∪ {∞}`.

## Main results

* `GarsideBaxter.HigherTeichmuller.isInPositiveOrder_iff_sbtw`
* `GarsideBaxter.HigherTeichmuller.sbtw_of_isInPositiveOrder`: a map that keeps positive order keeps
  the circular order.
-/

open FockGoncharov
open scoped LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

/-- The angle in `(-π/2, π/2]` of a point of `ℝ ∪ {∞}`, whose tangent it is. -/
noncomputable def angle (x : OnePoint ℝ) : ℝ :=
  x.elim (Real.pi / 2) Real.arctan

/-- The point at the angle of `x` is the point `x` of the projective line. -/
theorem circlePoint_angle (x : OnePoint ℝ) :
    circlePoint (angle x) = OnePoint.equivProjectivization ℝ x := by
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.equivProjectivization_apply_infinity, circlePoint, Projectivization.mk_eq_mk_iff']
    exact ⟨1, by simp [angle]⟩
  | coe t =>
    rw [OnePoint.equivProjectivization_apply_coe, circlePoint, Projectivization.mk_eq_mk_iff']
    refine ⟨Real.cos (Real.arctan t), funext fun i => ?_⟩
    fin_cases i
    · simp [angle, Real.sin_arctan, Real.cos_arctan]
      ring
    · simp [angle]

/-- The angles lie in `(-π/2, π/2]`. -/
theorem angle_mem (x : OnePoint ℝ) : -(Real.pi / 2) < angle x ∧ angle x ≤ Real.pi / 2 := by
  induction x using OnePoint.rec with
  | infty => exact ⟨by simp [angle, Real.pi_pos], le_rfl⟩
  | coe t => exact ⟨Real.neg_pi_div_two_lt_arctan t, (Real.arctan_lt_pi_div_two t).le⟩

/-- The circular order of `ℝ ∪ {∞}` is that of the angles. -/
theorem sbtw_iff_angle (a b c : OnePoint ℝ) : sbtw a b c ↔
    angle a < angle b ∧ angle b < angle c ∨ angle b < angle c ∧ angle c < angle a ∨
      angle c < angle a ∧ angle a < angle b := by
  have h : ∀ x y : OnePoint ℝ, (x.elim ⊤ (↑) : WithTop ℝ) < y.elim ⊤ (↑) ↔ angle x < angle y := by
    intro x y
    induction x using OnePoint.rec with
    | infty =>
      simpa [angle] using (angle_mem y).2
    | coe s =>
      induction y using OnePoint.rec with
      | infty => simpa [angle] using Real.arctan_lt_pi_div_two s
      | coe t => simp [angle]
  rw [← h, ← h, ← h]
  rfl

/-- The order of points of the absolute is the library's circular order of `ℝ ∪ {∞}`. -/
theorem isInPositiveOrder_iff_sbtw {n : ℕ} (x : Fin n → OnePoint ℝ) :
    IsInPositiveOrder (OnePoint.equivProjectivization ℝ ∘ x) ↔
      Function.Injective x ∧ ∀ i j k, i < j → j < k → sbtw (x i) (x j) (x k) := by
  have h := Checks.CircularOrder.isInPositiveOrder_iff_sbtw fun i => angle (x i)
  simp only [circlePoint_angle] at h
  refine h.trans (and_congr (Function.Injective.of_comp_iff (Equiv.injective _) x) ?_)
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun k =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  generalize x i = a, x j = b, x k = c
  rw [sbtw_iff_angle]
  have hturn : ∀ y : ℝ, ((2 * (y + Real.pi) : ℝ) : Real.Angle) = (2 * y : ℝ) := fun y => by
    rw [mul_add, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
  have ha := angle_mem a
  have hb := angle_mem b
  have hc := angle_mem c
  have hp := Real.pi_pos
  rcases le_or_gt (angle a) (angle b) with h1 | h1 <;>
    rcases le_or_gt (angle a) (angle c) with h2 | h2
  · rw [Checks.CircularOrder.sbtw_two_mul_iff ⟨h1, by linarith⟩ ⟨h2, by linarith⟩]
    constructor
    · exact .inl
    · rintro (h | h | h)
      · exact h
      · linarith
      · linarith
  · rw [← hturn (angle c),
      Checks.CircularOrder.sbtw_two_mul_iff ⟨h1, by linarith⟩ ⟨by linarith, by linarith⟩]
    constructor
    · exact fun h => .inr (.inr ⟨h2, h.1⟩)
    · rintro (h | h | h)
      · linarith
      · linarith
      · exact ⟨h.2, by linarith⟩
  · rw [← hturn (angle b),
      Checks.CircularOrder.sbtw_two_mul_iff ⟨by linarith, by linarith⟩ ⟨h2, by linarith⟩]
    constructor
    · intro h
      linarith
    · rintro (h | h | h) <;> linarith
  · rw [← hturn (angle b), ← hturn (angle c),
      Checks.CircularOrder.sbtw_two_mul_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
    constructor
    · exact fun h => .inr (.inl ⟨by linarith, h2⟩)
    · rintro (h | h | h)
      · linarith
      · exact ⟨by linarith, by linarith⟩
      · linarith

/-- A map of the projective line that keeps the positive order of tuples keeps the circular order of
`ℝ ∪ {∞}`. -/
theorem sbtw_of_isInPositiveOrder {h : ℙ ℝ (Fin 2 → ℝ) → ℙ ℝ (Fin 2 → ℝ)}
    (hh : ∀ (n : ℕ) (x : Fin n → ℙ ℝ (Fin 2 → ℝ)), IsInPositiveOrder x →
      IsInPositiveOrder fun i => h (x i)) {a b c : OnePoint ℝ} (habc : sbtw a b c) :
    sbtw ((OnePoint.equivProjectivization ℝ).symm (h (OnePoint.equivProjectivization ℝ a)))
      ((OnePoint.equivProjectivization ℝ).symm (h (OnePoint.equivProjectivization ℝ b)))
      ((OnePoint.equivProjectivization ℝ).symm (h (OnePoint.equivProjectivization ℝ c))) := by
  let e := OnePoint.equivProjectivization ℝ
  have hx : IsInPositiveOrder (e ∘ ![a, b, c]) := by
    refine (isInPositiveOrder_iff_sbtw _).2 ⟨fun i j hij => ?_, fun i j k hij hjk => ?_⟩
    · have hab : a ≠ b := fun h => sbtw_irrefl_left (h ▸ habc)
      have hbc : b ≠ c := fun h => sbtw_irrefl_right (h ▸ habc)
      have hac : a ≠ c := fun h => sbtw_irrefl_left_right (h ▸ habc)
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact habc | simp at hij hjk
  have h3 := hh 3 _ hx
  have := ((isInPositiveOrder_iff_sbtw fun i => e.symm (h (e (![a, b, c] i)))).1 (by
    convert h3 using 1
    ext i
    simp [e])).2 0 1 2 (by decide) (by decide)
  exact this

end GarsideBaxter.HigherTeichmuller
