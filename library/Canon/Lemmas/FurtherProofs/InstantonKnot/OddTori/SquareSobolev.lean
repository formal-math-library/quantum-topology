/-
The inequality of Sobolev on the unit square.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Square

/-!
# The inequality of Sobolev on the unit square

Let the changes of a function along the two lines through each point of the unit square be bounded
by the integrals of two functions over these lines.  Then its square is bounded in the mean by the
function itself and these two functions.

## Main result

* `FurtherProofs.InstantonKnot.setIntegral_sq_le_mul_unitSquare`
-/

open Set MeasureTheory

namespace FurtherProofs.InstantonKnot

/-- **The inequality of Sobolev** for a function whose changes along the lines are bounded by
integrals. -/
theorem setIntegral_sq_le_mul_unitSquare {u g h : ℝ × ℝ → ℝ} (hu : Continuous u) (hg : Continuous g)
    (hh : Continuous h) (hu0 : ∀ z, 0 ≤ u z)
    (h1 : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
      u (x, y) ≤ u (s, y) + ∫ s in (0 : ℝ)..1, g (s, y))
    (h2 : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      u (x, y) ≤ u (x, t) + ∫ t in (0 : ℝ)..1, h (x, t)) :
    ∫ z in Icc 0 1, u z ^ 2 ≤ (∫ z in Icc 0 1, (u z + g z)) * ∫ z in Icc 0 1, (u z + h z) := by
  have hi {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume 0 1 :=
    hf.intervalIntegrable _ _
  have hmean {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, a ≤ f s + b) :
      a ≤ (∫ s in (0 : ℝ)..1, f s) + b := by
    have h3 := intervalIntegral.integral_mono_on zero_le_one (hi (continuous_const (y := a)))
      ((hi hf).add (hi (continuous_const (y := b)))) h
    rw [intervalIntegral.integral_add (hi hf) (hi continuous_const)] at h3
    simpa using h3
  set P : ℝ → ℝ := fun y => ∫ s in (0 : ℝ)..1, (u (s, y) + g (s, y))
  set Q : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1, (u (x, t) + h (x, t))
  have hP : Continuous P := by fun_prop
  have hQ : Continuous Q := by fun_prop
  have h3 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) : u (x, y) ≤ P y :=
    (hmean (f := fun s => u (s, y)) (by fun_prop) fun s hs => h1 x hx s hs y).trans_eq
      (intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop))).symm
  have h4 (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (x : ℝ) : u (x, y) ≤ Q x :=
    (hmean (f := fun t => u (x, t)) (by fun_prop) fun t ht => h2 y hy t ht x).trans_eq
      (intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop))).symm
  have h5 : ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, (u (s, t) + g (s, t)) =
      ∫ y in (0 : ℝ)..1, P y :=
    intervalIntegral_intervalIntegral_swap (((hu.add hg).continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  rw [setIntegral_unitSquare (by fun_prop), setIntegral_unitSquare (by fun_prop),
    setIntegral_unitSquare (by fun_prop), h5, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (hi (by fun_prop)) (hi (by fun_prop))
    fun x hx => ?_
  rw [mul_comm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one (hi (by fun_prop)) (hi (by fun_prop))
    fun y hy => ?_
  rw [sq]
  exact mul_le_mul (h4 y hy x) (h3 x hx y) (hu0 _) ((hu0 _).trans (h4 y hy x))

end FurtherProofs.InstantonKnot
