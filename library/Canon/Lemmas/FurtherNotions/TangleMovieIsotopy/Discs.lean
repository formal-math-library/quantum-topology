/-
Smooth discs of the plane around some of finitely many points.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-!
# Discs around some of finitely many points

Any of finitely many points of the plane lie in a smooth disc that does not contain the others: after a
shear they have different first coordinates, and then the graph of a polynomial runs through the chosen
points and below the others, at the height `2`.

## Main result

* `FurtherNotions.exists_disc_around`: the disc.
-/

open scoped Manifold ContDiff
open Metric

namespace FurtherNotions

/-- Finitely many different points of the plane have different first coordinates after a shear. -/
theorem exists_injective_shear {ι : Type} [Finite ι] {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : Function.Injective p) : ∃ a : ℝ, Function.Injective fun i => p i 0 + a * p i 1 := by
  obtain ⟨a, ha⟩ := (Set.finite_range fun x : ι × ι =>
    -(p x.1 0 - p x.2 0) / (p x.1 1 - p x.2 1)).infinite_compl.nonempty
  refine ⟨a, fun i j h => hp ?_⟩
  have h' : (p i 0 - p j 0) + a * (p i 1 - p j 1) = 0 := by
    have : p i 0 + a * p i 1 = p j 0 + a * p j 1 := h
    linarith
  have h1 : p i 1 = p j 1 := by
    by_contra hne
    refine ha ⟨(i, j), ?_⟩
    show -(p i 0 - p j 0) / (p i 1 - p j 1) = a
    rw [div_eq_iff (sub_ne_zero.2 hne)]
    linarith
  have h0 : p i 0 = p j 0 := by
    rw [h1] at h'
    linarith
  ext k
  fin_cases k
  · exact h0
  · exact h1

/-- The diffeomorphism `(x, y) ↦ ((x + a y) / R, y - q (x + a y))` of the plane. -/
noncomputable def bend (a R : ℝ) (hR : R ≠ 0) (q : Polynomial ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) where
  toFun x := !₂[(x 0 + a * x 1) / R, x 1 - q.eval (x 0 + a * x 1)]
  invFun x := !₂[R * x 0 - a * (x 1 + q.eval (R * x 0)), x 1 + q.eval (R * x 0)]
  left_inv x := by
    have h : R * ((x 0 + a * x 1) / R) = x 0 + a * x 1 := by field_simp
    ext k
    fin_cases k <;> simp [h]
  right_inv x := by
    ext k
    fin_cases k <;> simp [hR]
  contMDiff_toFun := by
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun k => ?_)
    have hq : ContDiff ℝ ∞ fun t : ℝ => q.eval t := by
      simpa using q.contDiff_aeval (𝕜 := ℝ) ∞
    have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 := by fun_prop
    have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 1 := by fun_prop
    fin_cases k
    · exact (h0.add (contDiff_const.mul h1)).div_const R
    · exact h1.sub (hq.comp (h0.add (contDiff_const.mul h1)))
  contMDiff_invFun := by
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun k => ?_)
    have hq : ContDiff ℝ ∞ fun t : ℝ => q.eval t := by
      simpa using q.contDiff_aeval (𝕜 := ℝ) ∞
    have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 := by fun_prop
    have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 1 := by fun_prop
    have h2 := h1.add (hq.comp (contDiff_const.mul h0 (f := fun _ => R)))
    fin_cases k
    · exact (contDiff_const.mul h0).sub (contDiff_const.mul h2)
    · exact h2

/-- Of finitely many different points of the plane, those with numbers in `P` lie in the image of the
closed unit disc under a diffeomorphism, and the others do not. -/
theorem exists_disc_around {ι : Type} [Finite ι] {p : ι → EuclideanSpace ℝ (Fin 2)}
    (hp : Function.Injective p) (P : Set ι) :
    ∃ g : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2),
      ∀ i, p i ∈ g '' closedBall 0 1 ↔ i ∈ P := by
  classical
  obtain ⟨a, ha⟩ := exists_injective_shear hp
  cases nonempty_fintype ι
  let q := Lagrange.interpolate Finset.univ (fun i => p i 0 + a * p i 1)
    fun i => p i 1 - if i ∈ P then 0 else 2
  have hq : ∀ i, q.eval (p i 0 + a * p i 1) = p i 1 - if i ∈ P then 0 else 2 := fun i =>
    Lagrange.eval_interpolate_at_node _ ha.injOn (Finset.mem_univ i)
  let R := 1 + ∑ i, |p i 0 + a * p i 1|
  have hR : ∀ i, |p i 0 + a * p i 1| ≤ R := fun i => by
    have := Finset.single_le_sum (fun j _ => abs_nonneg (p j 0 + a * p j 1)) (Finset.mem_univ i)
    show _ ≤ 1 + _
    linarith
  have hR0 : 0 < R := by positivity
  refine ⟨(bend a R hR0.ne' q).symm, fun i => ?_⟩
  have h1 : p i ∈ (bend a R hR0.ne' q).symm '' closedBall 0 1 ↔
      bend a R hR0.ne' q (p i) ∈ closedBall 0 1 := by
    constructor
    · rintro ⟨y, hy, h⟩
      rw [← h]
      simpa using hy
    · exact fun h => ⟨_, h, by simp⟩
  have h2 : ‖bend a R hR0.ne' q (p i)‖ ^ 2 =
      ((p i 0 + a * p i 1) / R) ^ 2 + (if i ∈ P then 0 else 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    show ‖(p i 0 + a * p i 1) / R‖ ^ 2 + ‖p i 1 - q.eval (p i 0 + a * p i 1)‖ ^ 2 = _
    rw [hq, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sub_sub_cancel]
  rw [h1, mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), h2]
  by_cases hi : i ∈ P
  · rw [if_pos hi]
    refine iff_of_true ?_ hi
    have h3 : |(p i 0 + a * p i 1) / R| ≤ 1 := by
      rw [abs_div, abs_of_pos hR0, div_le_one hR0]
      exact hR i
    have := (sq_le_one_iff_abs_le_one _).2 h3
    linarith
  · rw [if_neg hi]
    refine iff_of_false (fun h => ?_) hi
    linarith [sq_nonneg ((p i 0 + a * p i 1) / R)]

end FurtherNotions
