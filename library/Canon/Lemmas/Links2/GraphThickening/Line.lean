import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.UnitInterval

/-!
# Intervals of the line as handles

The closed unit ball of dimension one and the product of a point and the unit interval, as intervals
of the real line. Two balls, the intervals `[-1, 1]` and `[2, 4]`, are joined by the interval
`[1, 2]`.

## Main definitions and results

* `Published2.GraphThickening.lineBall c`: the translation by `c` from the Euclidean space of
  dimension one to the line.
* `Published2.GraphThickening.lineTube a b`: the affine map `t ↦ a * t + b` from the product of a
  point and the line to the line.
* `Published2.GraphThickening.isEmbedding_lineBall`, `isEmbedding_lineTube`: the intervals are
  embedded, and the two balls are disjoint.
-/

open Metric Set Topology

namespace Published2.GraphThickening

/-- The translation by `c`, from the Euclidean space of dimension one to the line. -/
noncomputable def lineBall (c : ℝ) : EuclideanSpace ℝ (Fin (0 + 1)) ≃ₜ ℝ where
  toFun y := y 0 + c
  invFun r := !₂[r - c]
  left_inv y := by
    ext i
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 i
    simp
  right_inv r := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The affine map `t ↦ a * t + b`, from the product of a point and the line to the line. -/
noncomputable def lineTube (a b : ℝ) (ha : a ≠ 0) : EuclideanSpace ℝ (Fin 0) × ℝ ≃ₜ ℝ where
  toFun p := a * p.2 + b
  invFun r := (0, (r - b) / a)
  left_inv p := Prod.ext (Subsingleton.elim _ _) (by simp [ha])
  right_inv r := by simp [mul_div_cancel₀ _ ha]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The norm on the Euclidean space of dimension one. -/
theorem norm_eq_abs (y : EuclideanSpace ℝ (Fin (0 + 1))) : ‖y‖ = |y 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, abs_abs]

/-- The closed unit ball of dimension one is the interval `[-1, 1]`. -/
theorem coord_mem_Icc (y : closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :
    y.1 0 ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 (norm_eq_abs y.1 ▸ mem_closedBall_zero_iff.1 y.2)

/-- The two balls `[-1, 1]` and `[2, 4]` are embedded and disjoint. -/
theorem isEmbedding_lineBall :
    IsEmbedding fun p : Σ _ : Bool, closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 =>
      lineBall (bif p.1 then 3 else 0) p.2 := by
  refine (Continuous.isClosedEmbedding (continuous_sigma fun b =>
    (lineBall (bif b then 3 else 0)).continuous.comp continuous_subtype_val) ?_).isEmbedding
  rintro ⟨b, y⟩ ⟨b', y'⟩ h
  have h : y.1 0 + (bif b then 3 else 0) = y'.1 0 + bif b' then 3 else 0 := h
  have h1 := coord_mem_Icc y
  have h2 := coord_mem_Icc y'
  obtain rfl : b = b' := by
    cases b <;> cases b' <;> first | rfl | (simp at h; linarith [h1.1, h1.2, h2.1, h2.2])
  obtain rfl : y = y' :=
    Subtype.ext ((lineBall 0).injective (congrArg (· + 0) (add_right_cancel h)))
  rfl

/-- The ends of the balls. -/
theorem exists_lineBall_eq (b : Bool) (s : ℝ) (hs : |s| = 1) :
    (bif b then 3 else 0) + s ∈ (fun y : closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 =>
      lineBall (bif b then 3 else 0) y) '' {y | ‖y.1‖ = 1} := by
  have h : ‖(!₂[s] : EuclideanSpace ℝ (Fin (0 + 1)))‖ = 1 := (norm_eq_abs _).trans hs
  exact ⟨⟨!₂[s], mem_closedBall_zero_iff.2 h.le⟩, h, add_comm _ _⟩

/-- A tube over a point is embedded. -/
theorem isEmbedding_lineTube (a b : ℝ) (ha : a ≠ 0) :
    IsEmbedding fun p : Σ _ : Unit, closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 × unitInterval =>
      lineTube a b ha (p.2.1, p.2.2) := by
  refine (Continuous.isClosedEmbedding (continuous_sigma fun _ => (lineTube a b ha).continuous.comp
    (continuous_subtype_val.prodMap continuous_subtype_val)) ?_).isEmbedding
  rintro ⟨⟨⟩, p⟩ ⟨⟨⟩, q⟩ h
  have h := (lineTube a b ha).injective h
  obtain rfl : p = q :=
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  rfl

end Published2.GraphThickening
