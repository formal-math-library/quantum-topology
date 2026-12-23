import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Round

/-!
# Circles and horizontal intervals in the Euclidean plane

Coordinate descriptions used for the standard 1-manifolds of open-closed cobordisms:

* `EuclideanSpace.mem_sphere_fin_two`: the circle of radius `r` about `c` is
  `(p₀ - c₀)² + (p₁ - c₁)² = r²`;
* `round_eq_of_abs_sub_lt_half`: a real number within `1/2` of an integer rounds to it;
* `EuclideanSpace.isCompact_horizontalInterval`: a closed horizontal interval is compact.
-/

open Set

/-- In the Euclidean plane the sphere of radius `r ≥ 0` about `c` is the circle
`(p₀ - c₀)² + (p₁ - c₁)² = r²`. -/
theorem EuclideanSpace.mem_sphere_fin_two {p c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.sphere c r ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = r ^ 2 := by
  rw [mem_sphere_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  constructor
  · intro h
    rw [← h, Real.sq_sqrt (by positivity)]
  · intro h
    rw [h, Real.sqrt_sq hr]

/-- A real number at distance less than `1/2` from an integer rounds to that integer. -/
theorem round_eq_of_abs_sub_lt_half {x : ℝ} {z : ℤ} (h : |x - z| < 1 / 2) : round x = z := by
  have h' := abs_lt.1 h
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith

/-- The closed horizontal interval `[l, u] × {0}` of the Euclidean plane is compact. -/
theorem EuclideanSpace.isCompact_horizontalInterval (l u : ℝ) :
    IsCompact {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0 ∧ p 0 ∈ Icc l u} := by
  have hc : Continuous fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  have himg : {p : EuclideanSpace ℝ (Fin 2) | p 1 = 0 ∧ p 0 ∈ Icc l u} =
      (fun x : ℝ => (!₂[x, 0] : EuclideanSpace ℝ (Fin 2))) '' Icc l u := by
    ext p
    constructor
    · rintro ⟨h1, h0⟩
      refine ⟨p 0, h0, ?_⟩
      ext i
      fin_cases i
      · rfl
      · exact h1.symm
    · rintro ⟨x, hx, rfl⟩
      exact ⟨rfl, hx⟩
  rw [himg]
  exact isCompact_Icc.image hc
