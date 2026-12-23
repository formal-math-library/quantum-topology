/-
The closure of a knot as the union of two parts.
-/
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.ClosureCharts

/-!
# The two parts of the closure of a knot

A point of the closure lies in the complement of the tube of radius `2` or has a place in the plane,
in an annulus, and these are its coordinates.

## Main results

* `SingularDetection.closurePlanePoint_injective`: the coordinates are determined.
* `SingularDetection.exists_outerPoint_or_closurePlanePoint`: every point has coordinates.
-/

open GaugeAnalysis.KnotClosure FarTopology.Excision Set Real
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {m : ℝ} {p q : Circle} {η ζ : ℂ}

/-- Points with the same direction and the same norm. -/
theorem eq_of_phase_eq (hη : η ≠ 0) (hζ : ζ ≠ 0) (h : phase η = phase ζ) (hn : ‖η‖ = ‖ζ‖) :
    η = ζ := by
  have h1 := congrArg (fun z : Circle => (‖η‖ : ℂ) * z) h
  simp only [coe_phase hη, coe_phase hζ] at h1
  rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hη)), hn,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hζ))] at h1

/-- The coordinates of a point of the closure. -/
theorem eq_of_closurePlanePoint_eq (hm : m ≠ 0) (hη : η ∈ planeDomain m) (hζ : ζ ∈ planeDomain m)
    (h : closurePlanePoint T m p η = closurePlanePoint T m q ζ) :
    p = q ∧ phase η = phase ζ ∧ ∃ k : ℤ, Real.log ‖η‖ = Real.log ‖ζ‖ + 2 * m * k := by
  rw [closurePlanePoint_eq T p hη, closurePlanePoint_eq T q hζ] at h
  have h1 : torusPlanePoint m p η = torusPlanePoint m q ζ :=
    congrArg Subtype.val ((gluing T).inr_injective h)
  have e0 := congrArg (torusCoord 0) h1
  have e1 := congrArg (torusCoord 1) h1
  have e2 := congrArg (torusCoord 2) h1
  simp only [torusPlanePoint, torusCoord_zero, torusCoord_one, torusCoord_two] at e0 e1 e2
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e2
  refine ⟨e0, e1, -k, ?_⟩
  have h2 : Real.log ‖η‖ / m = Real.log ‖ζ‖ / m - 2 * k :=
    mul_left_cancel₀ pi_ne_zero (by linarith)
  field_simp at h2
  push_cast
  linarith

/-- **The coordinates are determined** in an annulus. -/
theorem closurePlanePoint_injective (hm : 0 < m) (hη : η ∈ planeDomain m) (hζ : ζ ∈ planeDomain m)
    (hηζ : |Real.log ‖η‖ - Real.log ‖ζ‖| < 2 * m)
    (h : closurePlanePoint T m p η = closurePlanePoint T m q ζ) : p = q ∧ η = ζ := by
  obtain ⟨h0, h1, k, hk⟩ := eq_of_closurePlanePoint_eq hm.ne' hη hζ h
  rw [hk, add_sub_cancel_left, abs_lt] at hηζ
  have hk1 : (k : ℝ) < 1 := by nlinarith [hηζ.2]
  have hk2 : (-1 : ℝ) < k := by nlinarith [hηζ.1]
  norm_cast at hk1 hk2
  obtain rfl : k = 0 := by omega
  refine ⟨h0, eq_of_phase_eq hη.1 hζ.1 h1 (Real.log_injOn_pos (norm_pos_iff.2 hη.1)
    (norm_pos_iff.2 hζ.1) (by simpa using hk))⟩

/-- The points with a place in the plane are those of the tube of radius `2`. -/
theorem mem_of_outerPoint_eq {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ exteriorInterior T) (hη : η ∈ planeDomain m)
    (h : outerPoint T y = closurePlanePoint T m p η) :
    y ∈ T 0 '' (univ ×ˢ Metric.ball 0 2) ∧ 0 < (phase η : ℂ).re := by
  rw [outerPoint_eq hy, closurePlanePoint_eq T p hη] at h
  obtain ⟨h1, h2⟩ := (gluing T).inl_eq_inr_iff.1 h
  have h3 : torusPlanePoint m p η ∈ openSquare := by
    have := toPiece_mem T h1
    rw [show toPiece T y = _ from h2] at this
    exact this
  have h4 := h3.1
  rw [torusPlanePoint, torusCoord_one] at h4
  exact ⟨h1, h4⟩

/-- **Every point of the closure** lies off the tube of radius `2` or in an annulus. -/
theorem exists_outerPoint_or_closurePlanePoint (hm : 0 < m) (x : Closed T) :
    (∃ y ∉ T 0 '' (univ ×ˢ Metric.ball 0 2), outerPoint T y = x) ∨
      ∃ p, ∃ η ∈ planeDomain m, -m ≤ Real.log ‖η‖ ∧ Real.log ‖η‖ < m ∧
        closurePlanePoint T m p η = x := by
  have key (z : piece) : ∃ p, ∃ η ∈ planeDomain m, -m ≤ Real.log ‖η‖ ∧ Real.log ‖η‖ < m ∧
      closurePlanePoint T m p η = (gluing T).inr z := by
    set a := torusCoord 1 z.1
    set b := torusCoord 2 z.1
    set r := -(m * Complex.arg b / π)
    have hr : Real.log ‖(rexp r : ℂ) * a‖ = r := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (exp_pos r).le,
        Real.log_exp]
    have h1 (p : Circle) : torusPlanePoint m p ((rexp r : ℂ) * a) = torusPoint p a b := by
      rw [torusPlanePoint, hr, phase_ofReal_mul (exp_pos r)]
      congr 1
      rw [show -(π * (r / m)) = Complex.arg b by simp only [r]; field_simp, Circle.exp_arg]
    have h2 : (rexp r : ℂ) * a ∈ planeDomain m := by
      refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (exp_pos r).ne') (Circle.coe_ne_zero _), ?_⟩
      rw [h1, ← Circle.exp_arg a]
      refine torusPoint_mem_piece (p := torusCoord 0 z.1) le_rfl
        (abs_le.2 ⟨(Complex.neg_pi_lt_arg a).le, Complex.arg_le_pi a⟩) ?_
      rw [Circle.exp_arg, torusPoint_torusCoord]
      exact z.2
    refine ⟨torusCoord 0 z.1, _, h2, ?_, ?_, ?_⟩
    · rw [hr, neg_le_neg_iff, div_le_iff₀ pi_pos]
      exact mul_le_mul_of_nonneg_left (Complex.arg_le_pi b) hm.le
    · rw [hr, neg_lt, lt_div_iff₀ pi_pos]
      nlinarith [Complex.neg_pi_lt_arg b]
    · rw [closurePlanePoint_eq T _ h2]
      exact congrArg _ (Subtype.ext ((h1 _).trans (torusPoint_torusCoord z.1)))
  obtain ⟨y | z, rfl⟩ := (gluing T).surjective_proj x
  · by_cases hy : y ∈ shellBand T
    · have h := key ((gluing T).σ y)
      rw [(gluing T).inr_σ hy] at h
      exact Or.inr h
    · exact Or.inl ⟨y, hy, outerPoint_eq y.2⟩
  · exact Or.inr (key z)

end FurtherProofs.SingularDetection
