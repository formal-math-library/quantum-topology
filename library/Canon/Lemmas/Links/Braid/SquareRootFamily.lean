import Canon.Braid.ExponentSum
import Canon.Lemmas.Agreement.Braid.HalfTwistExistence
import Canon.Lemmas.ConfigurationSpace.GeometricBraidLoops

/-!
# The two square roots over the unit circle

The pairs of points `w` with `(2 w - 3) ^ 2 = z` lie over the points `z` of the plane. Along the unit
circle they make the half twist of the points `1` and `2`, which differs from its inverse.
-/

namespace Published.Braid.SquareRoot

open _root_.Braid UnorderedConfigurationSpace unitInterval

/-- The points `w` with `(2 w - 3) ^ 2 = z`. -/
def squareRoots (z : ℂ) : Set ℂ := {w | (2 * w - 3) ^ 2 = z}

/-- The unit circle, run once in the positive direction. -/
noncomputable def unitCircle : Path (1 : ℂ) 1 where
  toFun t := Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-- Over the unit circle lies the graph of the half twist. -/
theorem loopGraph_halfTwistLoop :
    loopGraph (halfTwistLoop (n := 2) 0) = {p | p.1 ∈ squareRoots (unitCircle p.2)} := by
  refine Set.ext fun p => ?_
  show (∃ k : Fin 2, halfTwistPoints (n := 2) 0 p.2 k = p.1) ↔
    (2 * p.1 - 3) ^ 2 = Complex.exp (2 * Real.pi * (p.2 : ℝ) * Complex.I)
  set u := Complex.exp (Real.pi * (p.2 : ℝ) * Complex.I) with hu
  have h2 : Complex.exp (2 * Real.pi * (p.2 : ℝ) * Complex.I) = u ^ 2 := by
    rw [hu, ← Complex.exp_nat_mul]
    ring_nf
  rw [h2, sq_eq_sq_iff_eq_or_eq_neg, Fin.exists_fin_two]
  simp only [halfTwistPoints, slot, ← hu]
  norm_num
  exact ⟨Or.rec (fun h => .inr (by linear_combination -2 * h))
    fun h => .inl (by linear_combination -2 * h), Or.rec
      (fun h => .inr (by linear_combination -h / 2)) fun h => .inl (by linear_combination -h / 2)⟩

/-- The half twist of two points differs from its inverse. -/
theorem halfTwistClass_ne_inv : halfTwistClass (n := 2) 0 ≠ (halfTwistClass (n := 2) 0)⁻¹ := by
  obtain ⟨Φ, hΦ⟩ := RefAgreement.Braid.exists_mulEquiv_halfTwistClass 2
  rw [← hΦ, ← map_inv]
  intro h
  have h' := congrArg (fun b => Multiplicative.toAdd (BraidGroup.exponentSum 2 b)) (Φ.injective h)
  simp [BraidGroup.exponentSum] at h'

end Published.Braid.SquareRoot
