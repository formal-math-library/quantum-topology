import Canon.Lemmas.FurtherTheorems.IndexFour.Twist

/-!
# The star-algebra of a factor of type II₁

What the towers over a factor of type II₁ use of it is its star-algebra with its trace: the centre
is trivial, and every automorphism preserves the trace.

## Main definitions

* `FurtherTheorems.IndexFour.IsTracialFactor`: the properties of the trace of a factor.
-/

namespace FurtherTheorems.IndexFour

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {φ : A →ₗ[ℂ] ℂ}

/-- The functional `φ` is a normalised and strictly positive trace on a star-algebra with trivial
centre, and every automorphism preserves it. -/
structure IsTracialFactor (φ : A →ₗ[ℂ] ℂ) : Prop where
  /-- The centre is trivial. -/
  hasTrivialCentre : HasTrivialCentre A
  /-- The functional is normalised. -/
  map_one : φ 1 = 1
  /-- The functional is a trace. -/
  map_mul_comm : ∀ a b, φ (a * b) = φ (b * a)
  /-- The functional is strictly positive. -/
  exists_pos : ∀ a, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r
  /-- Every automorphism preserves the functional. -/
  map_apply : ∀ (θ : A ≃⋆ₐ[ℂ] A) a, φ (θ a) = φ a

/-- The algebra is not zero. -/
theorem IsTracialFactor.nontrivial (hφ : IsTracialFactor φ) : Nontrivial A :=
  ⟨1, 0, fun h => one_ne_zero (α := ℂ) (by rw [← hφ.map_one, h, map_zero])⟩

/-- The trace is faithful. -/
theorem IsTracialFactor.eq_zero (hφ : IsTracialFactor φ) (a : A) (ha : star a * a = 0) :
    a = 0 := by
  by_contra h0
  obtain ⟨r, hr, h⟩ := hφ.exists_pos a h0
  rw [ha, map_zero] at h
  exact hr.ne (by exact_mod_cast h)

end FurtherTheorems.IndexFour
