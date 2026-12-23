import Canon.Lemmas.BorderedKnot.StateSum.Corners

/-!
# The factors of corners in the state sum

A corner of a crossing with the official Maslov contribution `M` and Alexander contribution `A`
contributes the factor `(-1) ^ M * t ^ A` to Kauffman's state sum.  The factor
`BorderedKnot.StateSum.cornerWeight` of the proofs, for a unit `u` of a commutative ring, is its
value at the square root `u` of `t`.  This holds for all corners, all directions of the two strands
and both kinds of crossings.  The official contributions have the set of the upward strands below
the crossing as an argument; the factor of the proofs has the directions of the two strands above
it.

## Main results

* `Published2.Links.KauffmanStateSum.cornerWeight_eq`
-/

namespace Published2.Links.KauffmanStateSum

open BorderedKnot

/-- The factor `(-1) ^ M * u ^ (2 * A)` of a corner with the contributions `M` and `A`, which have
the opposite signs if `cp` is false. -/
def cornerFactor {R : Type*} [CommRing R] (u : Rˣ) (S : Finset ℕ) (i : ℕ) (cp : Bool)
    (q : Corner) : R :=
  ((q.maslov S i).negOnePow : ℤ) *
    ((u ^ if cp then (2 * q.alexander S i).num else -(2 * q.alexander S i).num : Rˣ) : R)

/-- The factor of a corner in the proofs is the one that its official contributions give. -/
theorem cornerWeight_eq {R : Type*} [CommRing R] (u : Rˣ) (S : Finset ℕ) (i : ℕ) (cp : Bool)
    (q : Corner) :
    (StateSum.cornerWeight u (decide (i + 1 ∈ S)) (decide (i ∈ S)) cp q : R) =
      cornerFactor u S i cp q := by
  have hS : (S.image (Equiv.swap i (i + 1))).image (Equiv.swap i (i + 1)) = S := by
    rw [Finset.image_image, ← Equiv.coe_trans, Equiv.swap_swap, Equiv.coe_refl, Finset.image_id]
  have h : ∀ j, Equiv.swap i (i + 1) j ∈ S.image (Equiv.swap i (i + 1)) ↔ j ∈ S := fun j ↦
    (Equiv.injective _).mem_finset_image
  have h₁ := h i
  have h₂ := h (i + 1)
  rw [Equiv.swap_apply_left] at h₁
  rw [Equiv.swap_apply_right] at h₂
  obtain ⟨z, hz, e⟩ := StateSum.exists_cornerWeight u (S.image (Equiv.swap i (i + 1))) i cp q
  simp only [h₁, h₂, hS] at hz e
  rw [e, cornerFactor]
  cases cp
  · have hq : 2 * q.alexander S i = ((-z : ℤ) : ℚ) := by
      push_cast
      rw [hz]
      simp
    simp [hq]
  · have hq : 2 * q.alexander S i = (z : ℚ) := by
      rw [hz]
      simp
    simp [hq]

end Published2.Links.KauffmanStateSum
