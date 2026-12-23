/-
Lifted plane rotations are unique in dimension at least three.
-/
import Canon.Lemmas.SymmetryType.SpinCover.TurnSystem

/-!
# Uniqueness of lifted plane rotations

* `FurtherNotions.turn_eq_of_π_eq`: a group over `O(n)`, `n ≥ 3`, has at most one system of lifted
  plane rotations.
-/

open Matrix

namespace FurtherNotions

variable {n : ℕ} {G : Type*} [Group G]

/-- Lifted plane rotations are unique: two lifts of the rotations of a plane differ by elements over
`1`, which do not change when the plane is turned over and have square one. -/
theorem turn_eq_of_π_eq {S S' : TurnSystem n G} (hπ : S.π = S'.π) (hn : 3 ≤ n)
    {u v : Fin n → ℝ} (h : IsOrthoPair u v) (t : ℝ) : S.turn u v t = S'.turn u v t := by
  obtain ⟨w, hw, hw'⟩ := exists_unit_orthogonal (n := n) (ι := Fin 2) (by simp; omega) ![u, v]
  have hvw : IsOrthoPair v w := ⟨h.right, hw, hw' 1⟩
  obtain ⟨z, hb⟩ : ∃ z : ℝ → G, ∀ t, S'.turn u v t = z t * S.turn u v t :=
    ⟨fun t => S'.turn u v t * (S.turn u v t)⁻¹, fun t => by simp⟩
  have hz : ∀ t, S.π (z t) = 1 := fun t => by
    have e : S.π (S'.turn u v t) = S.π (S.turn u v t) :=
      Subtype.ext ((congrArg (fun f => (f (S'.turn u v t)).1) hπ).trans
        ((S'.coe_π_turn h t).trans (S.coe_π_turn h t).symm))
    rwa [hb, map_mul, mul_eq_right] at e
  have hc : ∀ s t, Commute (z s) (S.turn u v t) := fun s t =>
    S.commute_turn_of_π_eq_one (hz s) h t
  -- turning the plane over
  have hn : ∀ t, z (-t) = z t := fun t => by
    obtain ⟨g, hg⟩ : ∃ g, g = S.turn v w Real.pi := ⟨_, rfl⟩
    have hu : (S.π g : Matrix (Fin n) (Fin n) ℝ) *ᵥ u = u := by
      rw [hg, S.coe_π_turn hvw,
        rotationIn_mulVec_of_orthogonal h.inner' (by rw [dotProduct_comm]; exact hw' 0)]
    have hv : (S.π g : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = -v := by
      rw [hg, S.coe_π_turn hvw, rotationIn_mulVec_left hvw]
      simp
    have e : z t * g = g * z t := hg ▸ (S.commute_turn_of_π_eq_one (hz t) hvw Real.pi).eq
    have e₁ := S.conj_turn g h t
    have e₂ := S'.conj_turn g h t
    rw [hu, hv, S.turn_neg_right h] at e₁
    rw [← hπ, hu, hv, S'.turn_neg_right h, hb, hb, ← e₁, ← mul_assoc, ← e] at e₂
    simpa [mul_assoc] using e₂.symm
  have h2 : ∀ t, z t * z t = 1 := fun t => by
    have e := S'.turn_add h t (-t)
    rw [add_neg_cancel, S'.turn_zero h, hb, hb, hn, mul_assoc, ← mul_assoc (S.turn u v t),
      ← (hc t t).eq, mul_assoc, ← S.turn_add h, add_neg_cancel, S.turn_zero h, mul_one] at e
    exact e.symm
  have e := S'.turn_add h (t / 2) (t / 2)
  rw [add_halves, hb (t / 2), mul_assoc, ← mul_assoc (S.turn u v _), ← (hc _ _).eq, mul_assoc,
    ← S.turn_add h, add_halves, ← mul_assoc, h2, one_mul] at e
  exact e.symm

end FurtherNotions
