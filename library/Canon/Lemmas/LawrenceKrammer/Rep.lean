import Canon.LawrenceKrammer.Basic

/-!
# First lemmas on the Lawrence–Krammer representation

Values on the Artin generators.
-/

namespace LawrenceKrammer

variable {R : Type*} [CommRing R]

/-- The Lawrence–Krammer representation sends the generator `σ i` to `genUnit q t n i`. -/
@[simp]
theorem rep_σ (q t : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    rep q t n (Braid.BraidGroup.σ i) = genUnit q t n i :=
  Braid.BraidGroup.lift_σ _ _ _ i

/-- The matrix of the generator `σ i` in the Lawrence–Krammer representation. -/
theorem rep_σ_val (q t : Rˣ) (n : ℕ) (i : Fin (n - 1)) :
    (rep q t n (Braid.BraidGroup.σ i) : Matrix _ _ R) = genMatrix (q : R) (t : R) n i := by
  rw [rep_σ]
  rfl

end LawrenceKrammer
