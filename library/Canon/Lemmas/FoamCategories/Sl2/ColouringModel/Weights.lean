/-
The weights of the two pigments.
-/
import Canon.Lemmas.FoamCategories.Sl2.ColouringModel.Colouring

/-!
# Weights of pigments

At each colour a pigment has weight `-1`, `0` or `1`; it can move up in the first case and down in
the last.
-/

namespace FoamCat.Sl2.Colouring

variable {m : ℕ} {a b : Bool} {i j : Fin (m - 1)} {R : Colouring m}

/-- A pigment can move up exactly when its weight is `-1`. -/
theorem canUp_iff_pigmentWeight : CanUp a i R ↔ pigmentWeight R a i = -1 := by
  unfold CanUp pigmentWeight occ
  cases R a (hi i) <;> cases R a (lo i) <;> simp

/-- A pigment can move down exactly when its weight is `1`. -/
theorem canDown_iff_pigmentWeight : CanDown a i R ↔ pigmentWeight R a i = 1 := by
  unfold CanDown pigmentWeight occ
  cases R a (hi i) <;> cases R a (lo i) <;> simp

/-- A move does not change the weights of the other pigment. -/
theorem pigmentWeight_up_of_ne (h : b ≠ a) (j : Fin (m - 1)) :
    pigmentWeight (up a i R) b j = pigmentWeight R b j := by
  simp [pigmentWeight, occ, up_of_ne h]

/-- A move by the colour `i` raises the weight of its pigment at `i` from `-1` to `1`. -/
theorem pigmentWeight_up_self : pigmentWeight (up a i R) a i = 1 :=
  canDown_iff_pigmentWeight.1 canDown_up

/-- A move by the colour `i` lowers by one the weight of its pigment at an adjacent colour. -/
theorem pigmentWeight_up_adj (ha : CanUp a i R) (h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1) :
    pigmentWeight (up a i R) a j = pigmentWeight R a j - 1 := by
  obtain ⟨h₁, h₂⟩ := ha
  rcases h with h | h
  · have e : lo j = hi i := lo_eq_hi_iff.2 h.symm
    have e₁ : hi j ≠ lo i := by
      simp [lo, hi, Fin.ext_iff]
      omega
    have e₂ : hi j ≠ hi i := by
      simp [hi, Fin.ext_iff]
      omega
    simp [pigmentWeight, occ, up_of_site e₁ e₂, e, h₁]
  · have e : lo i = hi j := lo_eq_hi_iff.2 h.symm
    have e₁ : lo j ≠ lo i := by
      simp [lo, Fin.ext_iff]
      omega
    have e₂ : lo j ≠ hi i := by
      simp [lo, hi, Fin.ext_iff]
      omega
    simp [pigmentWeight, occ, up_of_site e₁ e₂, ← e, h₂]

end FoamCat.Sl2.Colouring
