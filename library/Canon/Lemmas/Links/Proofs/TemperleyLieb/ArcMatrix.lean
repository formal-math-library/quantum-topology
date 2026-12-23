import Canon.Export.Invariant.TLTensorAction
import Canon.Lemmas.TemperleyLieb.FussCatalan.ArcMatrix
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Bool

/-!
# A cup over a cap as a matrix

The Temperley–Lieb algebra with loop value `2` acts on the `n`-th tensor power of a space of
dimension `2`. The generators are the matrices `TemperleyLiebB.ArcMatrix.arcMat`, and the same
action is the case `ζ = -1` of `Export.tlTensorAction`.

## Main results

* `Published.Links.ArcMatrix.arcMat_eq`: the two matrices of a generator agree, when every other
  letter of the words is changed.
-/

open Export TemperleyLieb TemperleyLiebB.ArcMatrix

namespace Published.Links.ArcMatrix

/-- The word of a colouring of `n` sites: a letter for each site, `1` for a coloured site in an even
position and for an uncoloured one in an odd position. -/
def word (n : ℕ) : (Fin n → Bool) ≃ (Fin n → Fin 2) :=
  .piCongrRight fun t => (if Even (t : ℕ) then .refl Bool else Equiv.boolNot).trans finTwoEquiv.symm

/-- The matrix `TemperleyLiebB.ArcMatrix.arcMat` of a cup over a cap at the sites `i` and `i + 1` is
that of the Temperley–Lieb generator `e i` in the representation `Export.tlTensorAction` with
`ζ = -1`, whose loop value is `2`. The arcs of the first join equal colours and those of the second
join different letters, so a colouring is read as a word with every other letter changed. -/
theorem arcMat_eq {n : ℕ} (i : Fin (n - 1)) : arcMat n i = (LinearMap.toMatrix'
    (tlTensorAction (-1 : ℤˣ) n (e ℤ _ n i))).submatrix (word n) (word n) := by
  ext α β
  set a := leftPos i with ha
  set b := rightPos i with hb
  have hab : a ≠ b := by simp [ha, hb, Fin.ext_iff, leftPos, rightPos]
  have h1 : ∀ γ, γ a = γ b ↔ word n γ a ≠ word n γ b := fun γ => by
    by_cases h : Even (i : ℕ) <;> simp [word, ha, hb, leftPos, rightPos, h, Nat.even_add_one]
  have h2 : ∀ t, word n α t = word n β t ↔ α t = β t := fun t => by simp [word]
  have h3 : ∀ x y : Fin 2, cupWeight (-1 : ℤˣ) x y = if x ≠ y then 1 else 0 := by decide
  have h4 : ∀ x y, (Pi.single (word n β) (1 : ℤ) : (Fin n → Fin 2) → ℤ)
      (setLetters (word n α) a b x y) =
      if x = word n β a ∧ y = word n β b ∧ ∀ t, t ≠ a → t ≠ b → α t = β t then 1 else 0 := by
    intro x y
    rw [Pi.single_apply]
    refine if_congr ⟨fun h => ⟨?_, ?_, fun t ht ht' => ?_⟩, fun h => funext fun t => ?_⟩ rfl rfl
    · rw [← h, setLetters_left hab]
    · rw [← h, setLetters_right]
    · rw [← h2, ← h, setLetters_of_ne ht ht']
    · rcases eq_or_ne t a with rfl | ht
      · rw [setLetters_left hab, h.1]
      rcases eq_or_ne t b with rfl | ht'
      · rw [setLetters_right, h.2.1]
      · rw [setLetters_of_ne ht ht', h2, h.2.2 t ht ht']
  have h5 : arcMat n i α β = if α a = α b ∧ β a = β b ∧ ∀ t, t ≠ a → t ≠ b → α t = β t
      then 1 else 0 := by
    rw [show (i : ℕ) = a from rfl, arcMat_apply b.2]
    simp [Fin.ext_iff, ha, hb, leftPos, rightPos]
  simp only [Matrix.submatrix_apply, LinearMap.toMatrix'_apply, tlTensorAction, Model.lift_e,
    cupCapOp_apply, h3, ← ha, ← hb, h4, h5, h1 α, h1 β]
  by_cases hR : ∀ t, t ≠ a → t ≠ b → α t = β t
  · simp only [eq_true hR, and_true]
    generalize word n α a = x, word n α b = y, word n β a = z, word n β b = w
    revert x y z w
    decide
  · simp [hR]

end Published.Links.ArcMatrix
