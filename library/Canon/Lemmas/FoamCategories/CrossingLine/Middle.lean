/-
The ring of the two middles between two resolutions of a crossing.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.PowerSum
import Mathlib.Data.Fin.VecNotation

/-!
# The two middles

A resolution of a crossing is cut at its middle, two segments of colours `A` and `n`.  Between
the upper and the lower half stand the rows `e(L') - e(L)` and `e(m') - e(m)`, with the
telescoping quotients of the power sum as their first entries; they live in the ring of the four
alphabets `L`, `L'`, `m`, `m'`.

## Main definitions

* `FoamCat.middleRight`, `FoamCat.middleLeft`: the rows.
* `FoamCat.middleHom`: the map of rings given by values of the four alphabets.

## Main results

* `FoamCat.sum_middleLeft_mul_middleRight`: the potential of the rows.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

/-- The colours of the four alphabets at the middles: `L`, `L'`, `m`, `m'`. -/
def middleColour (A n : ℕ) : Fin 4 → ℕ :=
  ![A, A, n, n]

/-- The ring of the four alphabets at the middles. -/
abbrev MiddleRing (k : Type*) [CommRing k] (A n : ℕ) : Type _ :=
  MvPolynomial (Σ i, Fin (middleColour A n i)) k

variable (k : Type*) [CommRing k] (A n : ℕ)

/-- The second entries of the rows at the middles: `e(L') - e(L)`, then `e(m') - e(m)`. -/
def middleRight : Fin (A + n) → MiddleRing k A n :=
  Fin.append (fun j => X ⟨1, j⟩ - X ⟨0, j⟩) fun j => X ⟨3, j⟩ - X ⟨2, j⟩

/-- The first entries of the rows at the middles: the telescoping quotients of the power sum. -/
def middleLeft (N : ℕ) : Fin (A + n) → MiddleRing k A n :=
  Fin.append
    (telescopingQuotient k (powerSumInElementary k A N) (fun j => X ⟨1, j⟩) fun j => X ⟨0, j⟩)
    (telescopingQuotient k (powerSumInElementary k n N) (fun j => X ⟨3, j⟩) fun j => X ⟨2, j⟩)

/-- The potential of the rows at the middles. -/
theorem sum_middleLeft_mul_middleRight (N : ℕ) :
    ∑ r, middleLeft k A n N r * middleRight k A n r =
      aeval (fun j : Fin A => (X ⟨1, j⟩ : MiddleRing k A n)) (powerSumInElementary k A N) -
          aeval (fun j : Fin A => (X ⟨0, j⟩ : MiddleRing k A n)) (powerSumInElementary k A N) +
        (aeval (fun j : Fin n => (X ⟨3, j⟩ : MiddleRing k A n)) (powerSumInElementary k n N) -
          aeval (fun j : Fin n => (X ⟨2, j⟩ : MiddleRing k A n))
            (powerSumInElementary k n N)) := by
  rw [Fin.sum_univ_add]
  simp only [middleLeft, middleRight, Fin.append_left, Fin.append_right]
  exact congrArg₂ (· + ·) (sum_telescopingQuotient_mul_eq _ _ _)
    (sum_telescopingQuotient_mul_eq _ _ _)

variable {k A n} {T : Type*} [CommRing T] [Algebra k T]

/-- The map of rings given by values of the four alphabets. -/
def middleHom (L L' : Fin A → T) (m m' : Fin n → T) : MiddleRing k A n →ₐ[k] T :=
  aeval fun x => match x with
    | ⟨0, j⟩ => L j
    | ⟨1, j⟩ => L' j
    | ⟨2, j⟩ => m j
    | ⟨3, j⟩ => m' j

/-- The images of the second entries. -/
theorem middleHom_middleRight (L L' : Fin A → T) (m m' : Fin n → T) (r : Fin (A + n)) :
    middleHom L L' m m' (middleRight k A n r) =
      Fin.append (fun j => L' j - L j) (fun j => m' j - m j) r := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) r <;>
    simp [middleRight, middleHom]

end FoamCat
