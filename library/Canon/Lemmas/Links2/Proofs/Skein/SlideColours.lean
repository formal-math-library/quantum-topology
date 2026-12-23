/-
The colours, weights and twists in the proof of the coloured slide are the official ones.
-/
import Canon.Other.Proofs.Lemmas.Skein.Slide.Coloured
import Canon.Published2.KauffmanBracket.UnknotValue
import Canon.QuantumRep.Colour
import Canon.WRT.KirbyColor

/-!
# The Kirby colour of a slide

The proof that coloured curves slide over the Kirby colour is written in the square `q = A ^ 2` of
the parameter `A` of the Kauffman bracket, and has an additional sign `s`, with `s ^ 2 = 1`. Apart
from this its eigenvalues, weights, twists and Kirby colour are the official ones.

## Main statements

* `Published2.Links.SlideColours.meridianValue_eq`, `Published2.Links.SlideColours.twistValue_eq`:
  the eigenvalue of a meridian and the twist of a colour.
* `Published2.Links.SlideColours.kirbyWeight_eq`: the weight of a colour is the value of the
  coloured unknot.
* `Published2.Links.SlideColours.kirbyElement_eq`: the Kirby colour.
-/

open Polynomial Canon.Skein

namespace Published2.Links.SlideColours

variable {R K B : Type*} [CommRing R] [Field K] [Ring B] [Algebra R B]

/-- The Chebyshev polynomial `S_j` is even or odd, as `j` is. -/
theorem aeval_smul_S {s : R} (hs : s * s = 1) (X : B) : ∀ j : ℕ,
    aeval (s • X) (Chebyshev.S R j) = s ^ j • aeval X (Chebyshev.S R j)
  | 0 => by simp
  | 1 => by simp
  | j + 2 => by
    have h₁ := aeval_smul_S hs X (j + 1)
    have h₀ := aeval_smul_S hs X j
    push_cast at h₁ ⊢
    have hj : s ^ (j + 2) = s ^ j := by rw [pow_add, sq, hs, mul_one]
    rw [Chebyshev.S_add_two, map_sub, map_mul, aeval_X, h₁, h₀, map_sub, map_mul, aeval_X,
      smul_mul_smul_comm, ← pow_succ', smul_sub, hj]

/-- The eigenvalue of a meridian round the colour `k` in the proof of the slide at `q = A ^ 2` is
the official scalar of `k` at `A`, in every field. -/
theorem meridianValue_eq (A : Kˣ) (k : ℕ) :
    Slide.meridianValue (A ^ 2) k = QuantumRep.peripheralValue (A : K) k := by
  simp [Slide.meridianValue, QuantumRep.peripheralValue, ← pow_mul, mul_add]

/-- The twist of the colour `m` in the proof of the slide is the official twist of `m`, in every
field. -/
theorem twistValue_eq (A : Kˣ) (m : ℕ) :
    Slide.twistValue A m = QuantumRep.twistValue (A : K) m := by
  rw [Slide.twistValue, QuantumRep.twistValue]
  ring

/-- The weight of the colour `j` in the proof of the slide at `q = A ^ 2` with the sign `s` is
`s ^ j` times the official value of the unknot of colour `j` at `A`, in every commutative ring. -/
theorem kirbyWeight_eq (A : Rˣ) (s : R) (j : ℕ) :
    Slide.kirbyWeight (A ^ 2) s j = s ^ j * KauffmanBracket.colouredUnknotValue A j := by
  have h := aeval_smul_S (R := R) (s := -1) (by ring) ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) j
  simp only [coe_aeval_eq_eval, smul_eq_mul] at h
  rw [Slide.kirbyWeight, Slide.weight, KauffmanBracket.colouredUnknotValue,
    KauffmanBracket.unknotValue,
    show -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = -1 * ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) by ring, h]
  simp

/-- The Kirby colour of the core `X` in the proof of the slide at `q = A ^ 2`, with the colours
below `n` and the sign `s`, is the official Kirby colour of level `n + 1` at `A`, evaluated at
`s X`. For `s = 1` it is the official colour of the core itself. -/
theorem kirbyElement_eq (A : Rˣ) {s : R} (hs : s * s = 1) (X : B) (n : ℕ) :
    Slide.kirbyElement (A ^ 2) X s n = aeval (s • X) (WRT.kirbyColor A (n + 1)) := by
  rw [Slide.kirbyElement, WRT.kirbyColor, map_sum, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [kirbyWeight_eq, map_mul, aeval_C, aeval_smul_S hs, Slide.colour, ← Algebra.smul_def,
    smul_smul, mul_comm, KauffmanBracket.colouredUnknotValue, KauffmanBracket.unknotValue]
  simp

end Published2.Links.SlideColours
