/-
Cochains of degree three made of a function of bits: their coboundaries are the Pontryagin square of
its twist and the Bockstein homomorphism of the twist times a character.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Cochains

/-!
# Universal cochains that an involution passes

Let `b` be a function of bits on a group with a central involution `c` that changes the bits. Its
twist is a cocycle on the quotient by `c`. Two cochains of degree three made of `b` are passed by
`c` and have coboundaries made of the twist alone.

## Main definitions

* `FurtherProofs.EmergentFermions.bitTwist`, `FurtherProofs.EmergentFermions.bitBockstein`,
  `FurtherProofs.EmergentFermions.bitSquare`: the twist, half its coboundary and its Pontryagin
  square.
* `FurtherProofs.EmergentFermions.squareTriple`: a cochain whose coboundary is the square.
* `FurtherProofs.EmergentFermions.characterTriple`: a cochain with a given character.
-/

namespace FurtherProofs.EmergentFermions

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A] {c : CentralInvolution G}

variable (b : G → ZMod 2)

/-- The twist of a function of bits. -/
def bitTwist (g h : G) : ZMod 2 := b g + b h + b (g * h)

/-- Half the difference of the twist and the coboundary of the bits. -/
def bitHalf (g h : G) : ℤ :=
  (((bitTwist b g h).val : ℤ) - (b g).val - (b h).val + (b (g * h)).val) / 2

/-- Half the coboundary of the twist. -/
def bitBockstein (g h k : G) : ℤ :=
  bitHalf b h k - bitHalf b (g * h) k + bitHalf b g (h * k) - bitHalf b g h

/-- The Pontryagin square of the twist. -/
def bitSquare (g h k l : G) : ℤ :=
  (bitTwist b g h).val * (bitTwist b k l).val + 2 * ((bitTwist b (g * h * k) l).val *
    bitBockstein b g h k + (bitTwist b g (h * k * l)).val * bitBockstein b h k l)

/-- A cochain whose coboundary is the Pontryagin square of the twist. -/
def squareTriple (v : A) (g h k : G) : A :=
  ((b g).val * (bitTwist b h k).val + 2 * (bitHalf b g h * (b k).val +
    (b (g * h * k)).val * bitBockstein b g h k) : ℤ) • v

/-- A cochain whose character is a given one. -/
def characterTriple (χ : G → A) (g h k : G) : A := -bitHalf b g h • χ k

variable {b} (hb : ∀ e g, b (c.shift e g) = b g + e) (hb' : b 1 = 0)

/-- Multiples of an element of order four. -/
theorem zsmul_eq_of_dvd {v : A} (hv : 4 • v = 0) {m n : ℤ} (h : (4 : ℤ) ∣ m - n) :
    m • v = n • v := by
  obtain ⟨q, hq⟩ := h
  have hv' : (4 : ℤ) • v = 0 := by exact_mod_cast hv
  rw [← sub_eq_zero, ← sub_smul, hq, mul_comm, mul_smul, hv', smul_zero]

/-- The coboundary of the cochain is the Pontryagin square of the twist. -/
theorem tripleCoboundary_squareTriple {v : A} (hv : 4 • v = 0) (g h k l : G) :
    tripleCoboundary (squareTriple b v) g h k l = bitSquare b g h k l • v := by
  simp only [tripleCoboundary, squareTriple, ← sub_smul, ← add_smul]
  refine zsmul_eq_of_dvd hv ?_
  simp only [bitSquare, bitBockstein, bitHalf, bitTwist, ← mul_assoc]
  generalize b (g * h * k * l) = x1
  generalize b (g * h * k) = x2
  generalize b (h * k * l) = x3
  generalize b (g * h) = x4
  generalize b (h * k) = x5
  generalize b (k * l) = x6
  generalize b g = x7
  generalize b h = x8
  generalize b k = x9
  generalize b l = x0
  revert x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  decide +kernel

include hb' in
/-- The cochain of the Pontryagin square is normalised. -/
theorem isNormalTriple_squareTriple {v : A} (hv : 4 • v = 0) :
    IsNormalTriple (squareTriple b v) := by
  refine ⟨fun h k => ?_, fun g k => ?_, fun g h => ?_⟩ <;>
    refine (zsmul_eq_of_dvd hv ?_).trans (zero_smul ℤ v) <;>
    simp only [bitBockstein, bitHalf, bitTwist, one_mul, mul_one, hb']
  · generalize b (h * k) = x1
    generalize b h = x2
    generalize b k = x3
    revert x1 x2 x3
    decide +kernel
  · generalize b (g * k) = x1
    generalize b g = x2
    generalize b k = x3
    revert x1 x2 x3
    decide +kernel
  · generalize b (g * h) = x1
    generalize b g = x2
    generalize b h = x3
    revert x1 x2 x3
    decide +kernel

include hb in
/-- The bits of products with the involution. -/
theorem bit_involution : (∀ g, b (c.elt * g) = b g + 1) ∧ (∀ g, b (g * c.elt) = b g + 1) ∧
    (∀ g h, b (g * (c.elt * h)) = b (g * h) + 1) ∧ ∀ g h, b (g * (h * c.elt)) = b (g * h) + 1 := by
  have h1 : ∀ g, b (c.elt * g) = b g + 1 := fun g => c.shift_one g ▸ hb 1 g
  have h2 : ∀ g, b (g * c.elt) = b g + 1 := fun g => c.comm g ▸ h1 g
  refine ⟨h1, h2, fun g h => ?_, fun g h => ?_⟩
  · rw [← mul_assoc, c.comm, mul_assoc, h1]
  · rw [← mul_assoc, h2]

include hb hb' in
/-- The involution passes the cochain of the Pontryagin square. -/
theorem isCentralTriple_squareTriple {v : A} (hv : 4 • v = 0) :
    IsCentralTriple c (squareTriple b v) fun g => (b g).val • v := by
  intro g h
  obtain ⟨h1, h2, h3, h4⟩ := bit_involution hb
  have h5 : b c.elt = 1 := by simpa [hb'] using h1 1
  simp only [squareTriple, ← natCast_zsmul, ← sub_smul, ← add_smul]
  refine zsmul_eq_of_dvd hv ?_
  simp only [bitBockstein, bitHalf, bitTwist, mul_assoc, h1, h2, h3, h4, h5]
  generalize b (g * h) = x1
  generalize b g = x2
  generalize b h = x3
  revert x1 x2 x3
  decide +kernel

/-- The coboundary of the cochain is the Bockstein homomorphism of the twist times the character. -/
theorem tripleCoboundary_characterTriple {χ : G → A} (hχ : ∀ g h, χ (g * h) = χ g + χ h)
    (g h k l : G) :
    tripleCoboundary (characterTriple b χ) g h k l = -bitBockstein b g h k • χ l := by
  simp only [tripleCoboundary, characterTriple, bitBockstein, hχ]
  module

/-- The integers of the character cochain vanish at one. -/
theorem bitHalf_one (hb' : b 1 = 0) (g : G) : bitHalf b 1 g = 0 ∧ bitHalf b g 1 = 0 := by
  simp only [bitHalf, bitTwist, one_mul, mul_one, hb']
  generalize b g = x
  revert x
  decide +kernel

include hb' in
/-- The cochain of a character is normalised. -/
theorem isNormalTriple_characterTriple {χ : G → A} (hχ : ∀ g h, χ (g * h) = χ g + χ h) :
    IsNormalTriple (characterTriple b χ) := by
  have h0 : χ 1 = 0 := by simpa using hχ 1 1
  refine ⟨fun h k => ?_, fun g k => ?_, fun g h => ?_⟩ <;>
    simp [characterTriple, bitHalf_one hb', h0]

include hb hb' in
/-- The integers of the character cochain at the involution. -/
theorem bitHalf_involution (g : G) :
    bitHalf b c.elt g = -(b g).val ∧ bitHalf b g c.elt = -(b g).val := by
  obtain ⟨h1, h2, -⟩ := bit_involution hb
  have h5 : b c.elt = 1 := by simpa [hb'] using h1 1
  simp only [bitHalf, bitTwist, h1, h2, h5]
  generalize b g = x
  revert x
  decide +kernel

include hb hb' in
/-- The involution passes the cochain of a character. -/
theorem isCentralTriple_characterTriple {χ : G → A} (hχ' : χ c.elt = 0) :
    IsCentralTriple c (characterTriple b χ) 0 := fun g h => by
  simp [characterTriple, bitHalf_involution hb hb', hχ']

include hb hb' in
/-- The character of the cochain is the given one. -/
theorem tripleCharacter_characterTriple {χ : G → A} (hχ' : χ c.elt = 0) (g : G) :
    tripleCharacter c (characterTriple b χ) 0 g = χ g := by
  have h1 : b c.elt = 1 := by simpa [hb'] using (bit_involution hb).1 1
  have h2 : (1 : ZMod 2).val = 1 := rfl
  simp [tripleCharacter, characterTriple, bitHalf_involution hb hb', hχ', h1, h2]

end FurtherProofs.EmergentFermions
