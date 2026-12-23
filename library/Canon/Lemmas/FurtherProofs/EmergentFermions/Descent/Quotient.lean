/-
Cochains of degree three that a central involution passes are cochains on the quotient, up to a
coboundary and universal cochains.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Basic
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Universal

/-!
# Descent of central cochains

A central involution that passes a cochain of degree three has a value on itself and a character.
Subtracting the universal cochains with the same value and the same character leaves a cochain that
is one of the quotient, up to a coboundary.

## Main results

* `FurtherProofs.EmergentFermions.IsCentralTriple.exists_eq`: the coboundary of a central cochain.
-/

namespace FurtherProofs.EmergentFermions

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A] {c : CentralInvolution G}
  {f f' : G → G → G → A} {κ κ' : G → A}

/-- The coboundary of a difference. -/
theorem tripleCoboundary_sub (f f' : G → G → G → A) (g h k l : G) :
    tripleCoboundary (f - f') g h k l =
      tripleCoboundary f g h k l - tripleCoboundary f' g h k l := by
  simp only [tripleCoboundary, Pi.sub_apply]
  module

/-- Differences of normalised cochains are normalised. -/
theorem IsNormalTriple.sub (hn : IsNormalTriple f) (hn' : IsNormalTriple f') :
    IsNormalTriple (f - f') :=
  ⟨fun h k => by simp [hn.left, hn'.left], fun g k => by simp [hn.middle, hn'.middle],
    fun g h => by simp [hn.right, hn'.right]⟩

/-- An involution passes differences. -/
theorem IsCentralTriple.sub (h : IsCentralTriple c f κ) (h' : IsCentralTriple c f' κ') :
    IsCentralTriple c (f - f') (κ - κ') := fun g g' => by
  simp only [Pi.sub_apply]
  linear_combination (norm := module) h g g' - h' g g'

/-- The character of a difference. -/
theorem tripleCharacter_sub (g : G) : tripleCharacter c (f - f') (κ - κ') g =
    tripleCharacter c f κ g - tripleCharacter c f' κ' g := by
  simp only [tripleCharacter, Pi.sub_apply]
  module

/-- Differences of cochains with basic coboundaries. -/
theorem HasBasicCoboundary.sub (h : HasBasicCoboundary c f) (h' : HasBasicCoboundary c f') :
    HasBasicCoboundary c (f - f') := fun e₁ e₂ e₃ e₄ g g' k l => by
  rw [tripleCoboundary_sub, h, h', tripleCoboundary_sub]

variable {b : G → ZMod 2} (hb : ∀ e g, b (c.shift e g) = b g + e) (hb' : b 1 = 0)

include hb in
/-- The twist is one of the quotient. -/
theorem bitTwist_shift (e e' : ZMod 2) (g h : G) :
    bitTwist b (c.shift e g) (c.shift e' h) = bitTwist b g h := by
  simp only [bitTwist, c.shift_mul_shift, hb]
  generalize b g = x
  generalize b h = y
  generalize b (g * h) = z
  revert e e' x y z
  decide

/-- The Bockstein homomorphism of the twist in terms of the twist. -/
theorem two_mul_bitBockstein (b : G → ZMod 2) (g h k : G) : 2 * bitBockstein b g h k =
    (bitTwist b h k).val - (bitTwist b (g * h) k).val + (bitTwist b g (h * k)).val -
      (bitTwist b g h).val := by
  simp only [bitBockstein, bitHalf, bitTwist, ← mul_assoc]
  generalize b (g * h * k) = x1
  generalize b (g * h) = x2
  generalize b (h * k) = x3
  generalize b g = x4
  generalize b h = x5
  generalize b k = x6
  revert x1 x2 x3 x4 x5 x6
  decide +kernel

include hb in
/-- The Bockstein homomorphism of the twist is one of the quotient. -/
theorem bitBockstein_shift (e e' e'' : ZMod 2) (g h k : G) :
    bitBockstein b (c.shift e g) (c.shift e' h) (c.shift e'' k) = bitBockstein b g h k := by
  refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
  simp only [two_mul_bitBockstein, c.shift_mul_shift, bitTwist_shift hb]

/-- **Descent of central cochains.** A cochain that an involution passes is one of the quotient, up
to a coboundary and the universal cochains. -/
theorem IsCentralTriple.exists_eq (h : IsCentralTriple c f κ) (hf : HasBasicCoboundary c f)
    (h₁ : ∀ g h k, tripleCoboundary f 1 g h k = 0) (h₂ : ∀ g h k, tripleCoboundary f g 1 h k = 0)
    (h₃ : ∀ g h k, tripleCoboundary f g h k 1 = 0) {b : G → ZMod 2}
    (hb : ∀ e g, b (c.shift e g) = b g + e) (hb' : b 1 = 0) :
    ∃ (F : G → G → G → A) (χ : G → A) (v : A), IsBasicTriple c F ∧
      (∀ g h, χ (g * h) = χ g + χ h) ∧ χ c.elt = 0 ∧ 4 • v = 0 ∧ ∀ g h k l,
        tripleCoboundary f g h k l = tripleCoboundary F g h k l - bitBockstein b g h k • χ l +
          bitSquare b g h k l • v := by
  have hbu : b c.elt = 1 := by simpa [hb'] using (bit_involution hb).1 1
  have n₁ := isNormalTriple_sub h₁ h₂ h₃
  have c₁ := h.sub_pairCoboundary fun g h => f 1 1 h - f g 1 1
  have d₁ := tripleCoboundary_sub_pairCoboundary f fun g h => f 1 1 h - f g 1 1
  generalize f - pairCoboundary (fun g h => f 1 1 h - f g 1 1) = f₁ at n₁ c₁ d₁
  generalize (fun g => κ g - _) = κ₁ at c₁
  have b₁ : HasBasicCoboundary c f₁ := by rwa [HasBasicCoboundary, d₁]
  have hv := (c₁.four_nsmul n₁ b₁).1
  have n₂ := n₁.sub (isNormalTriple_squareTriple hb' hv)
  have c₂ := c₁.sub (isCentralTriple_squareTriple hb hb' hv)
  have b₂ := b₁.sub (f' := squareTriple b (κ₁ c.elt)) fun e₁ e₂ e₃ e₄ g g' k l => by
    simp only [tripleCoboundary_squareTriple hv, bitSquare, c.shift_mul_shift, bitTwist_shift hb,
      bitBockstein_shift hb]
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = tripleCharacter c (f₁ - squareTriple b (κ₁ c.elt))
    (κ₁ - fun g => (b g).val • κ₁ c.elt) := ⟨_, rfl⟩
  have hm : ∀ g h, χ (g * h) = χ g + χ h := hχ ▸ c₂.tripleCharacter_mul n₂ b₂
  have hu : χ c.elt = 0 := hχ ▸ (c₂.four_nsmul n₂ b₂).2
  have hs : ∀ e g, χ (c.shift e g) = χ g := fun e g => by
    obtain rfl | rfl := bit_cases e <;> simp [hm, hu]
  have n₃ := n₂.sub (isNormalTriple_characterTriple hb' hm)
  have c₃ := c₂.sub (isCentralTriple_characterTriple hb hb' hu)
  have b₃ := b₂.sub (f' := characterTriple b χ) fun e₁ e₂ e₃ e₄ g g' k l => by
    simp only [tripleCoboundary_characterTriple hm, bitBockstein_shift hb, hs]
  obtain ⟨P, hP⟩ := c₃.exists_isBasicTriple n₃ b₃
    (by simp [hbu, show (1 : ZMod 2).val = 1 from rfl])
    (fun g => by rw [tripleCharacter_sub, tripleCharacter_characterTriple hb hb' hu, hχ, sub_self])
    hb hb'
  refine ⟨_, χ, κ₁ c.elt, hP, hm, hu, hv, fun g g' k l => ?_⟩
  rw [tripleCoboundary_sub_pairCoboundary, tripleCoboundary_sub, tripleCoboundary_sub,
    tripleCoboundary_squareTriple hv, tripleCoboundary_characterTriple hm, ← d₁]
  module

end FurtherProofs.EmergentFermions
