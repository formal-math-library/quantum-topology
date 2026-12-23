/-
The character of a cochain of degree three that a central involution passes.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Cochains

/-!
# The character of a central cochain

If the coboundary of a normalised cochain of degree three does not change with a central involution
that passes the cochain, then the character of the involution is a homomorphism.

## Main results

* `FurtherProofs.EmergentFermions.IsCentralTriple.tripleCharacter_mul`: the character is a
  homomorphism.
* `FurtherProofs.EmergentFermions.IsCentralTriple.four_nsmul`: it is trivial on the involution.
-/

namespace FurtherProofs.EmergentFermions

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A] {c : CentralInvolution G}
  {f : G → G → G → A} {κ : G → A}

/-- A basic coboundary of a normalised cochain is trivial where an argument is the involution. -/
theorem HasBasicCoboundary.eq_zero (hf : HasBasicCoboundary c f) (hn : IsNormalTriple f)
    (g h k : G) : tripleCoboundary f c.elt g h k = 0 ∧ tripleCoboundary f g c.elt h k = 0 ∧
      tripleCoboundary f g h c.elt k = 0 ∧ tripleCoboundary f g h k c.elt = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hf 1 0 0 0 1 g h k
    simpa [tripleCoboundary, hn.left, hn.middle, hn.right] using this
  · have := hf 0 1 0 0 g 1 h k
    simpa [tripleCoboundary, hn.left, hn.middle, hn.right] using this
  · have := hf 0 0 1 0 g h 1 k
    simpa [tripleCoboundary, hn.left, hn.middle, hn.right] using this
  · have := hf 0 0 0 1 g h k 1
    simpa [tripleCoboundary, hn.left, hn.middle, hn.right] using this

/-- The character is a homomorphism. -/
theorem IsCentralTriple.tripleCharacter_mul (h : IsCentralTriple c f κ) (hn : IsNormalTriple f)
    (hf : HasBasicCoboundary c f) (g g' : G) : tripleCharacter c f κ (g * g') =
      tripleCharacter c f κ g + tripleCharacter c f κ g' := by
  have h1 := (hf.eq_zero hn c.elt g g').1
  have h2 := (hf.eq_zero hn g c.elt g').1
  have h3 := (hf.eq_zero hn g c.elt g').2.1
  have h4 := (hf.eq_zero hn g g' c.elt).1
  have h5 := (hf.eq_zero hn g g' c.elt).2.1
  have h6 := (hf.eq_zero hn g g' c.elt).2.2.1
  simp only [tripleCoboundary, c.mul_self, c.comm, hn.left, hn.middle, hn.right]
    at h1 h2 h3 h4 h5 h6
  have h7 := h g g'
  simp only [tripleCharacter]
  linear_combination (norm := module) -(h1 - h2 + h3 + h4 - h5 + h6) + 2 • h7

/-- The character is trivial on the involution. -/
theorem IsCentralTriple.four_nsmul (h : IsCentralTriple c f κ) (hn : IsNormalTriple f)
    (hf : HasBasicCoboundary c f) : 4 • κ c.elt = 0 ∧ tripleCharacter c f κ c.elt = 0 := by
  have h1 := (hf.eq_zero hn c.elt c.elt c.elt).1
  have h2 := h c.elt c.elt
  have h3 := h 1 1
  simp only [tripleCoboundary, c.mul_self, hn.left, hn.middle, hn.right, one_mul] at h1 h2 h3
  simp only [tripleCharacter]
  constructor
  · linear_combination (norm := module) h1 - 2 • h2 - 2 • h3
  · linear_combination (norm := module) h1 - h2 - h3

end FurtherProofs.EmergentFermions
