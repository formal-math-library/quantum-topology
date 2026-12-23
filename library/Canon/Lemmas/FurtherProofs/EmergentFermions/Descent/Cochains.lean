import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Lines

/-!
# Cochains of degree three that an involution passes

Let `c` be a central involution of a group `G`. We compare cochains of degree three on `G` with
those on the quotient by `c`.

## Main definitions

* `FurtherProofs.EmergentFermions.pairCoboundary`,
  `FurtherProofs.EmergentFermions.tripleCoboundary`: the coboundaries.
* `FurtherProofs.EmergentFermions.IsCentralTriple`: the involution passes a cochain.
* `FurtherProofs.EmergentFermions.IsBasicTriple`: the cochain is one on the quotient.
-/

namespace FurtherProofs.EmergentFermions

variable {G : Type*} [Group G] {A : Type*} [AddCommGroup A]

/-- The coboundary of a cochain of degree two on a group. -/
def pairCoboundary (P : G → G → A) (g h k : G) : A := P h k - P (g * h) k + P g (h * k) - P g h

/-- The coboundary of a cochain of degree three on a group. -/
def tripleCoboundary (f : G → G → G → A) (g h k l : G) : A :=
  f h k l - f (g * h) k l + f g (h * k) l - f g h (k * l) + f g h k

/-- A cochain of degree three that is trivial where one of its arguments is. -/
structure IsNormalTriple (f : G → G → G → A) : Prop where
  left (h k : G) : f 1 h k = 0
  middle (g k : G) : f g 1 k = 0
  right (g h : G) : f g h 1 = 0

/-- A cochain with a normalised coboundary is normalised up to a coboundary. -/
theorem isNormalTriple_sub {f : G → G → G → A}
    (h₁ : ∀ g h k, tripleCoboundary f 1 g h k = 0) (h₂ : ∀ g h k, tripleCoboundary f g 1 h k = 0)
    (h₃ : ∀ g h k, tripleCoboundary f g h k 1 = 0) :
    IsNormalTriple (f - pairCoboundary fun g h => f 1 1 h - f g 1 1) := by
  have h0 := h₁ 1 1 1
  simp only [tripleCoboundary, mul_one, one_mul] at h0 h₁ h₂ h₃
  refine ⟨fun h k => ?_, fun g k => ?_, fun g h => ?_⟩ <;>
    simp only [Pi.sub_apply, pairCoboundary, mul_one, one_mul]
  · have h1 := h₁ 1 h k
    rw [one_mul] at h1
    linear_combination (norm := module) h1
  · have h1 := h₂ g 1 k
    rw [one_mul] at h1
    linear_combination (norm := module) 2 • h0 - h1
  · have h1 := h₃ g h 1
    rw [mul_one] at h1
    linear_combination (norm := module) h1

theorem tripleCoboundary_sub_pairCoboundary (f : G → G → G → A) (P : G → G → A) :
    tripleCoboundary (f - pairCoboundary P) = tripleCoboundary f := by
  funext g h k l
  simp only [tripleCoboundary, pairCoboundary, Pi.sub_apply, mul_assoc]
  module

variable (c : CentralInvolution G)

/-- An involution passes a cochain of degree three up to the coboundary of `κ`. -/
def IsCentralTriple (f : G → G → G → A) (κ : G → A) : Prop :=
  ∀ g h, f c.elt g h - f g c.elt h + f g h c.elt = κ g + κ h - κ (g * h)

/-- The character of the involution. -/
def tripleCharacter (f : G → G → G → A) (κ : G → A) (g : G) : A :=
  2 • κ g + (f c.elt c.elt g - f c.elt g c.elt + f g c.elt c.elt)

/-- The involution does not change a cochain of degree three. -/
def IsBasicTriple (f : G → G → G → A) : Prop :=
  ∀ e e' e'' g h k, f (c.shift e g) (c.shift e' h) (c.shift e'' k) = f g h k

/-- The involution does not change the coboundary of a cochain of degree three. -/
def HasBasicCoboundary (f : G → G → G → A) : Prop :=
  ∀ e₁ e₂ e₃ e₄ g h k l, tripleCoboundary f (c.shift e₁ g) (c.shift e₂ h) (c.shift e₃ k)
    (c.shift e₄ l) = tripleCoboundary f g h k l

variable {c} {f : G → G → G → A} {κ : G → A}

/-- Coboundaries do not change the law of central cochains. -/
theorem IsCentralTriple.sub_pairCoboundary (h : IsCentralTriple c f κ) (P : G → G → A) :
    IsCentralTriple c (f - pairCoboundary P) fun g => κ g - (P g c.elt - P c.elt g) := fun g g' => by
  simp only [pairCoboundary, Pi.sub_apply, c.comm]
  linear_combination (norm := module) h g g'

end FurtherProofs.EmergentFermions
