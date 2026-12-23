import Canon.Lemmas.Clasper.PureBraidInverse
import Canon.Lemmas.Knot.DiscStringLink.Twist

/-!
# Stacking of string links over the disc up to isotopy

Stacking respects isotopy and is associative up to isotopy, and a pure braid has an inverse for
it.

## Main results

* `DiscStringLink.isotopic_stack`, `DiscStringLink.isotopic_stack_assoc`.
* `DiscStringLink.exists_stack_inverse`: pure braids are units.
* `DiscStringLink.isPureBraid_twist`: the twist is a pure braid.
-/

noncomputable section

namespace DiscStringLink

open Clasper (StringLinkClass)
open Clasper.VerticalStringLink (Isotopic IsPureBraid)

variable {n : ℕ} {p : Fin n ↪ openDisc}

/-- The class of a stack is the product of the classes. -/
theorem stringLinkClass_mk_stack (γ δ : DiscStringLink p) :
    StringLinkClass.mk (γ.stack δ) = StringLinkClass.mk γ * StringLinkClass.mk δ :=
  rfl

/-- Stacking respects isotopy. -/
theorem isotopic_stack {γ γ' δ δ' : DiscStringLink p} (h : Isotopic γ γ') (h' : Isotopic δ δ') :
    Isotopic (γ.stack δ) (γ'.stack δ') :=
  StringLinkClass.mk_eq_mk_iff.1 (by
    rw [stringLinkClass_mk_stack, stringLinkClass_mk_stack, StringLinkClass.mk_eq_mk h,
      StringLinkClass.mk_eq_mk h'])

/-- Stacking is associative up to isotopy. -/
theorem isotopic_stack_assoc (γ γ' γ'' : DiscStringLink p) :
    Isotopic ((γ.stack γ').stack γ'') (γ.stack (γ'.stack γ'')) :=
  StringLinkClass.mk_eq_mk_iff.1 (by simp only [stringLinkClass_mk_stack, mul_assoc])

/-- A pure braid has a two-sided inverse for stacking up to isotopy. -/
theorem exists_stack_inverse {γ : DiscStringLink p} (h : IsPureBraid γ) :
    ∃ δ : DiscStringLink p,
      Isotopic (γ.stack δ) (trivial p) ∧ Isotopic (δ.stack γ) (trivial p) := by
  obtain ⟨⟨a, b, hab, hba⟩, ha : a = StringLinkClass.mk γ⟩ :=
    StringLinkClass.isUnit_mk_of_isPureBraid h
  obtain ⟨δ, rfl⟩ := StringLinkClass.exists_mk_eq b
  subst ha
  exact ⟨δ, StringLinkClass.mk_eq_mk_iff.1 hab, StringLinkClass.mk_eq_mk_iff.1 hba⟩

/-- The twist is a pure braid. -/
theorem isPureBraid_twist : IsPureBraid twist := fun i t => by
  change 0 < deriv (fun t : ℝ => t) t
  simp

end DiscStringLink

end
