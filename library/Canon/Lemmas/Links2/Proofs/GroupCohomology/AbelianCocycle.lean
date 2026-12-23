import Canon.GroupCohomology.AbelianCocycle
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.PointedCocycle
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Abelian cocycles on the groups of order four

The theorems on minimal modular extensions use abelian cocycles on the two groups of order four,
whose elements they write as pairs of parities. These are the official abelian 3-cocycles on such a
group whose 3-cocycle is normalised.

## Main results

* `Published2.Links.AbelianCocycle.isAbelianCocycle_iff`: the two notions agree on normalised
  cocycles, for every group whose elements are labelled by pairs of parities.
* `Published2.Links.AbelianCocycle.exists_labelling_klein`,
  `Published2.Links.AbelianCocycle.exists_labelling_cyclic`: the two groups that have such labels.
-/

open Canon.PointedCocycle groupCohomology

namespace Published2.Links.AbelianCocycle

variable {G A : Type*} [CommGroup G] [CommGroup A] {e : Bool}
  {w : Bool × Bool → Bool × Bool → Bool × Bool → A} {c : Bool × Bool → Bool × Bool → A}

/-- Let the elements of a commutative group `G` be labelled by pairs of parities so that the product
becomes the group law `op e`. Then a pair `(w, c)` is an abelian cocycle in the sense of the
theorems exactly if it is an abelian 3-cocycle on `G` in the official sense and the 3-cocycle `w` is
normalised. -/
theorem isAbelianCocycle_iff (φ : G ≃ Bool × Bool)
    (hφ : ∀ g h, φ (g * h) = op e (φ g) (φ h)) :
    IsAbelianCocycle e w c ↔
      IsAbelianMulCocycle₃ (fun g h k => w (φ g) (φ h) (φ k)) (fun g h => c (φ g) (φ h)) ∧
        IsNormalizedMulCocycle₃ (fun g h k => w (φ g) (φ h) (φ k)) := by
  have h1 : φ 1 = (false, false) := by
    have := hφ 1 1
    rw [mul_one] at this
    revert this
    generalize φ 1 = x
    revert x
    cases e <;> decide
  constructor
  · intro h
    have hc : IsMulCocycle₃B fun g h k => w (φ g) (φ h) (φ k) := fun g₁ g₂ g₃ g₄ => by
      simpa only [hφ] using h.pentagon (φ g₁) (φ g₂) (φ g₃) (φ g₄)
    refine ⟨⟨hc, fun g₁ g₂ g₃ => ?_, fun g₁ g₂ g₃ => ?_⟩, hc, fun g k => ?_⟩
    · simpa [← hφ, mul_comm, mul_left_comm, mul_assoc] using h.hexagon (φ g₁) (φ g₂) (φ g₃)
    · have := congrArg (·⁻¹) (h.hexagon_inv (φ g₃) (φ g₁) (φ g₂))
      simpa [← hφ, mul_comm, mul_left_comm, mul_assoc] using this
    · simpa [h1] using h.unit_mid (φ g) (φ k)
  · rintro ⟨⟨hc, hx, hy⟩, -, hn⟩
    have hu := φ.surjective
    have hm : ∀ x z, w x (false, false) z = 1 := hu.forall₂.2 fun g k => by
      simpa [h1] using hn g k
    have hl : ∀ y z, w (false, false) y z = 1 := hu.forall₂.2 fun g k => by
      simpa [hm, h1] using hc 1 1 g k
    have hr : ∀ x y, w x y (false, false) = 1 := hu.forall₂.2 fun g k => by
      simpa [hm, h1] using hc g k 1 1
    exact
      { unit_left := hl
        unit_mid := hm
        unit_right := hr
        c_left := hu.forall.2 fun g => by simpa [h1, hl, hr, hm] using hy 1 1 g
        c_right := hu.forall.2 fun g => by simpa [h1, hl, hr, hm] using hx g 1 1
        pentagon := hu.forall₂.2 fun g₁ g₂ => hu.forall₂.2 fun g₃ g₄ => by
          simpa only [hφ] using hc g₁ g₂ g₃ g₄
        hexagon := hu.forall₂.2 fun g₁ g₂ => hu.forall.2 fun g₃ => by
          simpa [← hφ, mul_comm, mul_left_comm, mul_assoc] using hx g₁ g₂ g₃
        hexagon_inv := hu.forall₂.2 fun g₁ g₂ => hu.forall.2 fun g₃ => by
          have := congrArg (·⁻¹) (hy g₂ g₃ g₁)
          simpa [← hφ, mul_comm, mul_left_comm, mul_assoc] using this }

/-- Pairs of parities label the Klein four-group. -/
theorem exists_labelling_klein : ∃ φ : Multiplicative (ZMod 2 × ZMod 2) ≃ Bool × Bool,
    ∀ g h, φ (g * h) = op false (φ g) (φ h) :=
  ⟨{ toFun := fun g => (g.toAdd.1 = 1, g.toAdd.2 = 1)
     invFun := fun x => .ofAdd (if x.1 then 1 else 0, if x.2 then 1 else 0)
     left_inv := fun g => by revert g; decide
     right_inv := fun x => by revert x; decide }, by decide⟩

/-- Pairs of parities label the cyclic group of order four. -/
theorem exists_labelling_cyclic : ∃ φ : Multiplicative (ZMod 4) ≃ Bool × Bool,
    ∀ g h, φ (g * h) = op true (φ g) (φ h) :=
  ⟨{ toFun := fun g => (g.toAdd = 2 ∨ g.toAdd = 3, g.toAdd = 1 ∨ g.toAdd = 3)
     invFun := fun x => .ofAdd ((if x.1 then 2 else 0) + if x.2 then 1 else 0)
     left_inv := fun g => by revert g; decide
     right_inv := fun x => by revert x; decide }, by decide⟩

end Published2.Links.AbelianCocycle
