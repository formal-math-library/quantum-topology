import Canon.Lemmas.Subfactor.TowerEval

/-!
# The labels of a Jones tower are relative commutants

The boxes of a planar tangle that is evaluated in a tower `T 0 ⊆ T 1 ⊆ ⋯` of star-subalgebras are
labelled by the elements of `Subfactor.Tower.Label T k`. This star-algebra is the relative commutant
`(T 0)' ∩ T k`, that is `Subfactor.relativeCommutant (T 0) (T k)`, and every relative commutant
`S' ∩ R` is the star-algebra of labels of a sequence of star-subalgebras.

## Main definitions

* `Published.Links.TowerLabel.labelEquiv`: the identity, as an isomorphism of star-algebras from the
  labels to the relative commutant.

## Main results

* `Published.Links.TowerLabel.label_eq_relativeCommutant`: the two are the same type.
* `Published.Links.TowerLabel.relativeCommutant_eq_label`: every relative commutant is a type of
  labels.
-/

namespace Published.Links.TowerLabel

open Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- **The labels are the relative commutant.** For every sequence `T` of star-subalgebras and every
`k`, the type `Subfactor.Tower.Label T k` is the star-subalgebra `Subfactor.relativeCommutant` of
the elements of `T k` that commute with `T 0`. -/
theorem label_eq_relativeCommutant (T : ℕ → StarSubalgebra ℂ B) (k : ℕ) :
    Tower.Label T k = relativeCommutant (T 0) (T k) :=
  rfl

/-- The isomorphism of star-algebras between the labels `Subfactor.Tower.Label T k` and the relative
commutant `Subfactor.relativeCommutant (T 0) (T k)`: it does not move the elements. -/
def labelEquiv (T : ℕ → StarSubalgebra ℂ B) (k : ℕ) :
    Tower.Label T k ≃⋆ₐ[ℂ] relativeCommutant (T 0) (T k) :=
  StarAlgEquiv.refl ℂ _

/-- A label and its image in the relative commutant are the same element of the ambient
algebra. -/
@[simp]
theorem coe_labelEquiv (T : ℕ → StarSubalgebra ℂ B) (k : ℕ) (x : Tower.Label T k) :
    (labelEquiv T k x : B) = x :=
  rfl

/-- Every relative commutant `S' ∩ R` is a type of labels: that of level `1` of any sequence of
star-subalgebras that begins with `S` and `R`. -/
theorem relativeCommutant_eq_label (S R : StarSubalgebra ℂ B) (T : ℕ → StarSubalgebra ℂ B)
    (h0 : T 0 = S) (h1 : T 1 = R) : relativeCommutant S R = Tower.Label T 1 := by
  rw [← h0, ← h1]

end Published.Links.TowerLabel
