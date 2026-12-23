import Canon.Lemmas.TensorCat.Ambidexterity.PartialTrace
import Canon.Lemmas.TensorCat.PointedPivotal

/-!
# Partial traces of lines

In the pointed category of a bicharacter, with the pivotal structure of a character `κ`, the
dimension of a line of degree `g` is `(κ g)⁻¹`, and closing a line of degree `g` in a partial trace
multiplies by `κ g`.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace FurtherNotions

variable {A R : Type*} [AddCommGroup A] [CommRing R] {b : Bicharacter A R}

/-- The dimension of a line. -/
theorem scalar_dim_pointed (κ : A → Rˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v) (x : Pointed b) :
    letI := Pointed.pivotalOfCharacter (b := b) κ hκ
    Pointed.scalar (PivotalCategoryB.dim x) = ↑(κ x.deg)⁻¹ := by
  let _ := Pointed.pivotalOfCharacter (b := b) κ hκ
  simp [PivotalCategoryB.dim, PivotalCategoryB.leftTrace]

/-- The partial trace over the second of two lines. -/
theorem scalar_partialTracePlus_pointed (κ : A → Rˣ) (hκ : ∀ u v, κ (u + v) = κ u * κ v)
    {x y : Pointed b} (f : x ⊗ y ⟶ x ⊗ y) :
    letI := Pointed.pivotalOfCharacter (b := b) κ hκ
    Pointed.scalar (partialTracePlus PivotalCategoryB.pivotalNatIso f) =
      Pointed.scalar f * κ y.deg := by
  let _ := Pointed.pivotalOfCharacter (b := b) κ hκ
  rw [PivotalCategoryB.partialTracePlus_eq_ptrRight]
  simp [PivotalCategoryB.ptrRight, Pivotal.rightPartialTrace,
    PivotalCategoryB.leftDualPairing_evaluation, mul_comm]

end FurtherNotions
