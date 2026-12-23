/-
The composites of five morphisms of a braided category are the official pentagonator endomorphisms.
-/
import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.Symbol
import Canon.Published2.DouglasReutter.BraidedPentagon

/-!
# The pentagonator endomorphism of a braided category

The proof composes five morphisms of a braided category, with one braiding, to an endomorphism of a
product of three objects: `DouglasReutter.ribbonPentagonPos` and `DouglasReutter.ribbonPentagonNeg`.
They are the official pentagonator endomorphisms of a 4-simplex.

## Main results

* `Published2.Links.Delooping.ribbonPentagonPos_eq`, for a positive 4-simplex.
* `Published2.Links.Delooping.ribbonPentagonNeg_eq`, for a negative one.
-/

open CategoryTheory MonoidalCategory

namespace Published2.Links.Delooping

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : C}

/-- The composite of a positive 4-simplex is the official pentagonator endomorphism. -/
theorem ribbonPentagonPos_eq (p0123 : a023 ⊗ a012 ⟶ a013 ⊗ a123)
    (p0134 : a034 ⊗ a013 ⟶ a014 ⊗ a134) (p1234 : a134 ⊗ a123 ⟶ a124 ⊗ a234)
    (m0124 : a014 ⊗ a124 ⟶ a024 ⊗ a012) (m0234 : a024 ⊗ a234 ⟶ a034 ⊗ a023) :
    DouglasReutter.ribbonPentagonPos p0123 p0134 p1234 m0124 m0234 =
      DouglasReutter.braidedPentagonPos p0123 p0134 p1234 m0124 m0234 :=
  rfl

/-- The composite of a negative 4-simplex is the official pentagonator endomorphism. -/
theorem ribbonPentagonNeg_eq (p0234 : a034 ⊗ a023 ⟶ a024 ⊗ a234)
    (p0124 : a024 ⊗ a012 ⟶ a014 ⊗ a124) (m1234 : a124 ⊗ a234 ⟶ a134 ⊗ a123)
    (m0134 : a014 ⊗ a134 ⟶ a034 ⊗ a013) (m0123 : a013 ⊗ a123 ⟶ a023 ⊗ a012) :
    DouglasReutter.ribbonPentagonNeg p0234 p0124 m1234 m0134 m0123 =
      DouglasReutter.braidedPentagonNeg p0234 p0124 m1234 m0134 m0123 :=
  rfl

end Published2.Links.Delooping
