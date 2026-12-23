import Canon.Lemmas.CategoryTheory.Linear.YonedaTensor
import Canon.Published2.DayConvolution.Yoneda

/-!
# The Day convolution of representable presheaves

On a small linear monoidal category the proofs show that the presheaf represented by a tensor
product is a Day convolution of the presheaves represented by the factors. It is the official one.

## Main result

* `ofYoneda_eq`: the two Day convolutions of representable presheaves are equal.
-/

universe w

namespace Published2.Links.Category

open CategoryTheory MonoidalCategory Opposite

variable {k : Type w} [CommRing k] {A : Type w} [SmallCategory A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- The official Day convolution of the presheaves represented by two objects is that of the
proofs. -/
theorem ofYoneda_eq (X Y : A) :
    Published2.DayConvolution.ofYoneda (k := k) X Y = Linear.yonedaDayConvolution X Y := by
  have h : (Published2.DayConvolution.ofYoneda (k := k) X Y).unit = Linear.yonedaTensor X Y :=
    NatTrans.ext (funext fun _ => ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl)
  unfold Published2.DayConvolution.ofYoneda Linear.yonedaDayConvolution
  congr 1

end Published2.Links.Category
