import Canon.Bridge.Proofs.PrTensor.Central
import Canon.Lemmas.BraidedDualizability.ProductExtension.CentralProduct
import Canon.Published2.CentralPair

/-!
# Central algebras from two functors to a centre

A braided functor `L` from `A` and a braided functor `R` from the braiding reverse of `B` to the
Drinfeld centre of a tensor category, with images that centralize each other, give a central algebra
over `A` and `B`. The constructions `BraidedDualizability.centralAlgOfPair` and
`Canon.Bridge.PrTensorCells.ofPair` take for `R` a monoidal functor from `B` that carries the
inverse braiding to the braiding; both are the official construction
`Published2.CentralPair.centralAlg`.

## Main statements

* `Published2.Links.CentralPair.centralAlgOfPair_eq`
* `Published2.Links.CentralPair.ofPair_eq`
-/

open CategoryTheory MonoidalCategory PrTensor

universe u

namespace Published2.Links.CentralPair

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- A monoidal functor from `B` that carries the inverse braiding to the braiding is a braided
functor from the braiding reverse of `B`. -/
@[instance_reducible]
def braidedOfReverse {T : TensCat k} (R : B.carrier ⥤ Center T.carrier) [R.Monoidal]
    (hR : ∀ x y : B.carrier, Functor.LaxMonoidal.μ R x y ≫ R.map (B.braided.braiding y x).inv =
      (β_ (R.obj x) (R.obj y)).hom ≫ Functor.LaxMonoidal.μ R y x) :
    Functor.Braided (C := B.bop.carrier) R :=
  @Functor.Braided.mk B.carrier _ _ (reverseBraiding B.carrier) (Center T.carrier) _ _ _
    R inferInstance hR

/-- **Central algebras from two functors.** For every tensor category `T`, every braided functor `L`
from `A` and every monoidal functor `R` from `B` to the centre of `T` that carries the inverse
braiding to the braiding, both cocontinuous and linear and with images that centralize each other,
the central algebra of the proofs is the official one for `L` and for `R` as a braided functor from
the braiding reverse of `B`. -/
theorem centralAlgOfPair_eq (T : TensCat k) (L : A.carrier ⥤ Center T.carrier) [L.Braided]
    (R : B.carrier ⥤ Center T.carrier) [R.Monoidal]
    (hR : ∀ x y : B.carrier, Functor.LaxMonoidal.μ R x y ≫ R.map (B.braided.braiding y x).inv =
      (β_ (R.obj x) (R.obj y)).hom ≫ Functor.LaxMonoidal.μ R y x)
    (hc : ∀ (a : A.carrier) (b : B.carrier),
      (β_ (L.obj a) (R.obj b)).hom ≫ (β_ (R.obj b) (L.obj a)).hom = 𝟙 _)
    (hLc : IsCocontinuousLinear k (L ⋙ Center.forget T.carrier))
    (hRc : IsCocontinuousLinear k (R ⋙ Center.forget T.carrier)) :
    BraidedDualizability.centralAlgOfPair T L R hR hc hLc hRc =
      letI := braidedOfReverse R hR
      Published2.CentralPair.centralAlg T L (R : B.bop.carrier ⥤ Center T.carrier) hLc hRc hc :=
  rfl

/-- **Central algebras from two functors, second construction.** The bridge between the two
parts of the library on tensor categories builds central algebras from the same data; they are the official
ones too. -/
theorem ofPair_eq (T : TensCat k) (L : A.carrier ⥤ Center T.carrier) [L.Braided]
    (R : B.carrier ⥤ Center T.carrier) [R.Monoidal]
    (hR : ∀ x y : B.carrier, Functor.LaxMonoidal.μ R x y ≫ R.map (B.braided.braiding y x).inv =
      (β_ (R.obj x) (R.obj y)).hom ≫ Functor.LaxMonoidal.μ R y x)
    (hc : ∀ (a : A.carrier) (b : B.carrier),
      (β_ (L.obj a) (R.obj b)).hom ≫ (β_ (R.obj b) (L.obj a)).hom = 𝟙 _)
    (hLc : IsCocontinuousLinear k (L ⋙ Center.forget T.carrier))
    (hRc : IsCocontinuousLinear k (R ⋙ Center.forget T.carrier)) :
    Canon.Bridge.PrTensorCells.ofPair T L R hR hc hLc hRc =
      letI := braidedOfReverse R hR
      Published2.CentralPair.centralAlg T L (R : B.bop.carrier ⥤ Center T.carrier) hLc hRc hc :=
  rfl

end Published2.Links.CentralPair
