import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.Basic

/-!
# The underlying category of a square-zero extension

The proofs about factorization homology form the category of the pairs of an object of `A` and an
object of `M`, for two locally presentable linear categories `A` and `M`.  It is Mathlib's product
category of `A` and `M`: the functor that is given by the two projections is an isomorphism of
categories, and sums and multiples of morphisms are formed in each of the two parts.

## Main results

* `Published2.Links.SquareZero.equivProd`: the isomorphism of categories.
* `Published2.Links.SquareZero.map_smul_add`: it is linear.
-/

open CategoryTheory FactorizationHomology.Bridge FactorizationHomology.Bridge.SquareZero

universe w v u

namespace Published2.Links.SquareZero

variable {k : Type w} [CommRing k] (A M : Pr.{w, v, u} k)

/-- **The category of pairs is the product category**, by the functor given by the two projections.
Both composites with the inverse functor are equal to the identity functors. -/
def equivProd : SquareZero A M ≌ A.carrier × M.carrier where
  functor := (fstFunctor A M).prod' (sndFunctor A M)
  inverse := lift (CategoryTheory.Prod.fst _ _) (CategoryTheory.Prod.snd _ _)
  unitIso := Iso.refl (𝟭 (SquareZero A M))
  counitIso := Iso.refl (𝟭 (A.carrier × M.carrier))
  functor_unitIso_comp _ := Category.comp_id _

/-- The equivalence is an isomorphism of categories. -/
theorem functor_comp_inverse :
    (equivProd A M).functor ⋙ (equivProd A M).inverse = 𝟭 _ ∧
      (equivProd A M).inverse ⋙ (equivProd A M).functor = 𝟭 _ :=
  ⟨rfl, rfl⟩

variable {A M}

/-- The isomorphism is linear. -/
theorem map_smul_add {X Y : SquareZero A M} (r : k) (f g : X ⟶ Y) :
    (equivProd A M).functor.map (r • f + g) = (r • f.fst + g.fst, r • f.snd + g.snd) :=
  rfl

end Published2.Links.SquareZero
