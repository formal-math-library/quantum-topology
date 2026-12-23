import Canon.CategoryTheory.Monoidal.Functor.Strong

/-!
# Changing the objects in the image of a braided functor

* `Published3.BraidedFunctor.copyObj F obj e`: the braided functor `F` with its values replaced by
  the isomorphic objects `obj X`.
* `Published3.BraidedFunctor.isoCopyObj F obj e`: it is isomorphic to `F`.
-/

open CategoryTheory MonoidalCategory Functor.Monoidal

namespace Published3.BraidedFunctor

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] (F : BraidedFunctor C D) (obj : C → D)
  (e : ∀ X, F.obj X ≅ obj X)

/-- The braided functor `F` with its values replaced by the isomorphic objects `obj X`. -/
def copyObj : BraidedFunctor C D where
  toFunctor := F.toFunctor.copyObj obj e
  braided :=
    letI := transport (F.toFunctor.isoCopyObj obj e)
    haveI := natTransIsMonoidal_of_transport (F.toFunctor.isoCopyObj obj e)
    { braided := (Functor.LaxBraided.ofNatIso (F.toFunctor.isoCopyObj obj e)).braided }

/-- The natural isomorphism between `F` and the functor with the new values. -/
def natIsoCopyObj : F.toFunctor ≅ (copyObj F obj e).toFunctor :=
  F.toFunctor.isoCopyObj obj e

instance : NatTrans.IsMonoidal (natIsoCopyObj F obj e).hom :=
  natTransIsMonoidal_of_transport (F.toFunctor.isoCopyObj obj e)

/-- The functor with the new values is isomorphic to `F`. -/
def isoCopyObj : F ≅ copyObj F obj e where
  hom := { hom := (natIsoCopyObj F obj e).hom }
  inv := { hom := (natIsoCopyObj F obj e).inv }
  hom_inv_id := BraidedFunctor.Hom.ext (natIsoCopyObj F obj e).hom_inv_id
  inv_hom_id := BraidedFunctor.Hom.ext (natIsoCopyObj F obj e).inv_hom_id

end Published3.BraidedFunctor
