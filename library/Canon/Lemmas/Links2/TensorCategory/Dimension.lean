import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Canon.Lemmas.Grothendieck.PrincipalIdealDomain

/-!
# Dimensions of the vector spaces of a quasi-fibre functor

A quasi-fibre functor `F` on a monoidal category is a quasi-tensor functor to the finite-dimensional
vector spaces.  The dimension of `F(X)` depends only on the isomorphism class of the object `X`, and
it is multiplicative.

## Main definitions

* `Published2.TensorCategory.skeletonDimension F`: the dimension, on the monoid of isomorphism
  classes.
-/

noncomputable section

namespace Published2.TensorCategory

open CategoryTheory MonoidalCategory TensorCat.GrothendieckRing

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The dimension of the vector space `F(X)`, as a function of the isomorphism class of the object
`X`. It is multiplicative, because `F(X ⊗ Y)` is isomorphic to `F(X) ⊗ F(Y)`. -/
def skeletonDimension (F : QuasiTensorFunctor k C (FGModuleCat.{w} k)) : Skeleton C →* ℤ where
  toFun x := Module.finrank k (F.toFunctor.obj ((fromSkeleton C).obj x))
  map_one' := by
    rw [Skeleton.one_eq, finrank_eq_of_fgModuleCat_iso k
      (F.toFunctor.mapIso (fromSkeletonToSkeletonIso _) ≪≫ F.unitIso.symm)]
    exact congrArg Nat.cast (Module.finrank_self k)
  map_mul' x y := by
    have e : F.toFunctor.obj ((fromSkeleton C).obj (x * y)) ≅
        F.toFunctor.obj ((fromSkeleton C).obj x) ⊗ F.toFunctor.obj ((fromSkeleton C).obj y) :=
      F.toFunctor.mapIso (fromSkeletonToSkeletonIso _) ≪≫ (F.tensorIso.app (_, _)).symm
    rw [finrank_eq_of_fgModuleCat_iso k e, ← Nat.cast_mul]
    exact congrArg Nat.cast (Module.finrank_tensorProduct ..)

theorem skeletonDimension_toSkeleton (F : QuasiTensorFunctor k C (FGModuleCat.{w} k)) (X : C) :
    skeletonDimension F (toSkeleton X) = Module.finrank k (F.toFunctor.obj X) :=
  congrArg Nat.cast
    (finrank_eq_of_fgModuleCat_iso k (F.toFunctor.mapIso (fromSkeletonToSkeletonIso X)))

end Published2.TensorCategory
