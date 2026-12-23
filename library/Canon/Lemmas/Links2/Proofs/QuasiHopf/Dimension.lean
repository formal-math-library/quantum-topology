/-
Dimensions of the representations of a quasi-bialgebra.
-/
import Canon.Lemmas.CategoryTheory.FibreFunctor.Semisimple
import Canon.Lemmas.QuasiHopf.Dimension
import Canon.Published2.TensorCategory.DimensionCharacter

/-!
# Dimensions of the representations of a quasi-bialgebra

The forgetful functor from the finite-dimensional representations of a quasi-bialgebra to the
finite-dimensional vector spaces is a quasi-tensor functor. The character of the Grothendieck ring
that sends a representation to its dimension is the official character of this functor, for all
quasi-bialgebras whose representations form a fusion category.

## Main results

* `Published2.Links.QuasiHopf.forget`: the forgetful functor as a quasi-tensor functor.
* `Published2.Links.QuasiHopf.dimHom_eq`: the two characters.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace Published2.Links.QuasiHopf

universe u v

variable {k : Type u} {H : Type v} [Field k] [Ring H] [Algebra k H] (Q : Hopf.QuasiBialgebra k H)

/-- The vector space of a representation of a quasi-bialgebra. -/
def forgetFunctor : Hopf.QuasiBialgebra.Rep Q ⥤ FGModuleCat.{u} k where
  obj M := FGModuleCat.of k M.V
  map f := FGModuleCat.ofHom f.1

instance : (forgetFunctor Q).Additive where

instance : (forgetFunctor Q).Linear k where

instance : (forgetFunctor Q).Faithful where
  map_injective h := Hopf.QuasiBialgebra.Rep.hom_ext (congrArg (fun f => f.hom.hom) h)

/-- An additive functor on a semisimple category is exact. -/
private theorem isExact {C : Type*} [Category C] [Preadditive C] [Linear k C] [IsLocallyFinite k C]
    [IsSemisimple C] {D : Type*} [Category D] [Abelian D] (F : C ⥤ D) [F.Additive] :
    PreservesFiniteLimits F ∧ PreservesFiniteColimits F := by
  have hC := IsSemisimple.isSemisimpleObject (C := C)
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact ⟨FibreFunctor.preservesFiniteLimits_of_semisimple F hC,
    FibreFunctor.preservesFiniteColimits_of_semisimple F hC⟩

/-- The forgetful functor of the representations of a quasi-bialgebra is a quasi-tensor functor:
the vector space of a tensor product is the tensor product of the vector spaces. -/
def forget [IsFusion k (Hopf.QuasiBialgebra.Rep Q)] :
    QuasiTensorFunctor k (Hopf.QuasiBialgebra.Rep Q) (FGModuleCat.{u} k) where
  toFunctor := forgetFunctor Q
  preservesFiniteLimits := (isExact (k := k) (forgetFunctor Q)).1
  preservesFiniteColimits := (isExact (k := k) (forgetFunctor Q)).2
  tensorIso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    FGModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  unitIso := Iso.refl _

/-- **Dimension characters.** The character of the Grothendieck ring of the representations of a
quasi-bialgebra that sends the class of a representation to its dimension is the official character
of the forgetful functor, whenever the representations form a fusion category. -/
theorem dimHom_eq [IsFusion k (Hopf.QuasiBialgebra.Rep Q)] :
    Hopf.QuasiBialgebra.Rep.dimHom Q =
      Published2.TensorCategory.dimensionCharacter (forget Q) :=
  GrothendieckRing.ringHom_ext fun M => by
    rw [Hopf.QuasiBialgebra.Rep.dimHom_mk, Published2.TensorCategory.dimensionCharacter,
      GrothendieckRing.liftRingHom_mk, Published2.TensorCategory.skeletonDimension_toSkeleton]
    rfl

end Published2.Links.QuasiHopf

end
