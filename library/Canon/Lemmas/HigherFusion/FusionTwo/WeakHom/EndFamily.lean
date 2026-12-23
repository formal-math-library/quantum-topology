import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.EndTensor
import Canon.Lemmas.FurtherNotions.DeloopingExtension.OverTransformation
import Canon.Lemmas.FurtherNotions.DeloopingExtension.UnitCell
import Canon.TensorCat.Suspension.CompositeHomomorphism

/-!
# Monoidal transformations from squares between ends

Let `K`, `T` and `H` be monoidal 2-functors such that the structural 2-morphisms of `K` and `T`
are equalities.  A family of ends of `H` from the values of `K` to those of `T`, with squares that
respect composition and tensor products, is a monoidal transformation from `K` to the composite of
`T` and `H`.

## Main definitions and results

* `CategoryTheory.Bicategory.MonoidalHomomorphism.IsStrict`: the condition on `K` and `T`.
* `CategoryTheory.Bicategory.EndFamily K T H`: families of ends with squares.
* `CategoryTheory.Bicategory.EndFamily.exists_monoidalTransformation`: the transformation.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory TensorComparison MonoidalHomomorphismData
open FurtherProofs.EmergentFermions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {M' : Type u₃} [Bicategory.{w₃, v₃} M']
  {R : MonoidalBicategory A} {S : MonoidalBicategory M} {S' : MonoidalBicategory M'}

/-- A monoidal 2-functor whose structural 2-morphisms are equalities, but for the units. -/
structure MonoidalHomomorphism.IsStrict (K : MonoidalHomomorphism R S) : Prop where
  /-- Identities are preserved. -/
  exists_mapId (a : A) : ∃ e, (K.mapId a).hom = eqToHom e
  /-- Composites are preserved. -/
  exists_mapComp {a b c : A} (f : a ⟶ b) (g : b ⟶ c) : ∃ e, (K.mapComp f g).hom = eqToHom e
  /-- Tensor products of 1-morphisms are preserved. -/
  exists_χNat {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b') :
    ∃ e, (tensorComparisonNat K.χ.hom f g).hom = eqToHom e
  /-- Associators are preserved. -/
  exists_ω (a b c : A) : ∃ e, (K.ω a b c).hom = eqToHom e

/-- A family of ends of `H` from the values of `K` to those of `T`, with squares. -/
structure EndFamily (K : MonoidalHomomorphism R S') (T : MonoidalHomomorphism R S)
    (H : MonoidalHomomorphism S S') where
  /-- The ends. -/
  mor (a : A) : K.obj a ⟶ H.obj (T.obj a)
  /-- The squares at 1-morphisms. -/
  nat {a b : A} (f : a ⟶ b) : K.map f ≫ mor b ≅ mor a ≫ H.map (T.map f)
  /-- The squares at tensor products. -/
  mul (a b : A) : K.χApp a b ≫ mor (R.tensorObj a b) ≅
    H.toMonoidalHomomorphismData.tensorEnd (mor a) (mor b) ≫ H.map (T.χApp a b)

namespace EndFamily

variable {K : MonoidalHomomorphism R S'} {T : MonoidalHomomorphism R S}
  {H : MonoidalHomomorphism S S'} (E : EndFamily K T H)

/-- An end of the family. -/
abbrev endAt (a : A) : Ends H := ⟨K.obj a, T.obj a, E.mor a⟩

/-- The square at a 1-morphism. -/
abbrev sq {a b : A} (f : a ⟶ b) : E.endAt a ⟶ E.endAt b := ⟨K.map f, T.map f, E.nat f⟩

/-- The square at a tensor product. -/
abbrev mulSq (a b : A) : Ends.tensorObj (E.endAt a) (E.endAt b) ⟶ E.endAt (R.tensorObj a b) :=
  ⟨K.χApp a b, T.χApp a b, E.mul a b⟩

/-- Equal squares lie over each other, by any equalities of their sides. -/
theorem _root_.CategoryTheory.Pseudofunctor.OverEnd.overCell_of_exists {F : M ⥤ᵖ M'}
    {e e' : F.OverEnd} {f g : e ⟶ e'} (h : f = g) {t : f.fst ⟶ g.fst} {s : f.snd ⟶ g.snd}
    (ht : ∃ p, t = eqToHom p) (hs : ∃ p, s = eqToHom p) : F.OverCell f.iso g.iso t s := by
  obtain ⟨p, rfl⟩ := ht
  obtain ⟨q, rfl⟩ := hs
  exact Pseudofunctor.OverEnd.overCell_of_eq h

variable (hK : K.IsStrict) (hT : T.IsStrict)
  (nat₂ : ∀ {a b : A} {f g : a ⟶ b} (η : f ⟶ g),
    H.toPseudofunctor.OverCell (E.nat f) (E.nat g) (K.map₂ η) (T.map₂ η))
  (sq_id : ∀ a, E.sq (𝟙 a) = 𝟙 (E.endAt a))
  (sq_comp : ∀ {a b c : A} (f : a ⟶ b) (g : b ⟶ c), E.sq (f ≫ g) = E.sq f ≫ E.sq g)

/-- The transformation. -/
def transformation : K.toPseudofunctor ⟶ T.toPseudofunctor.comp H.toPseudofunctor where
  app := E.mor
  naturality := E.nat
  naturality_naturality η := nat₂ η
  naturality_id a := Pseudofunctor.overCell_idOver_iff.1
    (Pseudofunctor.OverEnd.overCell_of_exists (sq_id a) (hK.exists_mapId a) (hT.exists_mapId a))
  naturality_comp f g := Pseudofunctor.overCell_compOver_iff.1
    (Pseudofunctor.OverEnd.overCell_of_exists (sq_comp f g) (hK.exists_mapComp f g)
      (hT.exists_mapComp f g))

variable
  (mul_nat : ∀ {a b a' b' : A} (f : a ⟶ a') (g : b ⟶ b'),
    Ends.tensorHom (E.sq f) (E.sq g) ≫ E.mulSq a' b' = E.mulSq a b ≫ E.sq (R.tensorHom f g))
  (mul_assoc : ∀ a b c, Ends.tensorHom (E.mulSq a b) (𝟙 (E.endAt c)) ≫
      E.mulSq (R.tensorObj a b) c ≫ E.sq (R.assocApp a b c) =
    Ends.assocHom (E.endAt a) (E.endAt b) (E.endAt c) ≫
      Ends.tensorHom (𝟙 (E.endAt a)) (E.mulSq b c) ≫ E.mulSq a (R.tensorObj b c))

/-- The tensor products lie over each other. -/
def tensorOver : TensorOver T.toMonoidalHomomorphismData K.toMonoidalHomomorphismData
    H.toMonoidalHomomorphismData (E.transformation hK hT nat₂ sq_id sq_comp) where
  square := E.mul
  over_χ f g := Pseudofunctor.OverEnd.overCell_of_exists (mul_nat f g) (hK.exists_χNat f g)
    (hT.exists_χNat f g)
  over_ω a b c := Pseudofunctor.OverEnd.overCell_of_exists (mul_assoc a b c) (hK.exists_ω a b c)
    (hT.exists_ω a b c)

include hK hT nat₂ sq_id sq_comp mul_nat mul_assoc in
/-- **The ends are a monoidal transformation**, if they are equivalences. -/
theorem exists_monoidalTransformation (hE : ∀ a, IsEquivalence (E.mor a)) :
    ∃ θ : MonoidalTransformation K (FurtherNotions.compHomomorphism T H),
      ∀ a, IsEquivalence (θ.app a) := by
  let Q := E.tensorOver hK hT nat₂ sq_id sq_comp mul_nat mul_assoc
  obtain ⟨θ, hθ⟩ := MonoidalTransformationData.exists_monoidalTransformation (H₁ := K)
    (H₂ := FurtherNotions.compHomomorphism T H) (E.transformation hK hT nat₂ sq_id sq_comp) (hE _)
    Q.tensorMod Q.tensorMod_natural Q.assocCube
  exact ⟨θ, fun a => hθ ▸ hE a⟩

end EndFamily

end CategoryTheory.Bicategory
