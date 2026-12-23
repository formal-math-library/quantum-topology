/-
Over vector spaces a relative Deligne–Kelly product is a Deligne–Kelly product.
-/
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced
import Canon.TensorCat.DeligneKelly
import Canon.TensorCat.RelativeDeligneKelly

/-!
# Relative products over vector spaces

A right exact bilinear functor out of module categories over finite-dimensional vector spaces
has exactly one balancing, whatever linear category it takes values in. So a universal balanced
functor over vector spaces is a Deligne–Kelly product of the underlying linear categories.

* `HigherFusion.isDeligneKellyProduct_of_vect`
-/

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace HigherFusion

variable {k : Type w} [Field k]
  {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction (FGModuleCat.{w} k) M]
  {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} k) N]
  {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]

/-- The functor of two variables under a relative Deligne–Kelly product over finite-dimensional
vector spaces, acting right exactly and linearly, is a Deligne–Kelly product. -/
theorem isDeligneKellyProduct_of_vect
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} k) M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} k) N))
    {T : BalancedFunctor k (FGModuleCat.{w} k) M N P} (hT : IsRelativeDeligneKellyProduct k T) :
    IsDeligneKellyProduct k T.functor where
  hasFiniteColimits := hT.hasFiniteColimits
  rexBifunctor := T.isRightExactBilinear
  isEquivalence L _ _ _ _ := by
    have := hT.isEquivalence L
    let Φ := restrictRex k L T.functor T.isRightExactBilinear
    have hfaith : Φ.Faithful := ⟨fun {G G'} {θ θ'} h => by
      have h' := congrArg (fun t => t.hom) h
      let X : (rightExactLinear k P L).FullSubcategory := ⟨G.obj, G.property⟩
      let X' : (rightExactLinear k P L).FullSubcategory := ⟨G'.obj, G'.property⟩
      let a : X ⟶ X' := ObjectProperty.homMk θ.hom
      let b : X ⟶ X' := ObjectProperty.homMk θ'.hom
      have hab : a = b := (T.postcompFunctor L).map_injective (BalancedFunctor.Hom.ext h')
      exact ObjectProperty.hom_ext _ (congrArg (·.hom) hab :)⟩
    have hfull : Φ.Full := ⟨fun {G G'} β => by
      let X : (rightExactLinear k P L).FullSubcategory := ⟨G.obj, G.property⟩
      let X' : (rightExactLinear k P L).FullSubcategory := ⟨G'.obj, G'.property⟩
      obtain ⟨θ, hθ⟩ := (T.postcompFunctor L).map_surjective
        (⟨β.hom, FiniteModules.balancing_comm_of_natTrans (S := k) hM
          ((T.postcompFunctor L).obj X) ((T.postcompFunctor L).obj X') β.hom⟩ :
          (T.postcompFunctor L).obj X ⟶ (T.postcompFunctor L).obj X')
      exact ⟨ObjectProperty.homMk θ.hom, ObjectProperty.hom_ext _ (congrArg (·.natTrans) hθ)⟩⟩
    have hess : Φ.EssSurj := ⟨fun F => by
      obtain ⟨G, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := T.postcompFunctor L)
        (FiniteModules.vectBalancedFunctor hM hN F.property)
      exact ⟨⟨G.obj, G.property⟩, ⟨ObjectProperty.isoMk _ (BalancedFunctor.functorIso e)⟩⟩⟩
    exact
      { faithful := ⟨fun {X Y} f g hfg => Core.hom_ext (Φ.map_injective
          (congrArg (fun t : CoreHom _ _ => t.iso.hom) hfg))⟩
        full := ⟨fun {X Y} g => ⟨⟨Φ.preimageIso g.iso⟩, Core.hom_ext (Φ.map_preimage g.iso.hom)⟩⟩
        essSurj := ⟨fun B => ⟨⟨Φ.objPreimage B.of⟩, ⟨Core.isoMk (Φ.objObjPreimageIso B.of)⟩⟩⟩ }

end HigherFusion
