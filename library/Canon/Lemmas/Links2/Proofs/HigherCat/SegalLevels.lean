/-
The Segal maps of Γ-objects in n-uple simplicial spaces, in the proofs and in the library.
-/
import Canon.CobordismLurie.AnyUniverse.Proofs.Descent.SymmetricMonoidal
import Canon.Published2.GammaSpace.SegalMaps

/-!
# Segal maps at a level

The proofs regard a Γ-object in n-uple simplicial spaces as a diagram on pairs of an object of `Γ`
and a multi-index, and form the Segal map at a multi-index with values in the product of simplicial
sets that is taken degree by degree.  This is the value at the multi-index of the Segal map of the
Γ-object.

## Main statements

* `Published2.Links.HigherCat.powerIso`: the two products are isomorphic, with the same projections.
* `Published2.Links.HigherCat.segalLevels_app`: the isomorphism takes one Segal map to the other.
-/

universe u

open CategoryTheory Limits Opposite HigherCat CobordismLurie.AnyUniverse Published2.GammaSpace

noncomputable section

namespace Published2.Links.HigherCat

variable {n : ℕ} (m : ℕ) (k : (Fin n → SimplexCategory)ᵒᵖ)
  (Z : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})

/-- The value at the multi-index `k` of the `m`-fold power of the value at `⟨1⟩` of a Γ-object is
the product that the proofs take degree by degree. -/
def powerIso : ((∏ᶜ fun _ : Fin m ↦ (evaluation SegalGamma (NUpleSimplicialSpace.{u} n)).obj
      (1 : ℕ)).obj (Functor.curry.obj Z)).obj k ≅
    (piLevels fun _ : Fin m ↦ (((1 : ℕ), k) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)).obj Z :=
  PreservesProduct.iso ((evaluation _ _).obj (Functor.curry.obj Z) ⋙ (evaluation _ _).obj k) _ ≪≫
    (piSpaceIso fun _ : Fin m ↦ Z.obj ((1 : ℕ), k)).symm

/-- The isomorphism keeps the projections. -/
theorem powerIso_hom_comp_proj (β : Fin m) :
    (powerIso m k Z).hom ≫ piSpace.proj (fun _ : Fin m ↦ Z.obj ((1 : ℕ), k)) β =
      ((Pi.π (fun _ : Fin m ↦ (evaluation SegalGamma (NUpleSimplicialSpace.{u} n)).obj (1 : ℕ))
        β).app (Functor.curry.obj Z)).app k :=
  (Category.assoc _ _ _).trans (piComparison_comp_π
    ((evaluation _ _).obj (Functor.curry.obj Z) ⋙ (evaluation _ _).obj k) _ β)

/-- The Segal map that the proofs form at a multi-index is the value at this multi-index of the
Segal map of the Γ-object. -/
theorem segalLevels_app : (segalLevels m k).app Z =
    ((segalMap (NUpleSimplicialSpace.{u} n) m).app (Functor.curry.obj Z)).app k ≫
      (powerIso m k Z).hom := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ funext fun β ↦ ?_
  have h := congrArg (fun q ↦ ((segalMap (NUpleSimplicialSpace.{u} n) m).app
    (Functor.curry.obj Z)).app k ≫ q) (powerIso_hom_comp_proj m k Z β)
  have h' := congrArg (fun q ↦ NatTrans.app (NatTrans.app q (Functor.curry.obj Z)) k)
    (Pi.lift_π (fun β : Fin m ↦ (evaluation SegalGamma (NUpleSimplicialSpace.{u} n)).map
      (SegalGamma.segalMorphism m β)) β)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (h.trans h') l) x).symm

end Published2.Links.HigherCat
