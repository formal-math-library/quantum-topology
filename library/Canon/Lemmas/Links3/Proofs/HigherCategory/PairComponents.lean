import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.UnitTranslation
import Canon.Published3.SegalSpace.GammaObject

/-!
# The components of a pair

The map `Canon.GammaSpace.pairComponents`, which gives the two components of a point of the second
level of a diagram on `Γ × (Δ^op)^n`, is the official Segal map at `⟨2⟩`.

## Main definitions and results

* `Published3.Links.PairComponents.prodIso`: pairs and families of two points.
* `Published3.Links.PairComponents.segalMap_comp_prodIso`: the two maps agree.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits HigherCat HigherCat.Bridge
open Canon.GammaSpace (prodSpace pairMap)

namespace Published3.Links.PairComponents

variable {n : ℕ}

/-- The space of pairs of points of `X` is the product of two copies of `X`. -/
noncomputable def prodIso (X : NUpleSimplicialSpace.{u} n) :
    (∏ᶜ fun _ : Fin 2 => X) ≅ prodSpace (n := n) X X where
  hom := pairMap (Pi.π (fun _ : Fin 2 => X) 0) (Pi.π (fun _ : Fin 2 => X) 1)
  inv := Pi.lift (Fin.cons { app := fun k => fst (X.obj k) (X.obj k) }
    fun _ => { app := fun k => snd (X.obj k) (X.obj k) })
  hom_inv_id := by
    refine Pi.hom_ext _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [Category.assoc, Pi.lift_π, Category.id_comp]
      exact NatTrans.ext (funext fun k => lift_fst _ _)
    · rw [Category.assoc, Pi.lift_π, Category.id_comp]
      exact NatTrans.ext (funext fun k => lift_snd _ _)
  inv_hom_id := by
    refine (Canon.GammaSpace.comp_pairMap _ _ _).trans ?_
    rw [Pi.lift_π, Pi.lift_π]
    exact NatTrans.ext (funext fun k =>
      (lift_fst_snd : lift (fst (X.obj k) (X.obj k)) (snd _ _) = 𝟙 _))

/-- **The components of a pair** are the entries that the official Segal map at `⟨2⟩` gives. -/
theorem segalMap_comp_prodIso (A : Canon.GammaSpace.{u} n) :
    GammaObject.segalMap (ofGammaSpace A) 2 ≫ (prodIso (A.level 1)).hom = A.pairComponents := by
  refine (Canon.GammaSpace.comp_pairMap _ _ _).trans ?_
  exact congrArg₂ pairMap ((Pi.lift_π _ _).trans (congrArg A.levels.map
    (toCanonGamma_map_segalMorphism 2 0))) ((Pi.lift_π _ _).trans (congrArg A.levels.map
    (toCanonGamma_map_segalMorphism 2 1)))

end Published3.Links.PairComponents
