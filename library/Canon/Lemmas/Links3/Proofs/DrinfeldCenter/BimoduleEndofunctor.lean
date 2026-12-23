import Canon.Lemmas.Links3.Proofs.DrinfeldCenter.LeftDual
import Canon.Other.Proofs.Lemmas.Category.Center.BimoduleSection
import Canon.Published3.TensorCat.BimoduleEndofunctor

/-!
# The object of the centre given by a bimodule endofunctor

The proofs assign to an endofunctor `G` of a monoidal category that commutes with both actions of
the category on itself the object `G 𝟙` of the Drinfeld centre.  This is the official object.

## Main results

* `Published3.Links.BimoduleEndofunctor.compatible_iff`: the two forms of the condition that the
  isomorphisms for the left and for the right action are compatible.
* `Published3.Links.BimoduleEndofunctor.ofBilinearEndofunctor_eq`: the objects are equal.
-/

universe v u

namespace Published3.Links.BimoduleEndofunctor

open CategoryTheory MonoidalCategory
open Functor.LaxLeftLinear Functor.LaxRightLinear Functor.OplaxLeftLinear Functor.OplaxRightLinear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (G : C ⥤ C) [G.LeftLinear C]
  [G.RightLinear C]

/-- The isomorphisms by which `G` commutes with the two actions are compatible if and only if their
inverses are. -/
theorem compatible_iff (a x b : C) :
    μₗ G a x ▷ b ≫ μᵣ G (a ⊗ x) b ≫ G.map (α_ a x b).hom =
        (α_ a (G.obj x) b).hom ≫ a ◁ μᵣ G x b ≫ μₗ G a (x ⊗ b) ↔
      G.map (α_ a x b).hom ≫ δₗ G a (x ⊗ b) ≫ a ◁ δᵣ G x b =
        δᵣ G (a ⊗ x) b ≫ δₗ G a x ▷ b ≫ (α_ a (G.obj x) b).hom := by
  let s := whiskerRightIso (Functor.LeftLinear.μₗIso G a x) b ≪≫
    Functor.RightLinear.μᵣIso G (a ⊗ x) b
  let t := whiskerLeftIso a (Functor.RightLinear.μᵣIso G x b) ≪≫
    Functor.LeftLinear.μₗIso G a (x ⊗ b)
  rw [← Category.assoc (μₗ G a x ▷ b), ← Category.assoc (δᵣ G (a ⊗ x) b)]
  change s.hom ≫ _ = _ ≫ t.hom ↔ _ ≫ t.inv = s.inv ≫ _
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]

variable (hmid : ∀ a x b : C, μₗ G a x ▷ b ≫ μᵣ G (a ⊗ x) b ≫ G.map (α_ a x b).hom =
  (α_ a (G.obj x) b).hom ≫ a ◁ μᵣ G x b ≫ μₗ G a (x ⊗ b))

/-- **The object of the centre given by a bimodule endofunctor** is the official one. -/
theorem ofBilinearEndofunctor_eq : Canon.DrinfeldCenter.ofBilinearEndofunctor G hmid =
    DrinfeldCenter.ofBimoduleEndofunctor G
      fun a x b => (compatible_iff G a x b).1 (hmid a x b) := by
  refine congrArg (Sigma.mk (G.obj (𝟙_ C))) (CenterLeftDual.halfBraiding_ext fun U => ?_)
  change (μₗ G U (𝟙_ C) ≫ G.map ((ρ_ U).hom ≫ (λ_ U).inv)) ≫ δᵣ G (𝟙_ C) U =
    (μₗ G U (𝟙_ C) ≫ G.map (ρ_ U).hom) ≫ G.map (λ_ U).inv ≫ δᵣ G (𝟙_ C) U
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc]

end Published3.Links.BimoduleEndofunctor
