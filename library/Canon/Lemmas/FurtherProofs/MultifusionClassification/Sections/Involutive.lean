import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Slice
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Categories with an involution of the identity functor

## Main definitions

* `InvolutiveCat`: small categories with an involution of the identity functor.
* `functorSpace θ`: the nerves of the categories of equivariant functors to a category with an
  involution `θ`.
-/

universe v w p

open CategoryTheory Simplicial Opposite HigherFusion

namespace FurtherProofs.MultifusionClassification

/-- A small category with an involution of the identity functor. -/
structure InvolutiveCat where
  /-- The category. -/
  carrier : Type p
  [category : SmallCategory carrier]
  /-- The involution. -/
  involution : IdInvolution carrier

namespace InvolutiveCat

instance (C : InvolutiveCat.{p}) : SmallCategory C.carrier := C.category

/-- The morphisms are the equivariant functors. -/
instance : Category InvolutiveCat.{p} where
  Hom C D := {F : C.carrier ⥤ D.carrier //
    ∀ x, F.map (C.involution.app x) = D.involution.app (F.obj x)}
  id C := ⟨𝟭 _, fun _ => rfl⟩
  comp F G := ⟨F.1 ⋙ G.1, fun x => (congrArg G.1.map (F.2 x)).trans (G.2 _)⟩

end InvolutiveCat

variable {V : Type w} [Category.{v} V] (θ : IdInvolution V)

/-- The nerves of the categories of equivariant functors to a category with an involution. -/
noncomputable def functorSpace : InvolutiveCat.{p}ᵒᵖ ⥤ SSet.{max p w v} where
  obj C := nerve (EquivariantFunctor C.unop.involution θ)
  map F := nerveMap (EquivariantFunctor.restrict F.unop.1 θ F.unop.2)

/-- The trivial involution. -/
def trivialInvolution (C : Type w) [Category.{v} C] : IdInvolution C where
  app X := 𝟙 X
  naturality f := (Category.comp_id f).trans (Category.id_comp f).symm
  square X := Category.comp_id (𝟙 X)

end FurtherProofs.MultifusionClassification
