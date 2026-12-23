/-
Evaluation at a knowledgeable Frobenius object is a symmetric monoidal functor.
-/
import Canon.Lemmas.Frobenius.OpenClosed.FreeEquivalence
import Canon.Lemmas.FurtherTheorems.OpenClosed.TensorFunctor
import Canon.FurtherTheorems.OpenClosed

/-!
# Evaluation respects tensor products

Let `P = (A, C, ι, ι*)` be a knowledgeable Frobenius object of a symmetric monoidal category.
Braided functors `F` into a symmetric monoidal category `V` are evaluated at `P`, with the value
`(F A, F C, F ι, F ι*)`.  The pointwise tensor product of functors goes to the componentwise tensor
product of knowledgeable Frobenius objects, and all comparison maps are identities.

## Main definition

* `FurtherTheorems.OpenClosed.evalBraided`: evaluation at `P` is a braided functor.
-/

open CategoryTheory MonoidalCategory

attribute [local instance] FrobeniusObj.map

universe v u v' u'

noncomputable section

namespace FurtherTheorems.OpenClosed

variable {V : Type u} [Category.{v} V]

/-- An identity on either side of a morphism of `V` may change sides: the form in which the
comparison maps of the evaluation are natural. -/
theorem comp_id_eq_id_comp {x y : V} (f : x ⟶ y) : f ≫ 𝟙 y = 𝟙 x ≫ f :=
  (Category.comp_id f).trans (Category.id_comp f).symm

variable [MonoidalCategory V]

/-- The comparison maps of the evaluation fit the associators. -/
theorem eval_associativity (x y z : V) :
    𝟙 (x ⊗ y) ▷ z ≫ 𝟙 ((x ⊗ y) ⊗ z) ≫ (α_ x y z).hom =
      (α_ x y z).hom ≫ x ◁ 𝟙 (y ⊗ z) ≫ 𝟙 (x ⊗ y ⊗ z) := by
  simp

/-- The comparison maps of the evaluation fit the left unitors. -/
theorem eval_left_unitality (x : V) :
    (λ_ x).hom = 𝟙 (𝟙_ V) ▷ x ≫ 𝟙 (𝟙_ V ⊗ x) ≫ (λ_ x).hom := by
  simp

/-- The comparison maps of the evaluation fit the right unitors. -/
theorem eval_right_unitality (x : V) :
    (ρ_ x).hom = x ◁ 𝟙 (𝟙_ V) ≫ 𝟙 (x ⊗ 𝟙_ V) ≫ (ρ_ x).hom := by
  simp

variable [SymmetricCategory V] {X : Type u'} [Category.{v'} X] [MonoidalCategory X]
  [SymmetricCategory X] (P : KnowledgeableFrobenius X)

/-- The value of the unit functor at `P` is the trivial knowledgeable Frobenius object. -/
def evalUnitIso :
    𝟙_ (KnowledgeableFrobenius V) ≅ (P.evalFunctor V).obj (𝟙_ (BraidedFunctor X V)) :=
  @KnowledgeableFrobenius.isoMk _ _ _ _ (𝟙_ (KnowledgeableFrobenius V))
    ((P.evalFunctor V).obj (𝟙_ (BraidedFunctor X V))) (Iso.refl (𝟙_ V)) (Iso.refl (𝟙_ V))
    (isComonHom_tensorUnit P.A) (isComonHom_tensorUnit P.C) (isMonHom_tensorUnit P.A)
    (isMonHom_tensorUnit P.C) rfl rfl

/-- The value of a pointwise tensor product at `P` is the tensor product of the values. -/
def evalTensorIso (F G : BraidedFunctor X V) :
    (P.evalFunctor V).obj F ⊗ (P.evalFunctor V).obj G ≅ (P.evalFunctor V).obj (F ⊗ G) :=
  @KnowledgeableFrobenius.isoMk _ _ _ _ ((P.evalFunctor V).obj F ⊗ (P.evalFunctor V).obj G)
    ((P.evalFunctor V).obj (F ⊗ G)) (Iso.refl (F.obj P.A ⊗ G.obj P.A))
    (Iso.refl (F.obj P.C ⊗ G.obj P.C)) (isComonHom_tensorObj F.toFunctor G.toFunctor P.A)
    (isComonHom_tensorObj F.toFunctor G.toFunctor P.C)
    (isMonHom_tensorObj F.toFunctor G.toFunctor P.A)
    (isMonHom_tensorObj F.toFunctor G.toFunctor P.C)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

variable (V) in
/-- Evaluation at `P` is a monoidal functor. -/
def evalCoreMonoidal : (P.evalFunctor V).CoreMonoidal where
  εIso := evalUnitIso P
  μIso := evalTensorIso P
  μIso_hom_natural_left _ _ := KnowledgeableFrobenius.Hom.ext
    (comp_id_eq_id_comp _) (comp_id_eq_id_comp _)
  μIso_hom_natural_right _ _ := KnowledgeableFrobenius.Hom.ext
    (comp_id_eq_id_comp _) (comp_id_eq_id_comp _)
  associativity F G H := KnowledgeableFrobenius.Hom.ext
    (eval_associativity (F.obj P.A) (G.obj P.A) (H.obj P.A))
    (eval_associativity (F.obj P.C) (G.obj P.C) (H.obj P.C))
  left_unitality F := KnowledgeableFrobenius.Hom.ext
    (eval_left_unitality (F.obj P.A)) (eval_left_unitality (F.obj P.C))
  right_unitality F := KnowledgeableFrobenius.Hom.ext
    (eval_right_unitality (F.obj P.A)) (eval_right_unitality (F.obj P.C))

variable (V) in
/-- Evaluation at `P` is a braided functor. -/
@[instance_reducible]
def evalBraided : (P.evalFunctor V).Braided where
  toMonoidal := (evalCoreMonoidal V P).toMonoidal
  braided F G := KnowledgeableFrobenius.Hom.ext
    (comp_id_eq_id_comp (β_ (F.obj P.A) (G.obj P.A)).hom).symm
    (comp_id_eq_id_comp (β_ (F.obj P.C) (G.obj P.C)).hom).symm

end FurtherTheorems.OpenClosed

end
