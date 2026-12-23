/-
The internal hom between the factors of a product of group functors.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Representations.InternalHom
import Canon.Lemmas.Links2.GroupFunctor.SameAction
import Canon.Lemmas.Links2.Proofs.GroupFunctor.Rep
import Canon.Published2.GroupFunctor.InternalHomAdjunction

/-!
# Internal homs for a product of group functors

Let the points of the group functor `G` over a field be the pairs of points of `G₁` and `G₂`, and
let `b` be a finite-dimensional representation of `G₂`.  The proofs make the morphisms from `b` to a
representation `X` of `G` a representation of `G₁` (`FactorizationHomology.Bridge.internalHom`), as
a part of the tensor product of the dual of `b` with `X`.  This is the official internal hom, and it
has the same adjunction.

## Main definitions

* `Published2.Links.GroupFunctor.productIso`: the group functor `G` is the product of `G₁` and `G₂`.
* `Published2.Links.GroupFunctor.internalHomIso`: the internal homs agree.

## Main results

* `Published2.Links.GroupFunctor.toRep_map_internalHomAdjEquiv`: the adjunctions agree.
-/

universe u

open CategoryTheory TensorProduct MonoidalCategory CartesianMonoidalCategory Canon
open FactorizationHomology.Bridge (IsPointsProduct internalHom internalHomEquiv internalEval
  internalEval_hom internalHomAdjEquiv)

noncomputable section

namespace Published2.Links.GroupFunctor

open Published2.GroupFunctor

/-- The values at a vector, after extension of scalars, of a map to a space of linear maps. -/
theorem homEval_baseChange_one_tmul {k : Type u} [CommRing k] {A V W : Type u} [AddCommGroup A]
    [Module k A] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {N : Submodule k (V →ₗ[k] W)} {R : Type u} [CommRing R] [Algebra k R] {F : A →ₗ[k] N}
    {p : A →ₗ[k] W} {y : V} (hp : ∀ a, p a = (F a).1 y) (t : R ⊗[k] A) :
    homEval N R (F.baseChange R t) (1 ⊗ₜ y) = p.lTensor R t := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
  | tmul r a =>
    rw [LinearMap.baseChange_tmul, homEval_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      LinearMap.lTensor_tmul, hp, smul_tmul', smul_eq_mul, mul_one]

variable {k : Type u} [Field k] {G G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}} {α : G ⟶ G₁} {β : G ⟶ G₂}
  (h : IsPointsProduct α β)

/-- A group functor whose points are pairs of points of `G₁` and `G₂` is their product. -/
def productIso : G₁ ⊗ G₂ ≅ G where
  hom :=
    { app R := GrpCat.ofHom (MonoidHom.mk' (fun g : G₁.obj R × G₂.obj R => h.pair R g.1 g.2)
        fun g g' => h.ext (by simp) (by simp))
      naturality R S f := GrpCat.hom_ext <| MonoidHom.ext fun g => by
        have hα : ∀ x, α.app S (G.map f x) = G₁.map f (α.app R x) :=
          ConcreteCategory.congr_hom (α.naturality f)
        have hβ : ∀ x, β.app S (G.map f x) = G₂.map f (β.app R x) :=
          ConcreteCategory.congr_hom (β.naturality f)
        show h.pair S (G₁.map f g.1) (G₂.map f g.2) = G.map f (h.pair R g.1 g.2)
        exact h.ext (by simp [hα]) (by simp [hβ]) }
  inv := lift α β
  hom_inv_id := NatTrans.ext <| funext fun R => GrpCat.hom_ext <| MonoidHom.ext fun g =>
    Prod.ext (h.fst_pair R g.1 g.2) (h.snd_pair R g.1 g.2)
  inv_hom_id := NatTrans.ext <| funext fun R => GrpCat.hom_ext <| MonoidHom.ext fun g =>
    h.ext (h.fst_pair R (α.app R g) (β.app R g)) (h.snd_pair R (α.app R g) (β.app R g))

variable {U₁ : CommAlgCat.{u} k} {w₁ : G₁.obj U₁} (hw₁ : AlgebraicRep.IsUniversalPoint U₁ w₁)
  (X : AlgebraicRep G) (b : AlgebraicRep G₂) [Module.Finite k b.module]

/-- A representation of `G` in the sense of the proofs, as an official representation of the product
of `G₁` and `G₂`. -/
abbrev onProduct : Rep (G₁ ⊗ G₂) :=
  (Rep.restrict (productIso h).hom).obj ((toRep G).obj X)

/-- The morphisms from `b` to `X` as representations of `G₂` agree. -/
def homEquiv : (b ⟶ (AlgebraicRep.restrict h.right).obj X) ≃ₗ[k]
    ((toRep G₂).obj b ⟶ (Rep.restrict (inr G₁ G₂)).obj (onProduct h X)) where
  toFun f := (toRep G₂).map f
  invFun f := (toRepFullyFaithful G₂).preimage f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : Module.Finite k ((toRep G₂).obj b) :=
  inferInstanceAs (Module.Finite k b.module)

/-- A point of the first factor acts on morphisms by composition. -/
theorem homEval_internalHom_act (b : Rep G₂) [Module.Finite k b] (X : Rep (G₁ ⊗ G₂))
    (R : CommAlgCat.{u} k) (g : G₁.obj R) (t : R ⊗[k] homSnd b X) :
    homEval (homSnd b X) R (((Rep.internalHom b).obj X).act R g t) =
      X.act R (((inl G₁ G₂).app R).hom g) ∘ₗ homEval (homSnd b X) R t :=
  homEval_homEnd ..

/-- The vectors of the internal homs agree. -/
def internalHomLinearEquiv :
    (internalHom h X b hw₁).module ≃ₗ[k] homSnd ((toRep G₂).obj b) (onProduct h X) :=
  (internalHomEquiv h X b hw₁).trans (homEquiv h X b)

/-- **Internal homs.**  Let the points of the group functor `G` over a field be the pairs of points
of `G₁` and `G₂`, and let `G₁` have a universal point.  For every finite-dimensional representation
`b` of `G₂` and every representation `X` of `G` the representation of `G₁` on the morphisms from `b`
to `X` that the proofs construct is the official internal hom.  The isomorphism sends an element to
the morphism for which it stands. -/
def internalHomIso : (toRep G₁).obj (internalHom h X b hw₁) ≅
    (Rep.internalHom ((toRep G₂).obj b)).obj (onProduct h X) :=
  Rep.isoOfLinearEquiv (internalHomLinearEquiv h hw₁ X b) fun R g =>
    LinearMap.ext fun t => injective_homEval (homSnd ((toRep G₂).obj b) (onProduct h X)) R <|
      hom_ext_one_tmul fun y => by
        have key (t : R ⊗[k] (internalHom h X b hw₁).module) :=
          homEval_baseChange_one_tmul (F := (internalHomLinearEquiv h hw₁ X b).toLinearMap)
            (p := (internalEval h X b hw₁ y).hom) (y := y) (internalEval_hom h X b hw₁ y) t
        exact (LinearMap.congr_fun (homEval_internalHom_act _ _ R g _) _).trans
          ((congrArg (X.action R (h.left.app R g)) (key t)).trans
            (((internalEval h X b hw₁ y).comm R g t).symm.trans (key _).symm))

/-- The points of the product act on the external tensor product through both factors. -/
theorem externalProduct_act (a : Rep G₁) (b : Rep G₂) (R : CommAlgCat.{u} k)
    (g : (G₁ ⊗ G₂).obj R) :
    (((Rep.externalProduct (fst G₁ G₂) (snd G₁ G₂)).obj a).obj b).act R g =
      (((Rep.externalProduct α β).obj a).obj b).act R (h.pair R g.1 g.2) :=
  hom_ext_baseMul fun x y => by
    refine (Rep.tensorObj_act ((Rep.restrict (fst G₁ G₂)).obj a)
      ((Rep.restrict (snd G₁ G₂)).obj b) R g x y).trans (Eq.trans ?_
        (Rep.tensorObj_act ((Rep.restrict α).obj a) ((Rep.restrict β).obj b) R
          (h.pair R g.1 g.2) x y).symm)
    exact congrArg₂ (fun g₁ g₂ => baseMul (a.act R g₁ x) (b.act R g₂ y))
      (h.fst_pair R g.1 g.2).symm (h.snd_pair R g.1 g.2).symm

/-- The external tensor products for `G` and for the product of `G₁` and `G₂` agree. -/
def externalIso (a : Rep G₁) (b : Rep G₂) :
    ((Rep.externalProduct (fst G₁ G₂) (snd G₁ G₂)).obj a).obj b ≅
      (Rep.restrict (productIso h).hom).obj (((Rep.externalProduct α β).obj a).obj b) :=
  Rep.isoOfAct (V := a ⊗[k] b) _ _ (externalProduct_act h a b)

variable {X b}

/-- **The adjunction.**  A morphism `ψ` from the external tensor product of `a` and `b` to `X`
corresponds in the proofs to a morphism from `a` to the internal hom.  With the official internal
hom as target this is the morphism that corresponds to `ψ` under the official adjunction. -/
theorem toRep_map_internalHomAdjEquiv (a : AlgebraicRep G₁)
    (ψ : ((FactorizationHomology.Bridge.externalProduct α β).obj a).obj b ⟶ X) :
    (toRep G₁).map (internalHomAdjEquiv h hw₁ a ψ) ≫ (internalHomIso h hw₁ X b).hom =
      (Rep.internalHomAdjunction ((toRep G₂).obj b)).homEquiv ((toRep G₁).obj a) (onProduct h X)
        ((externalIso h ((toRep G₁).obj a) ((toRep G₂).obj b)).hom ≫
          (Rep.restrict (productIso h).hom).map ((toRep G).map ψ)) :=
  Rep.hom_ext (LinearMap.ext fun x => congrArg (homEquiv h X b)
    (FactorizationHomology.Bridge.internalHomEquiv_adjEquiv h hw₁ ψ x))

end Published2.Links.GroupFunctor

end
