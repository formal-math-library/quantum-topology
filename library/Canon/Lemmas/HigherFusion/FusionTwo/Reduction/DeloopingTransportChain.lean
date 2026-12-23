/-
The tensor comparison of a transported delooping.
-/
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.CategoryTheory.Bicategory.TransformationReassociate
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DeloopingTransport
import Canon.Lemmas.HigherFusion.InterchangeDelooping

/-!
# The tensor comparison of a transported delooping

Let `J` be the pseudofunctor of a monoidal homomorphism out of the delooping of `B`, and let `τ`
be an equivalence from the pseudofunctor of a functor `Φ` to the endomorphisms of the unit to
`J.comp G`. When `Φ` carries the braiding to `endSwap`, the tensor products of the images of `J`
compare through `G` by equivalences.

## Main definitions and results

* `HigherFusion.Reduction.prodTransformation`: the product of two transformations.
* `HigherFusion.Reduction.exists_delooping_tensorComparison`: the comparison.
-/

universe w v u w₁ v₁ u₁ v' u'

open CategoryTheory Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace HigherFusion.Reduction

/-- Two transformations side by side. -/
def prodTransformation {A : Type*} [Bicategory A] {A' : Type*} [Bicategory A'] {C : Type*}
    [Bicategory C] {C' : Type*} [Bicategory C'] {F F₁ : A ⥤ᵖ C} {F' F₁' : A' ⥤ᵖ C'}
    (σ : F ⟶ F₁) (σ' : F' ⟶ F₁') : F.prod F' ⟶ F₁.prod F₁' where
  app X := (σ.app X.1 ×ₘ σ'.app X.2 :
    (F.obj X.1, F'.obj X.2) ⟶ (F₁.obj X.1, F₁'.obj X.2))
  naturality f := Iso.prod (σ.naturality f.1) (σ'.naturality f.2)
  naturality_naturality η := Prod.ext (σ.naturality_naturality η.1) (σ'.naturality_naturality η.2)
  naturality_id X := Prod.ext (σ.naturality_id X.1) (σ'.naturality_id X.2)
  naturality_comp f g := Prod.ext (σ.naturality_comp f.1 g.1) (σ'.naturality_comp f.2 g.2)

variable {B : Type u'} [Category.{v'} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₁} [Bicategory.{w₁, v₁} M] {MM : MonoidalBicategory M}
  {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} (U : TensorUnit S)
  (θ : U.lApp U.unit ≅ U.rApp U.unit) (Φ : B ⥤ EndMonoidal U.unit) [Φ.Monoidal]
  (hβ : ∀ X Y : B, μ Φ X Y ≫ Φ.map (β_ X Y).hom =
    (U.endSwap θ (Φ.obj X) (Φ.obj Y)).hom ≫ μ Φ Y X)

/-- A transformation with invertible components has an inverse with invertible components. -/
theorem exists_inverse_transformation {A : Type*} [Bicategory A] {C : Type*} [Bicategory C]
    {F F' : A ⥤ᵖ C} (η : F ⟶ F') (h : ∀ a, Bicategory.IsEquivalence (η.app a)) :
    ∃ ζ : F' ⟶ F, ∀ a, Bicategory.IsEquivalence (ζ.app a) := by
  obtain ⟨ζ, ⟨e⟩, ⟨c⟩⟩ := isEquivalence_of_app η h
  exact ⟨ζ, fun a => (TensorComparison.isEquivalence_app
    (Bicategory.Equivalence.mkOfAdjointifyCounit e c) a).2⟩

include hβ in
/-- **The tensor products of the images of a delooping compare by equivalences.** -/
theorem exists_delooping_tensorComparison (J : MonoidalSingleObj B ⥤ᵖ M)
    (H : MonoidalHomomorphism (interchangeDelooping B) MM) (hJ : H.toPseudofunctor = J)
    (G : M ⥤ᵖ D) (τ : pointFunctor Φ ⟶ J.comp G)
    (hτ : ∀ x, Bicategory.IsEquivalence (τ.app x)) :
    ∃ t : (J.prod J).comp ((G.prod G).comp S.tensor) ⟶ (J.prod J).comp (MM.tensor.comp G),
      ∀ X, Bicategory.IsEquivalence (t.app X) := by
  subst hJ
  let P := H.toPseudofunctor.comp G
  let s : ((pointFunctor Φ).prod (pointFunctor Φ)).comp S.tensor ⟶
      (H.toPseudofunctor.prod H.toPseudofunctor).comp ((G.prod G).comp S.tensor) :=
    assocTarget (P := H.toPseudofunctor.prod H.toPseudofunctor) (Q := G.prod G) (T := S.tensor)
      (postWhisker (prodTransformation τ τ) S.tensor)
  have hs : ∀ X, Bicategory.IsEquivalence (s.app X) := fun X =>
    isEquivalence_map S.tensor (isEquivalence_prod (hτ X.1) (hτ X.2))
  obtain ⟨s', hs'⟩ := exists_inverse_transformation s hs
  let χ : (deloopTensor B).comp H.toPseudofunctor ⟶
      (H.toPseudofunctor.prod H.toPseudofunctor).comp MM.tensor := H.χ.inv
  refine ⟨s' ≫ pointComparison U θ Φ hβ ≫
    (assocTarget' (preWhisker (deloopTensor B) τ) ≫ assocTarget (postWhisker χ G)), fun X => ?_⟩
  exact (hs' X).comp (Bicategory.IsEquivalence.comp
    ⟨(UnitBraiding.unitEquivalence U).hom, ⟨U.rUnitIso U.unit |>.symm⟩, ⟨U.rCounitIso U.unit⟩⟩
    ((hτ _).comp (isEquivalence_map G (TensorComparison.isEquivalence_app H.χ X).2)))

end HigherFusion.Reduction

end
