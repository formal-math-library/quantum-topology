import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Multiplication

/-!
# Pairs of points of classifying prestacks

The product of two functors of groups, and the pairs of points of their classifying prestacks over
the same algebras: they are the points of the classifying prestack of the product.

## Main results

* `LanglandsSpectral.groupProd`: the pairs of elements.
* `LanglandsSpectral.isPullback_classifyingProd`: pairs of points.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry* I, 2.4.
-/

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- The pairs of elements of two functors of groups. -/
def groupProd (G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}) : CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (G₁.obj R × G₂.obj R)
  map f := GrpCat.ofHom ((G₁.map f).hom.prodMap (G₂.map f).hom)
  map_id R := by ext x <;> simp [MonoidHom.prodMap]
  map_comp f g := by ext x <;> simp [MonoidHom.prodMap]

variable {G G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The first element of a pair. -/
def groupProdFst (G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}) : groupProd G₁ G₂ ⟶ G₁ where
  app R := GrpCat.ofHom (MonoidHom.fst (G₁.obj R) (G₂.obj R))

/-- The second element of a pair. -/
def groupProdSnd (G₁ G₂ : CommAlgCat.{u} k ⥤ GrpCat.{u}) : groupProd G₁ G₂ ⟶ G₂ where
  app R := GrpCat.ofHom (MonoidHom.snd (G₁.obj R) (G₂.obj R))

/-- The pair of two homomorphisms. -/
def groupProdLift (φ : G ⟶ G₁) (ψ : G ⟶ G₂) : G ⟶ groupProd G₁ G₂ where
  app R := GrpCat.ofHom ((φ.app R).hom.prod (ψ.app R).hom)
  naturality R S f := by
    ext x
    exact Prod.ext (ConcreteCategory.congr_hom (φ.naturality f) x)
      (ConcreteCategory.congr_hom (ψ.naturality f) x)

variable (G₁ G₂) in
/-- **The pairs of points of two classifying prestacks over the same algebras are the points of
the classifying prestack of the product.** -/
theorem isPullback_classifyingProd :
    IsPullback (pointsMap (classifyingHom (groupProdSnd G₁ G₂)))
      (pointsMap (classifyingHom (groupProdFst G₁ G₂))) (classifying G₂).pointsProjection
      (classifying G₁).pointsProjection := by
  -- a retract of the pairs of points of the classifying prestack of the product
  let K := groupProd G₁ G₂
  let i₁ : G₁ ⟶ K := groupProdLift (𝟙 G₁) (groupOne G₂)
  let i₂ : G₂ ⟶ K := groupProdLift (groupOne G₁) (𝟙 G₂)
  let j : K ⟶ groupSquare K :=
    groupPair (groupProdFst G₁ G₂ ≫ i₁) (groupProdSnd G₁ G₂ ≫ i₂)
  let r : groupSquare K ⟶ K :=
    groupProdLift (groupFst K ≫ groupProdFst G₁ G₂) (groupSnd K ≫ groupProdSnd G₁ G₂)
  have hK := isPullback_classifyingPairs K
  have hjr : j ≫ r = 𝟙 K := rfl
  refine IsPullback.mk' rfl (fun T s t hs ht => ?_) fun T s t hst => ?_
  · have h : s ≫ pointsMap (classifyingHom j) = t ≫ pointsMap (classifyingHom j) :=
      hK.hom_ext (congrArg (· ≫ pointsMap (classifyingHom i₂)) hs)
        (congrArg (· ≫ pointsMap (classifyingHom i₁)) ht)
    have h' := congrArg (· ≫ pointsMap (classifyingHom r)) h
    simp only [Category.assoc] at h'
    rwa [show pointsMap (classifyingHom j) ≫ pointsMap (classifyingHom r) = 𝟙 _ from
      (show pointsMap (classifyingHom (j ≫ r)) = _ by rw [hjr]; rfl), Category.comp_id,
      Category.comp_id] at h'
  · obtain ⟨w, hw₂, hw₁⟩ := hK.exists_lift (s ≫ pointsMap (classifyingHom i₂))
      (t ≫ pointsMap (classifyingHom i₁)) hst
    exact ⟨w ≫ pointsMap (classifyingHom r),
      congrArg (· ≫ pointsMap (classifyingHom (groupProdSnd G₁ G₂))) hw₂,
      congrArg (· ≫ pointsMap (classifyingHom (groupProdFst G₁ G₂))) hw₁⟩

end LanglandsSpectral

end
