/-
Convolution on the Satake category of a torus as a direct image of D-modules.
-/
import Canon.LanglandsSatake.Torus.Convolve
import Canon.Lemmas.LanglandsSatake.DiscreteImage.Derived
import Canon.Lemmas.LanglandsSatake.DiscreteImage.FiniteSupport
import Canon.Lemmas.LanglandsSatake.Torus.ExteriorDiscrete

/-!
# Convolution on the Satake category of a torus is the direct image of an external product

The rational points of `LT ×^{L⁺T} Gr_T` form a disjoint union of copies of `Spec k`, with two
projections and the convolution map to that of `Gr_T`.  The external product of two objects along
the projections, pushed forward by the direct image of D-modules along the convolution map, is
their convolution, in degree zero.

## Main definitions

* `LanglandsSatake.Torus.indexMap`: the map of disjoint unions of a map of index sets.

## Main results

* `LanglandsSatake.Torus.finite_twistedExterior`: the external product has finite support.
* `LanglandsSatake.Torus.directImageConvolveIso`: its direct image is the convolution.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency.types false

universe w w' u

open CategoryTheory AlgebraicGeometry MonoidalCategory Limits LanglandsStatement
open DerivedGeometry ClassicalLanglands

namespace LanglandsSatake.Torus

open scoped Classical

variable {k : Type u} [Field k]

/-- The map of disjoint unions of rational points given by a map of the index sets. -/
def indexMap {A B : Type u} (g : A → B) : discretePoints k A ⟶ discretePoints k B :=
  Over.homMk (Sigma.desc fun a => pointInclusion k (g a)) (Sigma.hom_ext _ _ fun a => by
    erw [Sigma.ι_desc_assoc, pointInclusion_hom, pointInclusion_hom])

/-- The map given by a map of index sets on a point. -/
theorem pointInclusion_indexMap {A B : Type u} (g : A → B) (a : A) :
    pointInclusion k a ≫ (indexMap (k := k) g).left = pointInclusion k (g a) :=
  Sigma.ι_desc _ a

variable {M : Type u} [AddCommGroup M]

/-- The twisted exterior product of two objects has finite support. -/
theorem finite_twistedExterior (A B : TorusSatakeCat k M) :
    {q | Nontrivial (twistedExterior ((stalks k M).obj A) ((stalks k M).obj B) q :
      ModuleCat.{u} k)}.Finite := by
  have hA : {y | Nontrivial ((stalks k M).obj A y : ModuleCat.{u} k)}.Finite :=
    ((familyEquivalence k M).inverse.obj A).property.2.1
  have hB : {y | Nontrivial ((stalks k M).obj B y : ModuleCat.{u} k)}.Finite :=
    ((familyEquivalence k M).inverse.obj B).property.2.1
  refine ((hA.prod hB).preimage
    (f := fun q : TwistedPoints k M => (TwistedPoints.basePoint q, TwistedPoints.fibrePoint q))
    fun q _ q' _ h => TwistedPoints.ext (congrArg Prod.fst h) (congrArg Prod.snd h)).subset
      fun q hq => ?_
  by_contra h
  refine (not_subsingleton_iff_nontrivial.2 hq) ?_
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, not_and_or,
    not_nontrivial_iff_subsingleton] at h
  rcases h with h | h <;>
    exact inferInstanceAs (Subsingleton (TensorProduct k
      ((stalks k M).obj A (TwistedPoints.basePoint q))
      ((stalks k M).obj B (TwistedPoints.fibrePoint q))))

/-- The external product as a family of fibres. -/
abbrev externalFamily (A B : TorusSatakeCat k M) : TwistedPoints k M → ModuleCat.{u} k :=
  twistedExterior ((stalks k M).obj A) ((stalks k M).obj B)

/-- The fibres of the pushforward of the external product are the products over the fibres of the
convolution map. -/
def pushforwardProductIso (A B : TorusSatakeCat k M) :
    (fibres.{u} k (TorusGrassmannianPoints k M)).obj
        ((DiscreteImage.discretePushforward.{u}
          (indexMap (k := k) TwistedPoints.convolutionMap.{u})).obj
            (ofFamily.{u} k (externalFamily.{u} A B))) ≅
      (DiscreteImage.fibreProduct.{u} TwistedPoints.convolutionMap.{u}).obj
        (externalFamily.{u} A B) :=
  (DiscreteImage.pushforwardFibreIso.{u} (indexMap (k := k) TwistedPoints.convolutionMap.{u})).app
      (ofFamily.{u} k (externalFamily.{u} A B)) ≪≫
    (DiscreteImage.fibreProduct.{u} _).mapIso
      (Pi.isoMk.{u, u, u + 1} fun q => fibreOfFamily.{u} k (externalFamily.{u} A B) q) ≪≫
    eqToIso (congrArg
      (fun g => (DiscreteImage.fibreProduct.{u} (k := k) g).obj (externalFamily.{u} A B))
      (DiscreteImage.pointMap_of_comm.{u} _
        (pointInclusion_indexMap (k := k) TwistedPoints.convolutionMap.{u})))

/-- The fibres of the pushforward of the external product are those of the convolution. -/
def pushforwardStalksIso (A B : TorusSatakeCat k M) :
    (fibres.{u} k (TorusGrassmannianPoints k M)).obj
        ((DiscreteImage.discretePushforward.{u}
          (indexMap (k := k) TwistedPoints.convolutionMap.{u})).obj
            (ofFamily.{u} k (externalFamily.{u} A B))) ≅
      (stalks k M).obj (convolve A B) :=
  pushforwardProductIso.{u} A B ≪≫
    (DiscreteImage.sumFibreProductIso.{u} TwistedPoints.convolutionMap.{u} (externalFamily.{u} A B)
      (finite_twistedExterior A B)).symm ≪≫
    (IsTorusSatakeFamily (k := k) (M := M)).ι.mapIso
      ((familyEquivalence k M).unitIso.app ⟨_, isTorusSatakeFamily_convolution.{u} A B⟩)

/-- The pushforward of the external product along the convolution map is the convolution. -/
def pushforwardConvolveIso (A B : TorusSatakeCat k M) :
    (DiscreteImage.discretePushforward.{u} (indexMap (k := k) TwistedPoints.convolutionMap.{u})).obj
        (ofFamily.{u} k (externalFamily.{u} A B)) ≅ (convolve A B).obj :=
  (fibresEquivalence k (TorusGrassmannianPoints k M)).fullyFaithfulFunctor.preimageIso
    (pushforwardStalksIso.{u} A B)

variable [CharZero k] [Smooth (discretePoints k (TwistedPoints k M)).hom]
  [Smooth (discretePoints k (TorusGrassmannianPoints k M)).hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u}
    (differentialOperatorSheaf (discretePoints k (TwistedPoints k M))))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u}
    (differentialOperatorSheaf (discretePoints k (TorusGrassmannianPoints k M))))]

/-- **The direct image of the external product along the convolution map is the convolution**, a
D-module in degree zero. -/
def directImageConvolveIso (A B : TorusSatakeCat k M) :
    (directImage.{w, w', u} (indexMap (k := k) (TwistedPoints.convolutionMap.{u} (M := M)))).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (ofFamily.{u} k (externalFamily.{u} A B))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (convolve A B).obj :=
  (DiscreteImage.directImageSingleIso
      (indexMap (k := k) (TwistedPoints.convolutionMap.{u} (M := M)))).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (pushforwardConvolveIso A B)

/-- **Convolution is the direct image of the external product**: there is a universal pairing of
the D-modules of stalks of `A` and `B` along the two projections of the twisted product, and the
direct image of its target along the convolution map is `A ⋆ B` in degree zero. -/
theorem exists_externalProduct_directImage (A B : TorusSatakeCat k M) :
    ∃ (E : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k (TwistedPoints k M))))
      (ψ : DModulePairing
        (indexMap TwistedPoints.basePoint : _ ⟶ discretePoints k (TorusGrassmannianPoints k M))
        (indexMap TwistedPoints.fibrePoint : _ ⟶ discretePoints k (TorusGrassmannianPoints k M))
        (ofFamily.{u} k ((stalks k M).obj A)) (ofFamily.{u} k ((stalks k M).obj B)) E),
      ψ.IsExternalProduct ∧
        Nonempty ((directImage.{w, w', u} (indexMap TwistedPoints.convolutionMap.{u} :
            _ ⟶ discretePoints k (TorusGrassmannianPoints k M))).obj
            ((DerivedCategory.singleFunctor _ 0).obj E) ≅
          (DerivedCategory.singleFunctor _ 0).obj (convolve A B).obj) :=
  ⟨_, LanglandsSatake.pointwisePairing _ _ (pointInclusion_indexMap _) (pointInclusion_indexMap _),
    LanglandsSatake.isExternalProduct_pointwisePairing _ _ _ _, ⟨directImageConvolveIso A B⟩⟩

end LanglandsSatake.Torus

end
