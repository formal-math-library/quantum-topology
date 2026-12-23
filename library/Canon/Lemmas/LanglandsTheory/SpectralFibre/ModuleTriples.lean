import Canon.LanglandsStatement.LocalSystemPoints.ModuleIdentity
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ComapAdjunct
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MonoCommas
import Canon.Lemmas.LanglandsTheory.ModuleLabels.Triples

/-!
# Triples over the identity of the module without labels

The triples of the de Rham stack of the curve over an algebra map into those over the identity of
the module without labels, and this map is the one that exists over any tuples with module output.

## Main definitions and results

* `LanglandsTheory.SpectralFibre.toModuleTriples`: the map.
* `LanglandsTheory.SpectralFibre.arrowTriplesMap_toModuleTriples`: the comparison.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction LanglandsTheory.ModuleLabels
open LanglandsTheory.SpectralFibration (Triples supportPoints)

noncomputable section

namespace LanglandsTheory.SpectralFibre

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {K M : SSet.{u + 1}}

/-- The points of the supports over the module are those of the curve. -/
theorem schemeDeRhamToSupport_points :
    (schemeDeRhamToSupport X).left ≫ supportPoints X = curvePoints X := by
  refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    (pullback.lift_snd_assoc _ _ _ _)).trans ?_
  have h : nerveMap (moduleSupportFunctor X) ≫ nerveMap (heckeSupportProperty X).ι ≫
      nerveMap (SpectralFibration.pairPointFunctor X) = 𝟙 _ :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun c => rfl)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h).trans (Category.comp_id _)))).trans rfl)

/-- The supports over the module lie over its tuples. -/
theorem schemeDeRhamToSupport_hom :
    (schemeDeRhamToSupport X).left ≫ (heckeSupport X).hom =
      (schemeDeRham X).proj ≫ moduleTuples X :=
  Over.w (schemeDeRhamToSupport X)

/-- The tuples over the module have constant operation and the given algebra. -/
theorem moduleTuples_hom :
    moduleTuples X ≫ (heckeTuples X).hom =
      lift (SSet.const (nerveEquiv.symm moduleIdentity)) (𝟙 _) :=
  pullback.lift_fst _ _ _

variable (σ : K ⟶ animatedAlgebras k)

/-- The triples of the de Rham stack over the algebras among those over the module. -/
def toModuleTriples : arrowTriples σ (schemeDeRham X).obj.hom ⟶ Triples (σ ≫ moduleTuples X) :=
  mappingFibration.alongTriples (moduleTuples X) (schemeDeRhamToSupport X) σ _ rfl

/-- They keep the points. -/
theorem toModuleTriples_point :
    toModuleTriples X σ ≫ triplePoint (σ ≫ moduleTuples X) _ =
      triplePoint σ (schemeDeRham X).obj.hom := by
  simp only [toModuleTriples, mappingFibration.alongTriples, mappingFibration.triplesAlong,
    triplePoint, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]

/-- Their arrows are images. -/
theorem toModuleTriples_arrow :
    toModuleTriples X σ ≫ tripleArrow (σ ≫ moduleTuples X) _ =
      tripleArrow σ (schemeDeRham X).obj.hom ≫
        (ihom (Δ[1] : SSet.{u + 1})).map (moduleTuples X) := by
  simp only [toModuleTriples, mappingFibration.alongTriples, mappingFibration.triplesAlong,
    tripleArrow, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd]

/-- Their ends are supports of the points of the curve. -/
theorem toModuleTriples_end :
    toModuleTriples X σ ≫ tripleEnd (σ ≫ moduleTuples X) _ =
      tripleEnd σ (schemeDeRham X).obj.hom ≫ (schemeDeRhamToSupport X).left := by
  simp only [toModuleTriples, mappingFibration.alongTriples, mappingFibration.triplesAlong,
    tripleEnd, pullback.lift_snd]

/-- The operations of the triples of the de Rham stack are constant. -/
theorem toModuleTriples_operations :
    toHomotopy (toModuleTriples X σ ≫ tripleArrow _ _) ≫ (heckeTuples X).hom ≫ fst _ _ =
      SSet.const (nerveEquiv.symm moduleIdentity) := by
  rw [toModuleTriples_arrow, toHomotopy_comp_ihom_map, Category.assoc,
    reassoc_of% (moduleTuples_hom X), lift_fst]
  exact SSet.comp_const _ _

/-- The tuples over the module without labels have module output. -/
theorem hasModuleOutput_moduleTuples : HasModuleOutput (σ ≫ moduleTuples X) :=
  (HasModuleOutput.of_const outputSlot_moduleIdentity ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ fst _ _) (moduleTuples_hom X)).trans (lift_fst _ _)))).comp σ

/-- The tuples over the module without labels keep the algebras. -/
theorem moduleTuples_comp_toAlgebras :
    (σ ≫ moduleTuples X) ≫ heckeTuples.toAlgebras X = σ :=
  (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (moduleTuples_toAlgebras X)).trans
    (Category.comp_id _))

/-- **The triples over the module without labels are those over any tuples with module output.** -/
theorem arrowTriplesMap_toModuleTriples :
    arrowTriplesMap (𝟙 K)
      ((Category.id_comp σ).trans (moduleTuples_comp_toAlgebras X σ).symm)
      (schemeDeRham X).obj.hom ≫ toModuleTriples X σ =
        toTriples (hasModuleOutput_moduleTuples X σ) := by
  let c := arrowTriplesMap (𝟙 K)
    ((Category.id_comp σ).trans (moduleTuples_comp_toAlgebras X σ).symm)
    (schemeDeRham X).obj.hom
  have hp : (c ≫ toModuleTriples X σ) ≫ triplePoint _ _ = triplePoint _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (toModuleTriples_point X σ)).trans
      ((arrowTriplesMap_point _ _ _).trans (Category.comp_id _)))
  have hc : toHomotopy ((c ≫ toModuleTriples X σ) ≫ tripleArrow _ _) =
      c ▷ Δ[1] ≫ toHomotopy (toModuleTriples X σ ≫ tripleArrow _ _) :=
    (congrArg toHomotopy (Category.assoc _ _ _)).trans (toHomotopy_comp _ _)
  refine hom_ext_of_const (hp.trans (toTriples_point _).symm) ?_
    ((toTriples_operations _).trans (congrArg (startOperations _) (toTriples_point _).symm)) ?_ ?_
  · rw [hp, hc]
    refine (Category.assoc _ _ _).trans ((congrArg (c ▷ Δ[1] ≫ ·)
      (toModuleTriples_operations X σ)).trans ((SSet.comp_const _ _).trans ?_))
    have h : (σ ≫ moduleTuples X) ≫ (heckeTuples X).hom ≫ fst _ _ =
        SSet.const (nerveEquiv.symm moduleIdentity) :=
      (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ fst _ _) (moduleTuples_hom X)).trans (lift_fst _ _)))).trans
          (SSet.comp_const _ _))
    exact Eq.symm ((congrArg (fst _ _ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (triplePoint _ _ ≫ ·) h).trans (SSet.comp_const _ _)))).trans
        (SSet.comp_const _ _))
  · rw [hc, toTriples_algebras]
    have h : toHomotopy (toModuleTriples X σ ≫ tripleArrow _ _) ≫ (heckeTuples X).hom ≫ snd _ _ =
        toHomotopy (tripleArrow σ (schemeDeRham X).obj.hom) := by
      rw [toModuleTriples_arrow, toHomotopy_comp_ihom_map, Category.assoc,
        reassoc_of% (moduleTuples_hom X), lift_snd, Category.comp_id]
    exact (Category.assoc _ _ _).trans ((congrArg (c ▷ Δ[1] ≫ ·) h).trans
      ((toHomotopy_comp _ _).symm.trans (congrArg toHomotopy (arrowTriplesMap_arrow _ _ _))))
  · refine ((Category.assoc _ _ _).trans (congrArg (c ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ supportPoints X) (toModuleTriples_end X σ)).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (schemeDeRhamToSupport_points X))))))).trans
          (Eq.trans ?_ (toTriples_end _).symm)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (arrowTriplesMap_end _ _ _))

end LanglandsTheory.SpectralFibre

end
