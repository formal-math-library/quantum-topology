import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Comparison
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibres
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LabelledChains
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkEdges
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkedBundles
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Product
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.RegionFibres
import Canon.Lemmas.HigherFusion.Ribbon.Links.ConstructiblePart
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar

/-!
# Bundles with regions as fibres are all bundles with such fibres

A constructible bundle over the simplex whose fibres over the vertices are isomorphic to given
regions of `ℝ³` is isomorphic to a bundle with these regions as fibres.  So the simplicial spaces of
both are weakly equivalent in every degree.  Here the link maps of all bundles are constructible
bundles themselves.

## Main definitions

* `HigherFusion.Region.cleanToLinked hV`: the map from the bundles with regions as fibres.

## Main results

* `HigherFusion.Region.isWeakEquivalence_cleanToLinked`
-/

open CategoryTheory HigherCat Opposite Set CobordismProgram.Bisimplicial

noncomputable section

namespace HigherFusion.Region

open ConstructibleBundle
open ParameterSpace (simplex)
open SatakeTheory.AnimatedEquivalence (isWeakEquivalence_diag_map_of_flip)

variable {O : SSet.{0}} {V : O ⟶ regions} {n : ℕ} {L : SimplexCategoryᵒᵖ}

/-- For fixed parameters the chains of isomorphisms of the bundles with a property are those of a
full subcategory. -/
def fullBundlesIso (p : StableProperty) (N L : SimplexCategoryᵒᵖ) :
    ((fullBundles p).obj N).flip.obj L ≅ isoChains (ObjectProperty.FullSubcategory
      (p.holds : ConstructibleBundle (simplex L.unop.len) N.unop.len → Prop)) :=
  NatIso.ofComponents (fun A => (((chainEquiv _ A.unop.len N.unop.len).subtypeEquiv
    fun _ => Iff.rfl).trans (IsoChain.fullEquiv _ A.unop.len)).toIso) fun _ => rfl

variable (hV : ∀ L (l : O.obj L), IsBoundedManifold (V.app L l : Region (simplex L.unop.len)))

namespace LabelledBundle

variable (n L) in
/-- The bundles with given fibres whose link maps are fibre bundles over the walls. -/
abbrev isConstructible :
    ObjectProperty (InducedCategory _ (toConstructible (V := V) (n := n) (L := L) hV)) :=
  fun b => (bundle b).IsConstructible

/-- The link maps of the constructible bundles that they give are constructible bundles. -/
theorem withFibres (b : LabelledBundle V n L) (h : b.bundle.IsConstructible) :
    (linkedBundles.withFibres V).holds (b.toConstructible hV) :=
  ⟨(b.bundle.hasConstructibleLinks_iff _).2 h,
    hasFibres_toConstructible _ b.fibre (b.isBoundedManifold hV)⟩

variable (n L) in
/-- The bundles with given fibres as constructible bundles whose fibres are isomorphic to these. -/
abbrev toLinked : (isConstructible n L hV).FullSubcategory ⥤ ObjectProperty.FullSubcategory
    ((linkedBundles.withFibres V).holds : ConstructibleBundle (simplex L.unop.len) n → Prop) :=
  ObjectProperty.lift _ ((isConstructible n L hV).ι ⋙ inducedFunctor _) fun b =>
    b.obj.withFibres hV b.property

/-- Every constructible bundle whose fibres are isomorphic to given regions is isomorphic to a
bundle with these fibres. -/
instance : (toLinked n L hV).IsEquivalence where
  essSurj := ⟨fun Y => by
    choose l e using Y.property.2.exists_iso fun L l => (hV L l).isManifold
    obtain ⟨b, hb, ⟨Φ⟩⟩ := Y.obj.exists_simplexBundle_of_product (fun j => hV L (l j))
      (fun j => (Y.obj.unzip j).exists_iso_product (Y.obj.isManifold j) (Y.obj.isFibreBundle j)) e
    exact ⟨⟨⟨l, b, congrFun hb⟩, (b.hasConstructibleLinks_iff _).1 (Y.property.1.of_iso Φ)⟩,
      ⟨ObjectProperty.isoMk _ Φ.symm⟩⟩⟩

end LabelledBundle

/-- For fixed parameters the chains of isomorphisms of the bundles with given fibres are those of a
category. -/
def cleanBundlesIso (N L : SimplexCategoryᵒᵖ) : ((cleanBundles V).obj N).flip.obj L ≅
    isoChains (LabelledBundle.isConstructible N.unop.len L hV).FullSubcategory :=
  NatIso.ofComponents (fun A => (((labelledChainEquiv hV A.unop.len N.unop.len L).subtypeEquiv
    fun _ => Iff.rfl).trans (IsoChain.fullEquiv (LabelledBundle.isConstructible _ L hV)
      A.unop.len)).toIso) fun _ => rfl

/-- The bundles with given fibres whose link maps are fibre bundles over the walls, as constructible
bundles whose link maps are such. -/
def cleanToLinked : cleanBundles V ⟶ fullBundles (linkedBundles.withFibres V) :=
  fullBundlesLift (cleanBundlesι V ≫ toConstructibleBundles V hV) fun _ _ _ c d =>
    LabelledBundle.withFibres hV ⟨LabelledChain.label c.1 d, (LabelledChain.chain c.1).bundle d,
      LabelledChain.fibre c.1 d⟩ (c.2 d)

/-- **The bundles with given fibres are, up to weak equivalence, all constructible bundles whose
fibres are isomorphic to these**, if the link maps are constructible bundles. -/
theorem isWeakEquivalence_cleanToLinked (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((Functor.whiskerRight (cleanToLinked hV) diag).app N) :=
  isWeakEquivalence_diag_map_of_flip _ fun L =>
    .of_comp_right
      (isWeakEquivalence_of_isIso (fullBundlesIso (linkedBundles.withFibres V) N L).hom)
        ((isWeakEquivalence_of_isIso (cleanBundlesIso hV N L).hom).comp
          (isWeakEquivalence_isoChainsMap (LabelledBundle.toLinked N.unop.len L hV)))

end HigherFusion.Region

end
