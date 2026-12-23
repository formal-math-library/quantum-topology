import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SupportPairs

/-!
# Smooth inverse images and restrictions to two closed parts

The restriction of a complex to the intersection of two closed parts maps to the restriction to one
after the other. A smooth inverse image respects this map, and its composites with maps from
restrictions to closed parts.

## Main results

* `FurtherNotions.WebsterWilliamson.IsUnion.map_closedPair`: the inverse image of the map.
* `FurtherNotions.WebsterWilliamson.IsUnion.closedPair_comp_eq_of_inverseImage`: the composites.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson.IsUnion

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The projection to the intersection of two closed parts, followed by two maps. -/
theorem toClosed_comp_map_comp {V₀ V V' : OpenPart S} (h : IsUnion V₀ V V')
    {M M₁ M₂ : Plus (WeilSheaf S F R)} (x' : (closedPart F R V' false).obj M ⟶ M₁)
    (x : (closedPart F R V false).obj M₁ ⟶ M₂) :
    (toClosed F R V₀).app M ≫ h.closedPair F R M ≫ (closedPart F R V false).map x' ≫ x =
      ((toClosed F R V').app M ≫ x') ≫ (toClosed F R V).app M₁ ≫ x := by
  have h₁ := (toClosed F R V).naturality_assoc x' x
  refine (toClosed_comp_closedPair_assoc ..).trans ?_
  rw [toClosedPair, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) h₁.symm

variable {φ : Map S T} (hφ : φ.IsSmooth) {V₀ V V' : OpenPart T} {U₀ U U' : OpenPart S}
  (h : IsUnion V₀ V V') (h' : IsUnion U₀ U U')
  (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), φ.onPoints x ∈ V.1 A → x ∈ U.1 A)
  (hV' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
    φ.onPoints x ∈ V'.1 A → x ∈ U'.1 A)
  (hV₀ : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
    x ∈ U₀.1 A ↔ φ.onPoints x ∈ V₀.1 A)

/-- The inverse image of the map to the restriction to two closed parts. -/
@[reassoc]
theorem map_closedPair {M : Plus (WeilSheaf T F R)} {N : Plus (WeilSheaf S F R)}
    (m : (inverseImage hφ R).mapDerivedPlus.obj M ⟶ N) [IsIso m] :
    (inverseImage hφ R).mapDerivedPlus.map (h.closedPair F R M) ≫
        mapClosed hφ hV (mapClosed hφ hV' m) =
      mapClosed hφ (fun A _ _ x ↦ (hV₀ A x).2) m ≫ h'.closedPair F R N := by
  have := isIso_mapClosed hφ hV₀ m
  rw [← IsIso.inv_comp_eq]
  refine hom_ext_toClosed (h'.isZero_closedPart_closedPart N) ((cancel_epi m).1 ?_)
  rw [← comp_mapClosed_assoc hφ (fun A _ _ x ↦ (hV₀ A x).2) m, IsIso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc, toClosed_comp_closedPair, toClosed_comp_closedPair, toClosedPair,
    toClosedPair, Functor.map_comp, Category.assoc, comp_mapClosed, comp_mapClosed_assoc]

/-- The inverse image of a composite of two maps from restrictions to closed parts. -/
theorem closedPair_comp_eq_of_inverseImage {M M₁ M₂ : Plus (WeilSheaf T F R)}
    {N N₁ N₂ : Plus (WeilSheaf S F R)} (m : (inverseImage hφ R).mapDerivedPlus.obj M ⟶ N) [IsIso m]
    {m₁ : (inverseImage hφ R).mapDerivedPlus.obj M₁ ⟶ N₁}
    {m₂ : (inverseImage hφ R).mapDerivedPlus.obj M₂ ⟶ N₂}
    {x' : (closedPart F R V' false).obj M ⟶ M₁} {z' : (closedPart F R U' false).obj N ⟶ N₁}
    (hx' : (inverseImage hφ R).mapDerivedPlus.map x' ≫ m₁ = mapClosed hφ hV' m ≫ z')
    {x : (closedPart F R V false).obj M₁ ⟶ M₂} {z : (closedPart F R U false).obj N₁ ⟶ N₂}
    (hx : (inverseImage hφ R).mapDerivedPlus.map x ≫ m₂ = mapClosed hφ hV m₁ ≫ z)
    {y : (closedPart F R V₀ false).obj M ⟶ M₂} {u : (closedPart F R U₀ false).obj N ⟶ N₂}
    (hy : (inverseImage hφ R).mapDerivedPlus.map y ≫ m₂ =
      mapClosed hφ (fun A _ _ x ↦ (hV₀ A x).2) m ≫ u)
    (hxy : h.closedPair F R M ≫ (closedPart F R V false).map x' ≫ x = y) :
    h'.closedPair F R N ≫ (closedPart F R U false).map z' ≫ z = u := by
  have := isIso_mapClosed hφ hV₀ m
  refine (cancel_epi (mapClosed hφ (fun A _ _ x ↦ (hV₀ A x).2) m)).1 (Eq.trans ?_ hy)
  have h₁ := map_comp_mapClosed hφ hx' hV
  rw [← hxy, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hx, reassoc_of% h₁]
  exact (map_closedPair_assoc hφ h h' hV hV' hV₀ m _).symm

end FurtherNotions.WebsterWilliamson.IsUnion
