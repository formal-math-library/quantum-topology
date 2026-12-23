import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.OpenBaseChange
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LocalisationMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.SeveralFunctions

/-!
# Closed parts and smooth inverse images

Let a smooth map of quotient stacks respect two open parts. Then a map from the inverse image of a
complex gives a map of the sections with support in the complements, and a map of the restrictions
to the complements. Both are natural, and compatible with composites.

## Main definitions

* `FurtherNotions.WebsterWilliamson.fromSupport`, `FurtherNotions.WebsterWilliamson.toClosed`: the sections
  with support in a closed part, and the restriction to a closed part.
* `FurtherNotions.WebsterWilliamson.mapSupport`, `FurtherNotions.WebsterWilliamson.mapClosed`: the maps.

## Main results

* `FurtherNotions.WebsterWilliamson.eq_mapSupport`, `FurtherNotions.WebsterWilliamson.eq_mapClosed`: squares
  determine the maps.
* `FurtherNotions.WebsterWilliamson.mapSupport_comp_mapSupport`,
  `FurtherNotions.WebsterWilliamson.mapClosed_comp_mapClosed`: composites.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

section Parts

variable (U : OpenPart S)

/-- The inclusion of the sections with support in a closed part. -/
def fromSupport : closedPart F R U true ⟶ 𝟭 _ :=
  derivedMap (kernel.ι (Charts.restrictionAdjunction F R U).unit) ≫ (rightDerivedIdIso _).hom

/-- The restriction to a closed part. -/
def toClosed : 𝟭 _ ⟶ closedPart F R U false :=
  (rightDerivedIdIso _).inv ≫ derivedMap (cokernel.π (extensionByZeroAdjunction F R U).counit)

end Parts

variable {F R} {φ : Map S T} (hφ : φ.IsSmooth) {U : OpenPart S} {V : OpenPart T}

/-- The inverse image of a complex with support in a closed part. -/
theorem isZero_extension_inverseImage
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ U.1 A → φ.onPoints x ∈ V.1 A)
    (X : Plus (WeilSheaf T F R)) : IsZero ((extension F R U true).obj
      ((inverseImage hφ R).mapDerivedPlus.obj ((closedPart F R V true).obj X))) := by
  refine (isZero_extension_true_iff _).2 fun n ↦ ?_
  refine .of_iso ?_ ((restriction F R U).mapIso (((inverseImage hφ R).mapDerivedPlusHomologyIso
    n).app _))
  have h₁ := (isZero_restriction_iff_subsingleton _).1 ((isZero_extension_true_iff _).1
    ((isLocalisation_directImage (extensionByZeroAdjunction F R V)
      (Charts.restrictionAdjunction F R V)).2.2 X) n)
  exact (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ h₁ ((chartMap hφ).obj p) (h _ _ hp)

/-- The inverse image of an extension by zero. -/
theorem isZero_closedPart_inverseImage
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), φ.onPoints x ∈ V.1 A → x ∈ U.1 A)
    (X : Plus (WeilSheaf T F R)) : IsZero ((closedPart F R U false).obj
      ((inverseImage hφ R).mapDerivedPlus.obj ((extension F R V false).obj X))) := by
  let adj := extensionByZeroAdjunction F R U
  let adj' := extensionByZeroAdjunction F R V
  obtain ⟨_, _⟩ := exact_cokernel_counit adj (Charts.restrictionAdjunction F R U)
  refine (isZero_rightDerived_iff (cokernel adj.counit) _).2 fun n ↦ ?_
  obtain ⟨e⟩ := nonempty_homology_extension_iso adj' (Charts.restrictionAdjunction F R V) X n
  refine .of_iso ?_ ((cokernel adj.counit).mapIso (((inverseImage hφ R).mapDerivedPlusHomologyIso
    n).app _ ≪≫ (inverseImage hφ R).mapIso e))
  let p := (cokernel.π adj.counit).app ((inverseImage hφ R).obj ((extensionByZero F R V).obj
    ((restriction F R V).obj ((Plus.homologyFunctor _ n).obj X))))
  have : Epi p := epi_of_isColimit_cofork (isColimitCokernelApp adj.counit _)
  refine IsZero.of_epi_eq_zero p (((adj'.comp (.ofIsLeftAdjoint (inverseImage hφ R))).homEquiv _
    _).injective (IsZero.eq_of_tgt (isZero_restriction_chartImage ?_) _ _))
  have := (Charts.restrictionAdjunction F R U).leftAdjoint_preservesColimits
  have h₁ := (isZero_restriction_iff_subsingleton _).1 (kernel_cokernel_counit adj
    ((inverseImage hφ R).obj ((extensionByZero F R V).obj
      ((restriction F R V).obj ((Plus.homologyFunctor _ n).obj X)))))
  exact (isZero_restriction_iff_subsingleton _).2 fun p hp ↦ h₁ p (h _ _ hp)

section Support

variable (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), x ∈ U.1 A →
  φ.onPoints x ∈ V.1 A)

include h in
/-- The inverse image respects the sections with support in closed parts. -/
theorem respectsLocalisation_support : RespectsLocalisation (fromSupport F R V)
    ((rightDerivedIdIso _).inv ≫ derivedMap (Charts.restrictionAdjunction F R V).unit)
    (fromSupport F R U) ((rightDerivedIdIso _).inv ≫
      derivedMap (Charts.restrictionAdjunction F R U).unit) (inverseImage hφ R).mapDerivedPlus :=
  ⟨isLocalisation_directImage (extensionByZeroAdjunction F R V) _,
    isLocalisation_directImage (extensionByZeroAdjunction F R U) _,
    isZero_extension_inverseImage hφ h⟩

variable {M : Plus (WeilSheaf T F R)} {M' : Plus (WeilSheaf S F R)}
  (m : (inverseImage hφ R).mapDerivedPlus.obj M ⟶ M')

/-- The map of the sections with support in closed parts. -/
def mapSupport : (inverseImage hφ R).mapDerivedPlus.obj ((closedPart F R V true).obj M) ⟶
    (closedPart F R U true).obj M' :=
  (respectsLocalisation_support hφ h).subMap m

/-- The map of the sections with support is compatible with the inclusions. -/
@[reassoc]
theorem mapSupport_comp : mapSupport hφ h m ≫ (fromSupport F R U).app M' =
    (inverseImage hφ R).mapDerivedPlus.map ((fromSupport F R V).app M) ≫ m :=
  (respectsLocalisation_support hφ h).subMap_comp m

variable {m} in
/-- The map of the sections with support is determined by the inclusions. -/
theorem eq_mapSupport {p : (inverseImage hφ R).mapDerivedPlus.obj ((closedPart F R V true).obj M) ⟶
    (closedPart F R U true).obj M'} (hp : p ≫ (fromSupport F R U).app M' =
      (inverseImage hφ R).mapDerivedPlus.map ((fromSupport F R V).app M) ≫ m) :
    p = mapSupport hφ h m := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  exact (respectsLocalisation_support hφ h).eq_subMap hp

end Support

section Closed

variable (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), φ.onPoints x ∈ V.1 A →
  x ∈ U.1 A)

include h in
/-- The inverse image respects the restrictions to closed parts. -/
theorem respectsLocalisation_closed : RespectsLocalisation
    (derivedMap (extensionByZeroAdjunction F R V).counit ≫ (rightDerivedIdIso _).hom)
    (toClosed F R V) (derivedMap (extensionByZeroAdjunction F R U).counit ≫
      (rightDerivedIdIso _).hom) (toClosed F R U) (inverseImage hφ R).mapDerivedPlus :=
  ⟨isLocalisation_extension _ (Charts.restrictionAdjunction F R V),
    isLocalisation_extension _ (Charts.restrictionAdjunction F R U),
    isZero_closedPart_inverseImage hφ h⟩

variable {M : Plus (WeilSheaf T F R)} {M' : Plus (WeilSheaf S F R)}
  (m : (inverseImage hφ R).mapDerivedPlus.obj M ⟶ M')

include h in
/-- There is a map of the restrictions that is compatible with the projections. -/
theorem exists_mapClosed :
    ∃ p : (inverseImage hφ R).mapDerivedPlus.obj ((closedPart F R V false).obj M) ⟶
      (closedPart F R U false).obj M',
      (inverseImage hφ R).mapDerivedPlus.map ((toClosed F R V).app M) ≫ p =
        m ≫ (toClosed F R U).app M' := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U false
  exact (respectsLocalisation_closed hφ h).exists_quotientMap m

/-- The map of the restrictions to closed parts. -/
def mapClosed : (inverseImage hφ R).mapDerivedPlus.obj ((closedPart F R V false).obj M) ⟶
    (closedPart F R U false).obj M' :=
  (exists_mapClosed hφ h m).choose

/-- The map of the restrictions is compatible with the projections. -/
@[reassoc]
theorem comp_mapClosed : (inverseImage hφ R).mapDerivedPlus.map ((toClosed F R V).app M) ≫
    mapClosed hφ h m = m ≫ (toClosed F R U).app M' :=
  (exists_mapClosed hφ h m).choose_spec

variable {m} in
/-- The map of the restrictions is determined by the projections. -/
theorem eq_mapClosed {p : (inverseImage hφ R).mapDerivedPlus.obj ((closedPart F R V false).obj M) ⟶
    (closedPart F R U false).obj M'}
    (hp : (inverseImage hφ R).mapDerivedPlus.map ((toClosed F R V).app M) ≫ p =
      m ≫ (toClosed F R U).app M') : p = mapClosed hφ h m := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U false
  have h' := respectsLocalisation_closed hφ (F := F) (R := R) h
  exact (h'.eq_quotientMap hp).trans (h'.eq_quotientMap (comp_mapClosed hφ h m)).symm

end Closed

section Naturality

variable {M M₁ : Plus (WeilSheaf T F R)} {M' M₁' : Plus (WeilSheaf S F R)}
  {m : (inverseImage hφ R).mapDerivedPlus.obj M ⟶ M'}
  {m₁ : (inverseImage hφ R).mapDerivedPlus.obj M₁ ⟶ M₁'} {x : M ⟶ M₁} {x' : M' ⟶ M₁'}
  (hx : (inverseImage hφ R).mapDerivedPlus.map x ≫ m₁ = m ≫ x')

include hx

/-- The maps of the sections with support are natural. -/
theorem map_comp_mapSupport (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U.1 A → φ.onPoints x ∈ V.1 A) :
    (inverseImage hφ R).mapDerivedPlus.map ((closedPart F R V true).map x) ≫ mapSupport hφ h m₁ =
      mapSupport hφ h m ≫ (closedPart F R U true).map x' := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U true
  exact (respectsLocalisation_support hφ h).map_comp_sub hx (mapSupport_comp hφ h m)
    (mapSupport_comp hφ h m₁)

/-- The maps of the restrictions are natural. -/
theorem map_comp_mapClosed (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      φ.onPoints x ∈ V.1 A → x ∈ U.1 A) :
    (inverseImage hφ R).mapDerivedPlus.map ((closedPart F R V false).map x) ≫ mapClosed hφ h m₁ =
      mapClosed hφ h m ≫ (closedPart F R U false).map x' := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R U false
  exact (respectsLocalisation_closed hφ h).map_comp_quotient hx (comp_mapClosed hφ h m)
    (comp_mapClosed hφ h m₁)

end Naturality

section Composite

variable {Q : QuotientStack k} {θ : Map Q S} (hθ : θ.IsSmooth) {π : Map Q T} (hπ : π.IsSmooth)
  (c : (inverseImage (F := F) hφ R).mapDerivedPlus ⋙ (inverseImage hθ R).mapDerivedPlus ≅
    (inverseImage hπ R).mapDerivedPlus) {W : OpenPart Q} {M : Plus (WeilSheaf T F R)}
  {M' : Plus (WeilSheaf S F R)} {M'' : Plus (WeilSheaf Q F R)}
  {m : (inverseImage hφ R).mapDerivedPlus.obj M ⟶ M'}
  {m' : (inverseImage hθ R).mapDerivedPlus.obj M' ⟶ M''}
  {m'' : (inverseImage hπ R).mapDerivedPlus.obj M ⟶ M''}
  (hm : c.hom.app M ≫ m'' = (inverseImage hθ R).mapDerivedPlus.map m ≫ m')

include hm

/-- The composite of two maps of sections with support. -/
theorem mapSupport_comp_mapSupport (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U.1 A → φ.onPoints x ∈ V.1 A) (h' : ∀ (A : Type) [CommRing A] [Algebra k A]
      (x : Q.Points A), x ∈ W.1 A → θ.onPoints x ∈ U.1 A) (h'' : ∀ (A : Type) [CommRing A]
      [Algebra k A] (x : Q.Points A), x ∈ W.1 A → π.onPoints x ∈ V.1 A) :
    c.hom.app ((closedPart F R V true).obj M) ≫ mapSupport hπ h'' m'' =
      (inverseImage hθ R).mapDerivedPlus.map (mapSupport hφ h m) ≫ mapSupport hθ h' m' := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R W true
  exact (respectsLocalisation_support hπ h'').sub_comp_sub c hm (mapSupport_comp hφ h m)
    (mapSupport_comp hθ h' m') (mapSupport_comp hπ h'' m'')

/-- The composite of two maps of restrictions. -/
theorem mapClosed_comp_mapClosed (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      φ.onPoints x ∈ V.1 A → x ∈ U.1 A) (h' : ∀ (A : Type) [CommRing A] [Algebra k A]
      (x : Q.Points A), θ.onPoints x ∈ U.1 A → x ∈ W.1 A) (h'' : ∀ (A : Type) [CommRing A]
      [Algebra k A] (x : Q.Points A), π.onPoints x ∈ V.1 A → x ∈ W.1 A) :
    c.hom.app ((closedPart F R V false).obj M) ≫ mapClosed hπ h'' m'' =
      (inverseImage hθ R).mapDerivedPlus.map (mapClosed hφ h m) ≫ mapClosed hθ h' m' := by
  obtain ⟨_, _⟩ := exists_isTriangulated_closedPart F R W false
  exact (respectsLocalisation_closed hπ h'').quotient_comp_quotient c hm (comp_mapClosed hφ h m)
    (comp_mapClosed hθ h' m') (comp_mapClosed hπ h'' m'')

end Composite

end FurtherNotions.WebsterWilliamson
