import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasInvariance
import Canon.Lemmas.LanglandsStatement.Whittaker.TupleCoproducts

/-!
# Crystals on coproducts of charts as sections over the levels of tuples

When the charts of the labels of a simplex have a coproduct `b`, the dg points with a tuple map by
a trivial fibration to the dg points of the de Rham prestack of the affine scheme of `b`, so
crystals there are the sections over the tuples, compatibly with pullback; likewise for the tuples
over the dg points with a map from a point `a₀` and the coproduct of `a₀` and `b`.

## Main definitions and results

* `DerivedGeometry.Prestack.sheafSections`, with `DerivedGeometry.Prestack.sheafSections_square`;
* `DerivedGeometry.ClassicalPrestack.pointMap`, contravariant in the map;
* `DerivedGeometry.ClassicalPrestack.tuplesScheme`,
  `DerivedGeometry.ClassicalPrestack.pairTuplesScheme` and their naturality.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry
open InfinityCat InfinityCat.MarkedPair
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)

namespace DerivedGeometry

namespace Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] (hM : IsCoCartesianFibration (moduleFamilyProj k))
  {W W' : Prestack k} {L L' : SSet.{u + 1}}

/-- Sheaves on `W` as sections over a simplicial set mapping to its dg points. -/
def sheafSections (π : L ⟶ (dgPoints W : SSet.{u + 1})) {v : L ⟶ DGAlgebra k}
    (h : π ≫ dgPoints.algebra W = v) :
    (QCoh W : SSet.{u + 1}) ⟶ sectionsOver (moduleOneProj k) v :=
  (sectionsIso hM W).inv ≫ restriction (moduleOneProj k) π h

/-- Along a trivial fibration they are all the sections. -/
theorem isEquivalence_sheafSections [Quasicategory (DGAlgebra k)]
    {π : L ⟶ (dgPoints W : SSet.{u + 1})} (hπ : SSet.trivialFibrations π) {v : L ⟶ DGAlgebra k}
    (h : π ≫ dgPoints.algebra W = v) : InfinityCat.IsEquivalence (sheafSections hM π h) := by
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := quasicategory_sectionsOver hq.1 (dgPoints.algebra W)
  have := InfinityCat.quasicategory_of_iso (sectionsIso hM W)
  exact IsEquivalence.comp (InfinityCat.isEquivalence_of_isIso (sectionsIso hM W).inv)
    ((descends_iff_isEquivalence h).1 (descends_of_trivialFibration hq.1 hπ))

/-- **Pullback of sheaves is restriction of their sections.** -/
theorem sheafSections_square (f : W ⟶ W') {π : L ⟶ (dgPoints W : SSet.{u + 1})}
    {π' : L' ⟶ (dgPoints W' : SSet.{u + 1})} {v : L ⟶ DGAlgebra k} {v' : L' ⟶ DGAlgebra k}
    (h : π ≫ dgPoints.algebra W = v) (h' : π' ≫ dgPoints.algebra W' = v') (α : L ⟶ L')
    (hα : α ≫ v' = v) (hsq : π ≫ dgPointsMap f = α ≫ π') :
    underlyingPullback f ≫ sheafSections hM π h =
      sheafSections hM π' h' ≫ restriction (moduleOneProj k) α hα := by
  rw [underlyingPullback_eq_restriction hM f, sheafSections, sheafSections]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, restriction_comp]
  exact congrArg (_ ≫ ·) (restriction_congr _ _ hsq)

/-- Restriction composes with the map to the dg points. -/
theorem sheafSections_comp_restriction {π' : L' ⟶ (dgPoints W : SSet.{u + 1})}
    {v' : L' ⟶ DGAlgebra k} (h : π' ≫ dgPoints.algebra W = v') (α : L ⟶ L') {v : L ⟶ DGAlgebra k}
    (hα : α ≫ v' = v) :
    sheafSections hM π' h ≫ restriction (moduleOneProj k) α hα =
      sheafSections hM (α ≫ π') (by rw [Category.assoc, h, hα]) := by
  rw [sheafSections, sheafSections, Category.assoc, restriction_comp]

/-- The sections of a pulled back sheaf are restrictions of the sections of the sheaf. -/
theorem sheafSections_underlyingPullback (f : W ⟶ W') {π : L ⟶ (dgPoints W : SSet.{u + 1})}
    {v : L ⟶ DGAlgebra k} (h : π ≫ dgPoints.algebra W = v)
    {ρ : L ⟶ (dgPoints W' : SSet.{u + 1})} (hρ : ρ ≫ dgPoints.algebra W' = v)
    (hsq : π ≫ dgPointsMap f = ρ) (M : (QCoh W' : SSet.{u + 1}) _⦋0⦌) :
    (sheafSections hM π h).app _ ((underlyingPullback f).app _ M) =
      (sheafSections hM ρ hρ).app _ M := by
  have e : underlyingPullback f ≫ sheafSections hM π h = sheafSections hM ρ hρ := by
    rw [underlyingPullback_eq_restriction hM f, sheafSections, sheafSections]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, restriction_comp]
    exact congrArg (_ ≫ ·) (restriction_congr _ _ hsq)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app e _) M :)

end Prestack

namespace ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- The map of de Rham prestacks of affine schemes of a map of points. -/
abbrev pointMap {b c : X.obj} (m : b ⟶ c) :
    schemeDeRham (pointSpec c) ⟶ schemeDeRham (pointSpec b) :=
  schemeDeRhamPrestackMap ((algSpec (CommRingCat.of k)).map (X.p.map m).op)

/-- It is contravariant in the map. -/
theorem pointMap_comp {b c d : X.obj} (m : b ⟶ c) (t : c ⟶ d) :
    pointMap (m ≫ t) = pointMap t ≫ pointMap m := by
  have hcomp {P Q R : CommAlgCat.{u} k ⥤ Type u} (α : P ⟶ Q) (β : Q ⟶ R) :
      deRhamMap (ofFunctorMap (α ≫ β)) =
        deRhamMap (ofFunctorMap α) ≫ deRhamMap (ofFunctorMap β) := rfl
  rw [pointMap, X.p.map_comp, op_comp, Functor.map_comp, schemeDeRhamPrestackMap, Functor.map_comp]
  exact hcomp _ _

variable {Λ : Type (u + 1)} {a : Λ → X.obj} {a₀ : X.obj} {j : LabelledSimplex Λ} {b c : X.obj}
  {ι : ∀ p, a (j.label p) ⟶ b} {m₀ : a₀ ⟶ c} {m₁ : b ⟶ c}
  (hι : ∀ {y : X.obj} (f : ∀ p, a (j.label p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p)
  (hc : ∀ {y : X.obj} (f₀ : a₀ ⟶ y) (f₁ : b ⟶ y), ∃! t : c ⟶ y, m₀ ≫ t = f₀ ∧ m₁ ≫ t = f₁)

include hι in
/-- The points with a map from the coproduct are all those with a tuple. -/
theorem isIso_pointTuples : IsIso (pointTuples X a ι) :=
  have := isIso_coproductTuples X a ι hι
  ⟨(elementsOverMap (classicalPoints X) (inv (coproductTuples X a ι))).left,
    (congrArg CommaMorphism.left ((elementsOverMap_comp _ _ _).symm.trans
      ((congrArg (elementsOverMap _) (IsIso.hom_inv_id (coproductTuples X a ι))).trans
        (elementsOverMap_id _ _))) :),
    (congrArg CommaMorphism.left ((elementsOverMap_comp _ _ _).symm.trans
      ((congrArg (elementsOverMap _) (IsIso.inv_hom_id (coproductTuples X a ι))).trans
        (elementsOverMap_id _ _))) :)⟩

/-- The dg points with a tuple, as dg points of the scheme of the coproduct. -/
def tuplesScheme : (tupleSlices a (classicalPoints X)).obj (op j) ⟶
    (Prestack.dgPoints (schemeDeRham (pointSpec b)) : SSet.{u + 1}) :=
  have := isIso_pointTuples (X := X) hι
  inv (pointTuples X a ι) ≫ sliceScheme X (𝟙 (pointSpec b))

/-- On the points with a map from the coproduct it is the map to the scheme. -/
theorem pointTuples_tuplesScheme :
    pointTuples X a ι ≫ tuplesScheme hι = sliceScheme X (𝟙 (pointSpec b)) := by
  have := isIso_pointTuples (X := X) hι
  rw [tuplesScheme, IsIso.hom_inv_id_assoc]

/-- It lies over the algebras. -/
theorem tuplesScheme_algebra :
    tuplesScheme hι ≫ Prestack.dgPoints.algebra _ =
      (tupleSlicesBase a (classicalPoints X)).app (op j) ≫
        Prestack.dgPoints.algebra X.deRham := by
  have := isIso_pointTuples (X := X) hι
  refine (cancel_epi (pointTuples X a ι)).1 ?_
  rw [reassoc_of% pointTuples_tuplesScheme hι, sliceScheme_algebra]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (Over.w (elementsOverMap (classicalPoints X) (coproductTuples X a ι))))).symm

/-- It is a trivial fibration. -/
theorem trivialFibrations_tuplesScheme : SSet.trivialFibrations (tuplesScheme hι) := by
  have := isIso_pointTuples (X := X) hι
  exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _
    (MorphismProperty.of_isIso _ _) (trivialFibrations_sliceScheme X (𝟙 (pointSpec b)))

/-- The dg points with a map from `a₀` and a tuple, as dg points of the scheme of the coproduct. -/
def pairTuplesScheme : (tupleSlices a (slicePointsClassical X a₀)).obj (op j) ⟶
    (Prestack.dgPoints (schemeDeRham (pointSpec c)) : SSet.{u + 1}) :=
  have := isIso_pairTuples X a hι hc
  inv (pairTuples X a ι m₀ m₁) ≫ sliceScheme X (𝟙 (pointSpec c))

/-- On the points with a map from the coproduct it is the map to the scheme. -/
theorem pairTuples_pairTuplesScheme :
    pairTuples X a ι m₀ m₁ ≫ pairTuplesScheme hι hc = sliceScheme X (𝟙 (pointSpec c)) := by
  have := isIso_pairTuples X a hι hc
  rw [pairTuplesScheme, IsIso.hom_inv_id_assoc]

/-- It lies over the algebras. -/
theorem pairTuplesScheme_algebra :
    pairTuplesScheme hι hc ≫ Prestack.dgPoints.algebra _ =
      (tupleSlicesBase a (slicePointsClassical X a₀)).app (op j) ≫ slicePoints X a₀ ≫
        Prestack.dgPoints.algebra X.deRham := by
  have := isIso_pairTuples X a hι hc
  rw [← cancel_epi (pairTuples X a ι m₀ m₁), reassoc_of% pairTuples_pairTuplesScheme hι hc,
    sliceScheme_algebra, reassoc_of% pairTuples_base]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (sliceMap X m₀)))).symm

/-- It is a trivial fibration. -/
theorem trivialFibrations_pairTuplesScheme : SSet.trivialFibrations (pairTuplesScheme hι hc) := by
  have := isIso_pairTuples X a hι hc
  exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _
    (MorphismProperty.of_isIso _ _) (trivialFibrations_sliceScheme X (𝟙 (pointSpec c)))

/-- The two levels lie over the map of the coproducts. -/
theorem pairTuplesScheme_pointMap :
    pairTuplesScheme hι hc ≫ Prestack.dgPointsMap (pointMap m₁) =
      (sliceTuplesMap X a a₀).app (op j) ≫ tuplesScheme hι := by
  have := isIso_pairTuples X a hι hc
  rw [← cancel_epi (pairTuples X a ι m₀ m₁), reassoc_of% pairTuples_pairTuplesScheme hι hc,
    reassoc_of% pairTuples_tuples, pointTuples_tuplesScheme]
  exact (sliceMap_sliceScheme X (𝟙 (pointSpec b)) m₁ (𝟙 (pointSpec c))
    ((algSpec (CommRingCat.of k)).map (X.p.map m₁).op) (by simp)).symm

variable {Y : Over (Spec (CommRingCat.of k))}
  (e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj a₀)) ⟶ Y)

/-- On the scheme of `a₀` it is the map of the coproduct. -/
theorem pairTuplesScheme_base :
    pairTuplesScheme hι hc ≫ Prestack.dgPointsMap (schemeDeRhamPrestackMap
        ((algSpec (CommRingCat.of k)).map (X.p.map m₀).op ≫ e)) =
      (tupleSlicesBase a (slicePointsClassical X a₀)).app (op j) ≫ sliceScheme X e := by
  have := isIso_pairTuples X a hι hc
  rw [← cancel_epi (pairTuples X a ι m₀ m₁), reassoc_of% pairTuples_pairTuplesScheme hι hc,
    reassoc_of% pairTuples_base]
  exact (sliceMap_sliceScheme X e m₀ (𝟙 (pointSpec c))
    ((algSpec (CommRingCat.of k)).map (X.p.map m₀).op ≫ e) (Category.id_comp _)).symm

variable {i : LabelledSimplex Λ} {g : i ⟶ j} {bi ci : X.obj} {ιi : ∀ p, a (i.label p) ⟶ bi}
  {n₀ : a₀ ⟶ ci} {n₁ : bi ⟶ ci}
  (hιi : ∀ {y : X.obj} (f : ∀ p, a (i.label p) ⟶ y), ∃! t : bi ⟶ y, ∀ p, ιi p ≫ t = f p)
  (hci : ∀ {y : X.obj} (f₀ : a₀ ⟶ y) (f₁ : bi ⟶ y),
    ∃! t : ci ⟶ y, n₀ ≫ t = f₀ ∧ n₁ ≫ t = f₁)
  {t : bi ⟶ b} {t₀ : ci ⟶ c}
  (ht : ∀ p, ιi p ≫ t =
    eqToHom (congrArg a (g.2 p).symm) ≫ ι ((AsSmall.down.map g.1).toOrderHom p))

include ht in
/-- The tuples follow the maps of labelled simplices. -/
theorem tuplesScheme_pointMap :
    tuplesScheme hι ≫ Prestack.dgPointsMap (pointMap t) =
      (tupleSlices a (classicalPoints X)).map g.op ≫ tuplesScheme hιi := by
  have := isIso_pointTuples (X := X) hι
  refine (cancel_epi (pointTuples X a ι)).1 ?_
  have h : pointTuples X a ι ≫ (tupleSlices a (classicalPoints X)).map g.op =
      (sliceMap X t).left ≫ pointTuples X a ιi :=
    (congrArg CommaMorphism.left ((elementsOverMap_comp _ _ _).symm.trans
      ((congrArg (elementsOverMap _) (whiskerRight_coproductTuples X a g ιi ι t ht).symm).trans
        (elementsOverMap_comp _ _ _))) :)
  rw [reassoc_of% pointTuples_tuplesScheme hι, reassoc_of% h, pointTuples_tuplesScheme hιi]
  exact (sliceMap_sliceScheme X (𝟙 (pointSpec bi)) t (𝟙 (pointSpec b))
    ((algSpec (CommRingCat.of k)).map (X.p.map t).op) (by simp)).symm

variable (h₀ : n₀ ≫ t₀ = m₀) (h₁ : n₁ ≫ t₀ = t ≫ m₁)

include ht h₀ h₁ in
/-- The pairs follow the maps of labelled simplices. -/
theorem pairTuplesScheme_map :
    pairTuplesScheme hι hc ≫ Prestack.dgPointsMap (pointMap t₀) =
      (tupleSlices a (slicePointsClassical X a₀)).map g.op ≫ pairTuplesScheme hιi hci := by
  have := isIso_pairTuples X a hι hc
  rw [← cancel_epi (pairTuples X a ι m₀ m₁), reassoc_of% pairTuples_pairTuplesScheme hι hc,
    ← Category.assoc, ← sliceMap_pairTuples X a g t t₀ ht h₀ h₁, Category.assoc,
    pairTuples_pairTuplesScheme]
  exact (sliceMap_sliceScheme X (𝟙 (pointSpec ci)) t₀ (𝟙 (pointSpec c))
    ((algSpec (CommRingCat.of k)).map (X.p.map t₀).op) (by simp)).symm

end ClassicalPrestack

end DerivedGeometry

end
