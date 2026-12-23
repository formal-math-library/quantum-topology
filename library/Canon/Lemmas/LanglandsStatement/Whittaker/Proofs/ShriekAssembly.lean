import Canon.Lemmas.CategoryTheory.FamilyCoproducts
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.InfinityCat.MarkedDescent.BaseChange
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowStable
import Canon.Lemmas.InfinityCat.Replacement.Proofs.UniversalArrow
import Canon.Lemmas.LanglandsStatement.Whittaker.ChartDescent
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.BasedFunctorSlice
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.ShriekLevels

/-!
# Shriek images along an atlas from those on smooth charts

Let smooth charts `a` reach every point of a prestack in groupoids, with smooth coproducts with
smooth points, and let `a₀` be a smooth point with scheme `Y`.  If a crystal on `Y` has universal
arrows to pullback along the maps to the coproducts of `a₀` with smooth points, kept by smooth
changes of base, its sections over the dg points with a map from `a₀` have one to restriction from
all dg points: descend along the tuples of charts, split a map of tuples into a surjection, which
has a section, and an injection, which changes the base smoothly.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_isUniversalArrow_slicePoints`;
* `DerivedGeometry.ClassicalPrestack.exists_isUniversalArrow_deRhamMap`: for pullback along any
  map of prestacks out of the points of an affine scheme.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  AlgebraicGeometry
open InfinityCat InfinityCat.MarkedPair InfinityCat.replacement
open LanglandsStatement (schemeDeRham)
open DerivedGeometry.ReductionPoint (schemePointsPrestack schemeDeRhamPrestackMap)

namespace DerivedGeometry.ClassicalPrestack

open Prestack (QCoh dgPoints underlyingPullback sheafSections)

variable {k : Type u} [Field k] [CharZero k]

/-- The points over the family of single modules descend as those over the family of modules. -/
theorem descends_moduleOne_of_moduleFamily {X : ClassicalPrestack k} {U C : SSet.{u + 1}}
    {f : U ⟶ (dgPoints X.deRham : SSet.{u + 1})} {r : C ⟶ U}
    (h : Descends (moduleFamilyProj k)
      (f ≫ baseAt (dgPoints.algebra X.deRham ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) r) :
    Descends (moduleOneProj k) (f ≫ dgPoints.algebra X.deRham) r := by
  refine Descends.of_isPullback isPullback_moduleOneProj (isCoCartesianFibration_moduleFamilyProj k)
    ?_
  have e : baseAt (dgPoints.algebra X.deRham ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      dgPoints.algebra X.deRham ≫ lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [baseAt, lift_whiskerRight, Category.id_comp, comp_lift, comp_const, Category.comp_id]
  rw [Category.assoc, ← e]
  exact h

/-- The maps of points whose maps of algebras are smooth. -/
abbrev smoothPointMaps (X : ClassicalPrestack k) : MorphismProperty X.obj :=
  fun _ _ f => (X.p.map f).hom.toRingHom.Smooth

omit [CharZero k] in
/-- They contain identities, compose and respect isomorphisms. -/
theorem isMultiplicative_smoothPointMaps (X : ClassicalPrestack k) :
    (smoothPointMaps X).IsMultiplicative ∧ (smoothPointMaps X).RespectsIso := by
  have hcomp : ∀ {x y z : X.obj} (f : x ⟶ y) (g : y ⟶ z), smoothPointMaps X f →
      smoothPointMaps X g → smoothPointMaps X (f ≫ g) := fun f g hf hg => by
    change (X.p.map (f ≫ g)).hom.toRingHom.Smooth
    rw [X.p.map_comp]
    exact RingHom.Smooth.comp hf hg
  have hiso : ∀ {x y : X.obj} (f : x ⟶ y) [IsIso f], smoothPointMaps X f := fun f _ =>
    RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso (asIso (X.p.map f))).bijective
  exact ⟨{ id_mem := fun x => hiso (𝟙 x), comp_mem := fun f g hf hg => hcomp f g hf hg },
    MorphismProperty.RespectsIso.mk _ (fun e f hf => hcomp e.hom f (hiso e.hom) hf)
      fun e f hf => hcomp f e.hom hf (hiso e.hom)⟩

variable (X : ClassicalPrestack k) {Λ : Type (u + 1)} (a : Λ → X.obj) {a₀ : X.obj}
  {Y : Over (Spec (CommRingCat.of k))}
  (e : (algSpec (CommRingCat.of k)).obj (op (X.p.obj a₀)) ⟶ Y)
  (M : (QCoh (schemeDeRham Y) : SSet.{u + 1}) _⦋0⦌)

/-- The crystal as a section over the dg points with a map from the point. -/
abbrev slicesSection :
    (sectionsOver (moduleOneProj k) (slicePoints X a₀ ≫ dgPoints.algebra X.deRham) :
      SSet.{u + 1}) _⦋0⦌ :=
  (sheafSections (isCoCartesianFibration_moduleFamilyProj k) (sliceScheme X e)
    (sliceScheme_algebra X e)).app _ M

/-- The crystal on the scheme of a point with a map from `a₀`. -/
abbrev pointCrystal {c : X.obj} (m₀ : a₀ ⟶ c) :
    (QCoh (schemeDeRham (pointSpec c)) : SSet.{u + 1}) _⦋0⦌ :=
  (underlyingPullback (schemeDeRhamPrestackMap
    ((algSpec (CommRingCat.of k)).map (X.p.map m₀).op ≫ e))).app _ M

variable {j : LabelledSimplex Λ} {b c : X.obj} {ι : ∀ p, a (j.label p) ⟶ b} {m₀ : a₀ ⟶ c}
  {m₁ : b ⟶ c}
  (hι : ∀ {y : X.obj} (f : ∀ p, a (j.label p) ⟶ y), ∃! t : b ⟶ y, ∀ p, ι p ≫ t = f p)
  (hc : ∀ {y : X.obj} (f₀ : a₀ ⟶ y) (f₁ : b ⟶ y), ∃! t : c ⟶ y, m₀ ≫ t = f₀ ∧ m₁ ≫ t = f₁)

/-- The restriction of the crystal to a level is its pullback to the coproduct. -/
theorem sheafSections_pointCrystal :
    (sheafSections (isCoCartesianFibration_moduleFamilyProj k) (pairTuplesScheme hι hc)
        (pairTuplesScheme_algebra hι hc)).app _ (pointCrystal X e M m₀) =
      (restriction (moduleOneProj k)
        ((tupleSlicesBase a (slicePointsClassical X a₀)).app (op j)) rfl).app _
          (slicesSection X e M) := by
  refine (Prestack.sheafSections_underlyingPullback (isCoCartesianFibration_moduleFamilyProj k) _
    (pairTuplesScheme_algebra hι hc)
    (ρ := (tupleSlicesBase a (slicePointsClassical X a₀)).app (op j) ≫ sliceScheme X e)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (sliceScheme_algebra X e)))
    (pairTuplesScheme_base hι hc e) M).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Prestack.sheafSections_comp_restriction
    (isCoCartesianFibration_moduleFamilyProj k) (sliceScheme_algebra X e)
    ((tupleSlicesBase a (slicePointsClassical X a₀)).app (op j)) rfl) _) M).symm

omit [CharZero k] in
/-- The levels lie over each other as the base change asks. -/
theorem sliceTuplesMap_levelBase (j : LabelledSimplex Λ) :
    (sliceTuplesMap X a a₀).app (op j) ≫
        levelBase (tupleSlicesBase a (classicalPoints X)) (dgPoints.algebra X.deRham) j =
      levelBase (tupleSlicesBase a (slicePointsClassical X a₀))
        (slicePoints X a₀ ≫ dgPoints.algebra X.deRham) j :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (tupleSlicesMap_base a (classicalPoints X) (slicePoints X a₀) _ rfl (op j))).trans
      (Category.assoc _ _ _))

variable (j) in
/-- Restriction of sections over the tuples to the tuples over the points with a map from `a₀`. -/
abbrev levelRestriction :
    (sectionsOver (moduleOneProj k)
      (levelBase (tupleSlicesBase a (classicalPoints X)) (dgPoints.algebra X.deRham) j) :
        SSet.{u + 1}) ⟶
      sectionsOver (moduleOneProj k) (levelBase (tupleSlicesBase a (slicePointsClassical X a₀))
        (slicePoints X a₀ ≫ dgPoints.algebra X.deRham) j) :=
  restriction (moduleOneProj k) ((sliceTuplesMap X a a₀).app (op j))
    (sliceTuplesMap_levelBase X a j)

variable (j) in
/-- The crystal as a section over the tuples over the points with a map from `a₀`. -/
abbrev levelSection :
    (sectionsOver (moduleOneProj k) (levelBase (tupleSlicesBase a (slicePointsClassical X a₀))
      (slicePoints X a₀ ≫ dgPoints.algebra X.deRham) j) : SSet.{u + 1}) _⦋0⦌ :=
  (restriction (moduleOneProj k) ((tupleSlicesBase a (slicePointsClassical X a₀)).app (op j))
    (rfl : _ ≫ slicePoints X a₀ ≫ dgPoints.algebra X.deRham = _)).app _ (slicesSection X e M)

/-- Restriction along a map of tuples. -/
abbrev levelChange {i j : LabelledSimplex Λ} (g : i ⟶ j) :
    (sectionsOver (moduleOneProj k)
      (levelBase (tupleSlicesBase a (classicalPoints X)) (dgPoints.algebra X.deRham) i) :
        SSet.{u + 1}) ⟶
      sectionsOver (moduleOneProj k)
        (levelBase (tupleSlicesBase a (classicalPoints X)) (dgPoints.algebra X.deRham) j) :=
  restriction (moduleOneProj k) ((tupleSlices a (classicalPoints X)).map g.op) (map_op_levelBase g)

/-- Restriction along a map of tuples over the points with a map from `a₀`. -/
abbrev levelChange₀ (a₀ : X.obj) {i j : LabelledSimplex Λ} (g : i ⟶ j) :
    (sectionsOver (moduleOneProj k) (levelBase (tupleSlicesBase a (slicePointsClassical X a₀))
      (slicePoints X a₀ ≫ dgPoints.algebra X.deRham) i) : SSet.{u + 1}) ⟶
      sectionsOver (moduleOneProj k) (levelBase (tupleSlicesBase a (slicePointsClassical X a₀))
        (slicePoints X a₀ ≫ dgPoints.algebra X.deRham) j) :=
  restriction (moduleOneProj k) ((tupleSlices a (slicePointsClassical X a₀)).map g.op)
    (map_op_levelBase g)

omit [CharZero k] in
/-- The changes of levels commute with the restrictions between them. -/
theorem levelRestriction_levelChange {i j : LabelledSimplex Λ} (g : i ⟶ j) :
    levelRestriction X a (a₀ := a₀) i ≫ levelChange₀ X a a₀ g =
      levelChange X a g ≫ levelRestriction X a j := by
  rw [levelRestriction, levelChange₀, restriction_comp, levelChange, levelRestriction,
    restriction_comp]
  exact restriction_congr _ _ ((sliceTuplesMap X a a₀).naturality g.op)

/-- The crystal on the levels is carried by the changes of levels. -/
theorem levelChange₀_levelSection {i j : LabelledSimplex Λ} (g : i ⟶ j) :
    (levelChange₀ X a a₀ g).app _ (levelSection X a e M i) = levelSection X a e M j := by
  have h : restriction (moduleOneProj k)
        ((tupleSlicesBase a (slicePointsClassical X a₀)).app (op i))
        (rfl : _ ≫ slicePoints X a₀ ≫ dgPoints.algebra X.deRham = _) ≫ levelChange₀ X a a₀ g =
      restriction (moduleOneProj k) ((tupleSlicesBase a (slicePointsClassical X a₀)).app (op j))
        rfl := by
    rw [levelChange₀, restriction_comp]
    exact restriction_congr _ _
      (((tupleSlicesBase a (slicePointsClassical X a₀)).naturality g.op).trans (Category.comp_id _))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h _) (slicesSection X e M) :)

omit [CharZero k] in
/-- The changes of levels compose. -/
theorem levelChange_comp {i l j : LabelledSimplex Λ} (g : i ⟶ l) (h : l ⟶ j) :
    levelChange X a g ≫ levelChange X a h = levelChange X a (g ≫ h) ∧
      levelChange₀ X a a₀ g ≫ levelChange₀ X a a₀ h = levelChange₀ X a a₀ (g ≫ h) := by
  rw [levelChange, levelChange, restriction_comp, levelChange₀, levelChange₀, restriction_comp]
  exact ⟨restriction_congr _ _ (((congrArg _ op_comp).trans (Functor.map_comp _ _ _)).symm),
    restriction_congr _ _ (((congrArg _ op_comp).trans (Functor.map_comp _ _ _)).symm)⟩

omit [CharZero k] in
/-- The changes along identities are identities. -/
theorem levelChange_id (l : LabelledSimplex Λ) :
    levelChange X a (𝟙 l) = 𝟙 _ ∧ levelChange₀ X a a₀ (𝟙 l) = 𝟙 _ :=
  ⟨(restriction_congr _ _ ((congrArg _ op_id).trans (CategoryTheory.Functor.map_id _ _))).trans
      (restriction_id _ _),
    (restriction_congr _ _ ((congrArg _ op_id).trans (CategoryTheory.Functor.map_id _ _))).trans
      (restriction_id _ _)⟩

include hι hc in
/-- **The universal arrow on a level**, from that on the coproduct. -/
theorem exists_isUniversalArrow_level
    (hu : ∃ (B : (QCoh (schemeDeRham (pointSpec b)) : SSet.{u + 1}) _⦋0⦌)
      (u : Edge (pointCrystal X e M m₀) ((underlyingPullback (pointMap m₁)).app _ B)),
      IsUniversalArrow (underlyingPullback (pointMap m₁)) u) :
    ∃ (x : _) (u' : Edge (levelSection X a e M j) ((levelRestriction X a j).app _ x)),
      IsUniversalArrow (levelRestriction X a (a₀ := a₀) j) u' := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun {L : SSet.{u + 1}} (v : L ⟶ DGAlgebra k) => quasicategory_sectionsOver hq.1 v
  have := fun W : Prestack k => InfinityCat.quasicategory_of_iso (Prestack.sectionsIso hM W)
  obtain ⟨B, u, hu⟩ := hu
  have hsq := Prestack.sheafSections_square hM (pointMap m₁) (pairTuplesScheme_algebra hι hc)
    (tuplesScheme_algebra hι) ((sliceTuplesMap X a a₀).app (op j))
    (sliceTuplesMap_levelBase X a j) (pairTuplesScheme_pointMap hι hc)
  have h := hu.map_square
    (Prestack.isEquivalence_sheafSections hM (trivialFibrations_tuplesScheme hι) _)
    (Prestack.isEquivalence_sheafSections hM (trivialFibrations_pairTuplesScheme hι hc) _) hsq
  exact ⟨_, (carriedEdge hsq u).ofEq (sheafSections_pointCrystal X a e M hι hc) rfl,
    h.of_endpoints_eq (sheafSections_pointCrystal X a e M hι hc) rfl _ rfl⟩

variable {i : LabelledSimplex Λ} {g : i ⟶ j} {bi ci : X.obj} {ιi : ∀ p, a (i.label p) ⟶ bi}
  {n₀ : a₀ ⟶ ci} {n₁ : bi ⟶ ci}
  (hιi : ∀ {y : X.obj} (f : ∀ p, a (i.label p) ⟶ y), ∃! t : bi ⟶ y, ∀ p, ιi p ≫ t = f p)
  (hci : ∀ {y : X.obj} (f₀ : a₀ ⟶ y) (f₁ : bi ⟶ y),
    ∃! t : ci ⟶ y, n₀ ≫ t = f₀ ∧ n₁ ≫ t = f₁)

include hι hc hιi hci in
/-- **Changes of levels keep universal arrows** when those of the coproducts do. -/
theorem keepsUniversalArrows_level_of_pointMap {t : bi ⟶ b} {t₀ : ci ⟶ c}
    (ht : ∀ p, ιi p ≫ t =
      eqToHom (congrArg a (g.2 p).symm) ≫ ι ((AsSmall.down.map g.1).toOrderHom p))
    (h₀ : n₀ ≫ t₀ = m₀) (h₁ : n₁ ≫ t₀ = t ≫ m₁)
    (hkeep : KeepsUniversalArrows (underlyingPullback (pointMap n₁))
      (underlyingPullback (pointMap m₁)) (underlyingPullback (pointMap t₀))
      (underlyingPullback (pointMap t)) (pointCrystal X e M n₀))
    (hu : ∃ (B : (QCoh (schemeDeRham (pointSpec bi)) : SSet.{u + 1}) _⦋0⦌)
      (u : Edge (pointCrystal X e M n₀) ((underlyingPullback (pointMap n₁)).app _ B)),
      IsUniversalArrow (underlyingPullback (pointMap n₁)) u) :
    KeepsUniversalArrows (levelRestriction X a i) (levelRestriction X a j)
      (levelChange₀ X a a₀ g) (levelChange X a g) (levelSection X a e M i) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun {L : SSet.{u + 1}} (v : L ⟶ DGAlgebra k) => quasicategory_sectionsOver hq.1 v
  have := fun W : Prestack k => InfinityCat.quasicategory_of_iso (Prestack.sectionsIso hM W)
  have hmodel : underlyingPullback (pointMap n₁) ≫ underlyingPullback (pointMap t₀) =
      underlyingPullback (pointMap t) ≫ underlyingPullback (pointMap m₁) := by
    rw [← Prestack.underlyingPullback_comp, ← Prestack.underlyingPullback_comp, ← pointMap_comp,
      ← pointMap_comp, h₁]
  have key := hkeep.transfer
    (Prestack.isEquivalence_sheafSections hM (trivialFibrations_tuplesScheme hιi)
      (tuplesScheme_algebra hιi))
    (Prestack.isEquivalence_sheafSections hM (trivialFibrations_pairTuplesScheme hιi hci)
      (pairTuplesScheme_algebra hιi hci))
    (Prestack.sheafSections_square hM (pointMap n₁) (pairTuplesScheme_algebra hιi hci)
      (tuplesScheme_algebra hιi) _ (sliceTuplesMap_levelBase X a i)
      (pairTuplesScheme_pointMap hιi hci))
    (Prestack.isEquivalence_sheafSections hM (trivialFibrations_tuplesScheme hι)
      (tuplesScheme_algebra hι))
    (Prestack.isEquivalence_sheafSections hM (trivialFibrations_pairTuplesScheme hι hc)
      (pairTuplesScheme_algebra hι hc))
    (Prestack.sheafSections_square hM (pointMap m₁) (pairTuplesScheme_algebra hι hc)
      (tuplesScheme_algebra hι) _ (sliceTuplesMap_levelBase X a j)
      (pairTuplesScheme_pointMap hι hc))
    hmodel (levelRestriction_levelChange X a g)
    (Prestack.sheafSections_square hM (pointMap t₀) (pairTuplesScheme_algebra hι hc)
      (pairTuplesScheme_algebra hιi hci) _ (map_op_levelBase g)
      (pairTuplesScheme_map hι hc hιi hci ht h₀ h₁)).symm
    (Prestack.sheafSections_square hM (pointMap t) (tuplesScheme_algebra hι)
      (tuplesScheme_algebra hιi) _ (map_op_levelBase g)
      (tuplesScheme_pointMap hι hιi ht)).symm
    hu
  rwa [sheafSections_pointCrystal X a e M hιi hci] at key

variable (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
    ∃ (i : Λ) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
      (X.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
  (hsmooth : ∀ i, Algebra.Smooth k (X.p.obj (a i))) (ha₀ : Algebra.Smooth k (X.p.obj a₀))
  (hpair : ∀ (i : Λ) (b : X.obj), Algebra.Smooth k (X.p.obj b) →
    ∃ (c : X.obj) (m : a i ⟶ c) (n : b ⟶ c), Algebra.Smooth k (X.p.obj c) ∧
      (X.p.map n).hom.toRingHom.Smooth ∧
      ∀ {y : X.obj} (f : a i ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
  (hshriek : ∀ {b c : X.obj} (m₀ : a₀ ⟶ c) (m₁ : b ⟶ c), Algebra.Smooth k (X.p.obj b) →
    Algebra.Smooth k (X.p.obj c) →
    (∀ {y : X.obj} (f₀ : a₀ ⟶ y) (f₁ : b ⟶ y), ∃! t : c ⟶ y, m₀ ≫ t = f₀ ∧ m₁ ≫ t = f₁) →
    ∃ (B : (QCoh (schemeDeRham (pointSpec b)) : SSet.{u + 1}) _⦋0⦌)
      (u : Edge (pointCrystal X e M m₀) ((underlyingPullback (pointMap m₁)).app _ B)),
      IsUniversalArrow (underlyingPullback (pointMap m₁)) u)
  (hbase : ∀ {b c b' c' : X.obj} (m₀ : a₀ ⟶ c) (m₁ : b ⟶ c) (m₀' : a₀ ⟶ c') (m₁' : b' ⟶ c')
    (t : b ⟶ b') (t₀ : c ⟶ c'), Algebra.Smooth k (X.p.obj b) → Algebra.Smooth k (X.p.obj c) →
    Algebra.Smooth k (X.p.obj b') → Algebra.Smooth k (X.p.obj c') →
    (∀ {y : X.obj} (f₀ : a₀ ⟶ y) (f₁ : b ⟶ y), ∃! s : c ⟶ y, m₀ ≫ s = f₀ ∧ m₁ ≫ s = f₁) →
    (∀ {y : X.obj} (f₀ : a₀ ⟶ y) (f₁ : b' ⟶ y),
      ∃! s : c' ⟶ y, m₀' ≫ s = f₀ ∧ m₁' ≫ s = f₁) →
    m₀ ≫ t₀ = m₀' → m₁ ≫ t₀ = t ≫ m₁' → (X.p.map t).hom.toRingHom.Smooth →
    KeepsUniversalArrows (underlyingPullback (pointMap m₁)) (underlyingPullback (pointMap m₁'))
      (underlyingPullback (pointMap t₀)) (underlyingPullback (pointMap t)) (pointCrystal X e M m₀))

include ha in
/-- Sections descend along the tuples of charts, also over the points with a map from `a₀`. -/
theorem descends_tuples_charts (a₀ : X.obj) :
    Descends (moduleOneProj k) (dgPoints.algebra X.deRham)
        (replacement.desc (tupleSlicesBase a (classicalPoints X))) ∧
      Descends (moduleOneProj k) (slicePoints X a₀ ≫ dgPoints.algebra X.deRham)
        (replacement.desc (tupleSlicesBase a (slicePointsClassical X a₀))) := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints X.deRham
  have hS := leftFibrations_slicePoints X a₀
  have := quasicategory_of_leftFibrations hS
  have : Quasicategory (nerveElements (classicalPoints X) (X.mapsFrom a₀)).left :=
    quasicategory_of_leftFibrations hS
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  refine ⟨descends_tupleSlices a (classicalPoints X) hq _ ?_,
    descends_tupleSlices a (slicePointsClassical X a₀) hq _
      (descends_moduleOne_of_moduleFamily (descends_reachedPoints_preimage X a ha _ hS))⟩
  have h := descends_moduleOne_of_moduleFamily (f := 𝟙 _)
    (by rw [Category.id_comp]; exact descends_reachedPoints X a ha)
  rwa [Category.id_comp] at h

include hsmooth ha₀ hpair hshriek in
/-- Every level has a universal arrow. -/
theorem exists_isUniversalArrow_levels (l : LabelledSimplex Λ) :
    ∃ (x : _) (u : Edge (levelSection X a e M l) ((levelRestriction X a l).app _ x)),
      IsUniversalArrow (levelRestriction X a (a₀ := a₀) l) u := by
  have := (isMultiplicative_smoothPointMaps X).1
  obtain ⟨b, ι, hb, hι⟩ := exists_coproduct_tuple a (fun z => Algebra.Smooth k (X.p.obj z))
    (smoothPointMaps X) hpair hsmooth l.label
  obtain ⟨c, m₀, m₁, hc', hc⟩ := exists_coproduct_adjoin a
    (fun z => Algebra.Smooth k (X.p.obj z)) (smoothPointMaps X) hpair ha₀ hι
  exact exists_isUniversalArrow_level X a e M hι hc (hshriek m₀ m₁ hb hc' hc)

include hsmooth ha₀ hpair hshriek hbase in
/-- Injective maps of tuples are smooth changes of base, and keep universal arrows. -/
theorem keepsUniversalArrows_of_injective {i j : LabelledSimplex Λ} (g : i ⟶ j)
    (hg : Function.Injective (AsSmall.down.map g.1).toOrderHom) :
    KeepsUniversalArrows (levelRestriction X a i) (levelRestriction X a j)
      (levelChange₀ X a a₀ g) (levelChange X a g) (levelSection X a e M i) := by
  let P : ObjectProperty X.obj := fun z => Algebra.Smooth k (X.p.obj z)
  let W : MorphismProperty X.obj := smoothPointMaps X
  obtain ⟨_, _⟩ : W.IsMultiplicative ∧ W.RespectsIso := isMultiplicative_smoothPointMaps X
  obtain ⟨bi, ιi, hbi, hιi⟩ := exists_coproduct_tuple a P W hpair hsmooth i.label
  obtain ⟨bj, ιj, hbj, hιj⟩ := exists_coproduct_tuple a P W hpair hsmooth j.label
  obtain ⟨ci, n₀, n₁, hci', hci⟩ := exists_coproduct_adjoin a P W hpair ha₀ hιi
  obtain ⟨cj, m₀, m₁, hcj', hcj⟩ := exists_coproduct_adjoin a P W hpair ha₀ hιj
  let φ := (AsSmall.down.map g.1).toOrderHom
  obtain ⟨t, ht, -⟩ := hιi fun p => eqToHom (congrArg a (g.2 p).symm) ≫ ιj (φ p)
  obtain ⟨t₀, ⟨h₀, h₁⟩, -⟩ := hci m₀ (t ≫ m₁)
  have hW : W t := by
    refine property_of_injective a P W hpair (l := j.label) hg hbi
      (ι' := fun p => eqToHom (congrArg a (g.2 p)) ≫ ιi p) ?_ hιj fun p => ?_
    · intro z ψ
      obtain ⟨s, hs, hs'⟩ := hιi fun p => eqToHom (congrArg a (g.2 p).symm) ≫ ψ p
      exact ⟨s, fun p => by simp [hs p], fun s' h => hs' s' fun p => by simp [← h p]⟩
    · simp [ht p, φ]
  exact keepsUniversalArrows_level_of_pointMap X a e M hιj hcj hιi hci ht h₀ h₁
    (hbase n₀ n₁ m₀ m₁ t t₀ hbi hci' hbj hcj' hci hcj h₀ h₁ hW)
    (hshriek n₀ n₁ hbi hci' hci)

include hsmooth ha₀ hpair hshriek hbase in
/-- **The universal arrows on the levels are kept by all maps of tuples.** -/
theorem keepsUniversalArrows_levels {i j : LabelledSimplex Λ} (g : i ⟶ j) :
    KeepsUniversalArrows (levelRestriction X a i) (levelRestriction X a j)
      (levelChange₀ X a a₀ g) (levelChange X a g) (levelSection X a e M i) := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun {L : SSet.{u + 1}} (v : L ⟶ DGAlgebra k) => quasicategory_sectionsOver hq.1 v
  -- a surjection followed by an injection
  let φ : AsSmall.down.obj i.obj ⟶ AsSmall.down.obj j.obj := AsSmall.down.map g.1
  let l : LabelledSimplex Λ :=
    ⟨AsSmall.up.obj (image φ), fun p => j.label ((image.ι φ).toOrderHom p)⟩
  have hfac : ∀ p, (image.ι φ).toOrderHom ((factorThruImage φ).toOrderHom p) = φ.toOrderHom p :=
    fun p => congrArg (fun f => f.toOrderHom p) (image.fac φ)
  let g₁ : i ⟶ l := ⟨AsSmall.up.map (factorThruImage φ), fun p =>
    (congrArg j.label (hfac p)).trans (g.2 p)⟩
  let g₂ : l ⟶ j := ⟨AsSmall.up.map (image.ι φ), fun _ => rfl⟩
  have hg : g = g₁ ≫ g₂ := Subtype.ext (ULift.ext _ _ (image.fac φ).symm)
  obtain ⟨s, hs, hsinj⟩ : ∃ s : l ⟶ i, s ≫ g₁ = 𝟙 l ∧
      Function.Injective (AsSmall.down.map s.1).toOrderHom := by
    have : IsSplitEpi (factorThruImage φ) := isSplitEpi_of_epi _
    let σ := section_ (factorThruImage φ)
    have hσ : ∀ p, (factorThruImage φ).toOrderHom (σ.toOrderHom p) = p :=
      fun p => congrArg (fun f => f.toOrderHom p) (IsSplitEpi.id (factorThruImage φ))
    exact ⟨⟨AsSmall.up.map σ, fun p => (g₁.2 _).symm.trans (congrArg l.label (hσ p))⟩,
      Subtype.ext (ULift.ext _ _ (IsSplitEpi.id (factorThruImage φ))),
      Function.LeftInverse.injective hσ⟩
  have hid := levelChange_comp X a (a₀ := a₀) s g₁
  rw [hs, (levelChange_id X a (a₀ := a₀) l).1, (levelChange_id X a l).2] at hid
  have h₁ := (keepsUniversalArrows_of_injective X a e M hsmooth ha₀ hpair hshriek hbase s
    hsinj).of_retraction (levelRestriction_levelChange X a g₁) (levelRestriction_levelChange X a s)
    hid.1 hid.2 (levelChange₀_levelSection X a e M s)
    (exists_isUniversalArrow_levels X a e M hsmooth ha₀ hpair hshriek l)
  have h₂ := keepsUniversalArrows_of_injective X a e M hsmooth ha₀ hpair hshriek hbase g₂
    (SimplexCategory.mono_iff_injective.1 (show Mono (image.ι φ) from inferInstance))
  rw [← levelChange₀_levelSection X a e M g₁] at h₂
  have h := h₁.comp (levelRestriction_levelChange X a g₁) h₂
  rw [(levelChange_comp X a (a₀ := a₀) g₁ g₂).1, (levelChange_comp X a g₁ g₂).2, ← hg] at h
  exact h

include ha hsmooth ha₀ hpair hshriek hbase in
/-- **Shriek images on the charts glue to one on the prestack.** -/
theorem exists_isUniversalArrow_slicePoints :
    ∃ (B : (sectionsOver (moduleOneProj k) (dgPoints.algebra X.deRham) : SSet.{u + 1}) _⦋0⦌)
      (u : Edge (slicesSection X e M)
        ((restriction (moduleOneProj k) (slicePoints X a₀) rfl).app _ B)),
      IsUniversalArrow (restriction (moduleOneProj k) (slicePoints X a₀) rfl) u := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  obtain ⟨hd, hd₀⟩ := descends_tuples_charts X a ha a₀
  exact exists_isUniversalArrow_restriction (P := tupleSlices a (classicalPoints X))
    (P₀ := tupleSlices a (slicePointsClassical X a₀)) hq (sliceTuplesMap X a a₀)
    (slicePoints X a₀) rfl
    (fun l => tupleSlicesMap_base a (classicalPoints X) (slicePoints X a₀) _ rfl l)
    (sliceTuplesMap_levelBase X a) hd hd₀ (slicesSection X e M)
    (exists_isUniversalArrow_levels X a e M hsmooth ha₀ hpair hshriek)
    fun g x u u' hu' hu =>
      (keepsUniversalArrows_levels X a e M hsmooth ha₀ hpair hshriek hbase g x u
        (u'.ofEq (levelChange₀_levelSection X a e M g).symm rfl) hu' hu).of_endpoints_eq
          (levelChange₀_levelSection X a e M g) rfl u' rfl

omit e M hsmooth ha₀ hshriek hbase in
include ha hpair in
/-- **Shriek image along a map out of an affine scheme.**  With smooth charts, a crystal on `Y`
whose shriek images exist on the charts and commute with smooth changes of base has one along
every map from the points of `Y`. -/
theorem exists_isUniversalArrow_deRhamMap (hsmooth : ∀ i, Algebra.Smooth k (X.p.obj (a i)))
    {R : CommAlgCat.{u} k} [hR : Algebra.Smooth k R]
    (e₀ : (algSpec (CommRingCat.of k)).obj (op R) ⟶ Y) [IsIso e₀]
    (h : (schemePointsPrestack Y).toBasedCategory ⥤ᵇ X.toBasedCategory)
    (M : (QCoh (schemeDeRham Y) : SSet.{u + 1}) _⦋0⦌)
    (hshriek : ∀ {b c : X.obj} (m₀ : h.toFunctor.obj ⟨R, e₀⟩ ⟶ c) (m₁ : b ⟶ c),
      Algebra.Smooth k (X.p.obj b) → Algebra.Smooth k (X.p.obj c) →
      (∀ {y : X.obj} (f₀ : h.toFunctor.obj ⟨R, e₀⟩ ⟶ y) (f₁ : b ⟶ y),
        ∃! t : c ⟶ y, m₀ ≫ t = f₀ ∧ m₁ ≫ t = f₁) →
      ∃ (B : (QCoh (schemeDeRham (pointSpec b)) : SSet.{u + 1}) _⦋0⦌)
        (u : Edge (pointCrystal X (tautologicalSpec X e₀ h) M m₀)
          ((underlyingPullback (pointMap m₁)).app _ B)),
        IsUniversalArrow (underlyingPullback (pointMap m₁)) u)
    (hbase : ∀ {b c b' c' : X.obj} (m₀ : h.toFunctor.obj ⟨R, e₀⟩ ⟶ c) (m₁ : b ⟶ c)
      (m₀' : h.toFunctor.obj ⟨R, e₀⟩ ⟶ c') (m₁' : b' ⟶ c')
      (t : b ⟶ b') (t₀ : c ⟶ c'), Algebra.Smooth k (X.p.obj b) → Algebra.Smooth k (X.p.obj c) →
      Algebra.Smooth k (X.p.obj b') → Algebra.Smooth k (X.p.obj c') →
      (∀ {y : X.obj} (f₀ : h.toFunctor.obj ⟨R, e₀⟩ ⟶ y) (f₁ : b ⟶ y),
        ∃! s : c ⟶ y, m₀ ≫ s = f₀ ∧ m₁ ≫ s = f₁) →
      (∀ {y : X.obj} (f₀ : h.toFunctor.obj ⟨R, e₀⟩ ⟶ y) (f₁ : b' ⟶ y),
        ∃! s : c' ⟶ y, m₀' ≫ s = f₀ ∧ m₁' ≫ s = f₁) →
      m₀ ≫ t₀ = m₀' → m₁ ≫ t₀ = t ≫ m₁' → (X.p.map t).hom.toRingHom.Smooth →
      KeepsUniversalArrows (underlyingPullback (pointMap m₁)) (underlyingPullback (pointMap m₁'))
        (underlyingPullback (pointMap t₀)) (underlyingPullback (pointMap t))
        (pointCrystal X (tautologicalSpec X e₀ h) M m₀)) :
    ∃ (B : (QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
      (u : Edge M ((underlyingPullback (deRhamMap h)).app _ B)),
      IsUniversalArrow (underlyingPullback (deRhamMap h)) u := by
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) := hM.of_isPullback isPullback_moduleOneProj
  have := fun {L : SSet.{u + 1}} (v : L ⟶ DGAlgebra k) => quasicategory_sectionsOver hq.1 v
  have := fun W : Prestack k => InfinityCat.quasicategory_of_iso (Prestack.sectionsIso hM W)
  have ha₀ : Algebra.Smooth k (X.p.obj (h.toFunctor.obj ⟨R, e₀⟩)) := by
    have hobj : X.p.obj (h.toFunctor.obj ⟨R, e₀⟩) = R := Functor.congr_obj h.w ⟨R, e₀⟩
    rw [hobj]
    exact hR
  obtain ⟨B, u, hu⟩ := exists_isUniversalArrow_slicePoints X a (tautologicalSpec X e₀ h) M ha
    hsmooth ha₀ hpair hshriek hbase
  obtain ⟨σ, hσ, hσs⟩ := exists_dgPointsMap_factor X e₀ h
  let a₀ := h.toFunctor.obj ⟨R, e₀⟩
  let v₀ := slicePoints X a₀ ≫ dgPoints.algebra X.deRham
  have hv : σ ≫ v₀ = dgPoints.algebra (schemeDeRham Y) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hσ).trans
      (Prestack.dgPointsMap_algebra (deRhamMap h)))
  have hd : Descends (moduleOneProj k) v₀ σ := by
    rw [← show sliceScheme X (tautologicalSpec X e₀ h) ≫ dgPoints.algebra _ = v₀ from
      sliceScheme_algebra X (tautologicalSpec X e₀ h)]
    exact (descends_of_trivialFibration hq.1
      (trivialFibrations_sliceScheme X (tautologicalSpec X e₀ h))).of_comp_left
        (by rw [hσs]; exact descends_id hq.1 _)
  let E₀ := restriction (moduleOneProj k) σ hv ≫ (Prestack.sectionsIso hM (schemeDeRham Y)).hom
  have hE₀ : InfinityCat.IsEquivalence E₀ := IsEquivalence.comp
    ((descends_iff_isEquivalence hv).1 hd) (InfinityCat.isEquivalence_of_isIso _)
  have hsq : restriction (moduleOneProj k) (slicePoints X a₀) rfl ≫ E₀ =
      (Prestack.sectionsIso hM X.deRham).hom ≫ underlyingPullback (deRhamMap h) := by
    refine Eq.trans ?_ (Prestack.sectionsIso_hom_comp_underlyingPullback hM (deRhamMap h)).symm
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((restriction_comp _ _).trans (restriction_congr _ _ hσ)))
  have hsrc : E₀.app _ (slicesSection X (tautologicalSpec X e₀ h) M) = M := by
    have e : sheafSections hM (sliceScheme X (tautologicalSpec X e₀ h))
        (sliceScheme_algebra X (tautologicalSpec X e₀ h)) ≫ E₀ = 𝟙 _ :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((Prestack.sheafSections_comp_restriction hM
          (sliceScheme_algebra X (tautologicalSpec X e₀ h)) σ hv).trans
            ((congrArg ((Prestack.sectionsIso hM (schemeDeRham Y)).inv ≫ ·)
              ((restriction_congr _ (Category.id_comp _) hσs).trans (restriction_id _ _))).trans
                (Category.comp_id _)))).trans (Iso.inv_hom_id _))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app e _) M :)
  exact ⟨_, (carriedEdge hsq u).ofEq hsrc rfl,
    (hu.map_square (InfinityCat.isEquivalence_of_isIso _) hE₀ hsq).of_endpoints_eq hsrc rfl _ rfl⟩

end DerivedGeometry.ClassicalPrestack

end
