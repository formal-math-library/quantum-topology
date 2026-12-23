import Canon.LanglandsStatement.Hecke.Stack
import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.UnitSection.TrivialRuns

/-!
# The unit section of the Beilinson–Drinfeld Grassmannian

Over every tuple of points the trivial bundles with the root of square one are a point of the
Grassmannian with roots, functorially in the tuple: the unit section, from the prestack of tuples.
Relative determinants of runs pull back along morphisms of chains and points have base changes, so
it is functorial and lands in the prestack.

## Main definitions

* `LanglandsTheory.UnitSection.unitPoint`: the point over a tuple.
* `LanglandsTheory.UnitSection.unitPointMap`: its base changes.
* `LanglandsTheory.UnitSection.unitSection`: the section, as a map of prestacks.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  InfinityCat HopfAlgebra TensorProduct DerivedGeometry

open scoped MonObj

namespace LanglandsTheory.UnitSection

open LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsStatement.RankedDet
  LanglandsStatement.ChainPoint.Sanity

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {n : ℕ}

/-- The operation of the points of the Grassmannian. -/
abbrev wholeIdentity (n : ℕ) : FactorisationOperation.{u + 1} :=
  identity (FactorisationColour.whole n true)

/-- There is one run of steps over the identity operation, so none is split. -/
theorem not_isSplit {D₁ D₂ D₃ : RootSet (wholeIdentity.{u} n)} :
    ¬ RootSet.IsSplit D₁ D₂ D₃ := fun h => by
  obtain ⟨a, ha⟩ := D₁.nonempty
  obtain ⟨b, hb⟩ := D₂.nonempty
  exact Set.disjoint_left.1 h.disjoint ha (Subsingleton.elim (α := Fin 1) b a ▸ hb)

/-- There is one run of steps over the identity operation. -/
theorem rootSet_eq (D D' : RootSet (wholeIdentity.{u} n)) : D = D' :=
  RootSet.ext (Set.ext fun a => by
    obtain ⟨b, hb⟩ := D.nonempty
    obtain ⟨c, hc⟩ := D'.nonempty
    exact iff_of_true (Subsingleton.elim (α := Fin 1) b a ▸ hb)
      (Subsingleton.elim (α := Fin 1) c a ▸ hc))

variable {R : CommAlgCat.{u} k} (x : Fin (n + 1) → (testScheme R ⟶ X))

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- A tuple with one cluster is allowed. -/
theorem disjoint_tuple : IsClusterDisjoint X (colour (wholeIdentity.{u} n)) x :=
  fun _ _ h => absurd trivial h

variable (H) in
/-- The chain of trivial bundles over a tuple. -/
abbrev unitChain : ChainPoint.{u, u + 1} X (hopfGroup k H) :=
  trivialChain H (wholeIdentity.{u} n) x (disjoint_tuple x)

/-- The trivial chain with the root whose square has scalar one. -/
abbrev unitRooted : RootedChainPoint.{u, u + 1} k H X :=
  trivialRooted H hH (wholeIdentity.{u} n) x (disjoint_tuple x) fun _ _ _ => not_isSplit

/-- **The unit point over a tuple.** -/
def unitPoint : RootedGrassmannianPoint k H X n where
  point := unitRooted hH x
  operation_eq := rfl
  frame := lift (𝟙 _) 1
  frame_proj := lift_fst _ _

variable {S : CommAlgCat.{u} k} (g : R ⟶ S) (y : Fin (n + 1) → (testScheme S ⟶ X))
  (hy : ∀ i, y i = testHom g ≫ x i)

/-- The map of trivial chains over a map of algebras. -/
abbrev unitChainMap : ChainPoint.Hom (unitChain H x) (unitChain H y) :=
  trivialChainMap H (wholeIdentity.{u} n) x (disjoint_tuple x) (𝟙 _) g y (disjoint_tuple y)
    fun i => (hy i).trans (congrArg (fun j => testHom g ≫ x j) (labelMap_id i).symm)

/-- The morphism of unit chains with roots over a map of algebras. -/
def unitRootedMap : unitRooted hH x ⟶ unitRooted hH y :=
  trivialRootedMap hH (wholeIdentity.{u} n) x (disjoint_tuple x) (wholeIdentity.{u} n) y
    (disjoint_tuple y) (unitChainMap x g y hy) fun h a =>
    let ⟨p, _, hp⟩ := exists_runPushMap hH _ h
    ⟨p a, (hp a _).2 rfl⟩

/-- The bundle map at the start of a map of trivial chains. -/
theorem startMap_unitChainMap :
    (RootedGrassmannianPoint.startMap (A := unitPoint hH x) (B := unitPoint hH y)
      (unitRootedMap hH x g y hy)).hom =
      (trivialMap (G := hopfGroup k H) (functionsTestHom X (ChainPoint.pushDiscHom
        (unitChainMap (H := H) x g y hy) (L := Set.univ) (L' := Set.univ)
        (Set.subset_univ _)))).hom :=
  pushTorsor_trivialChainMap (k := k) (H := H) (X := X) _ _ _ _ _ _ _ _ _

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Maps of trivial bundles keep the unit section. -/
private theorem unit_trivialMap {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y' ⟶ Y) :
    CartesianMonoidalCategory.lift (𝟙 Y') 1 ≫ (trivialMap (G := hopfGroup k H) f).hom =
      f ≫ CartesianMonoidalCategory.lift (𝟙 Y) 1 := by
  change CartesianMonoidalCategory.lift (𝟙 _) 1 ≫
    CartesianMonoidalCategory.lift (fst _ _ ≫ f) (snd _ _) = _
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_one]

/-- Maps of unit chains with roots keep the trivialisation. -/
private theorem frame_unitRootedMap :
    (unitPoint hH y).frame ≫ (RootedGrassmannianPoint.startMap (A := unitPoint hH x)
      (B := unitPoint hH y) (unitRootedMap hH x g y hy)).hom =
      functionsTestHom X (ChainPoint.pushDiscHom (unitRootedMap hH x g y hy).chain (L := Set.univ)
        (L' := Set.univ) (Set.subset_univ _)) ≫ (unitPoint hH x).frame :=
  (congrArg (_ ≫ ·) (startMap_unitChainMap hH x g y hy)).trans (unit_trivialMap _)

/-- **The base change of unit points** along a map of algebras. -/
def unitPointMap : unitPoint hH x ⟶ unitPoint hH y where
  hom := unitRootedMap hH x g y hy
  operation_eq := rfl
  frame_eq := frame_unitRootedMap hH x g y hy

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The map of trivial chains over the identity is the identity. -/
private theorem unitChainMap_id (h : ∀ i, x i = testHom (𝟙 R) ≫ x i) :
    unitChainMap (H := H) x (𝟙 R) x h = 𝟙 (unitChain H x) :=
  ChainPoint.Hom.ext' rfl rfl fun _ =>
    trivialMap_comp (ChainPoint.functionsTestHom_comp _ _ _ rfl)

/-- The base change along the identity is the identity. -/
theorem unitPointMap_id (h : ∀ i, x i = testHom (𝟙 R) ≫ x i) :
    unitPointMap hH x (𝟙 R) x h = 𝟙 (unitPoint hH x) := by
  refine RootedGrassmannianPoint.Hom.ext (RootedChainPoint.Hom.ext' (unitChainMap_id x h)
    fun {D D'} h h' a => ?_)
  obtain rfl := rootSet_eq (n := n) D D'
  rfl

/-- Base changes compose. -/
theorem unitPointMap_comp {T : CommAlgCat.{u} k} (g' : S ⟶ T)
    (z : Fin (n + 1) → (testScheme T ⟶ X)) (hz : ∀ i, z i = testHom g' ≫ y i)
    (hxz : ∀ i, z i = testHom (g ≫ g') ≫ x i) :
    unitPointMap hH x (g ≫ g') z hxz =
      unitPointMap hH x g y hy ≫ unitPointMap hH y g' z hz := by
  refine RootedGrassmannianPoint.Hom.ext (RootedChainPoint.Hom.ext'
    (trivialChainMap_comp (wholeIdentity.{u} n) x _ g g' y _ z _ _ _ _) fun {D D'} h h' a => ?_)
  obtain rfl := rootSet_eq (n := n) D D'
  exact (RootedChainPoint.Hom.comp_root _ _ h' (RootSet.isComap_id_iff.2 rfl)
    (RootSet.isComap_id_iff.2 rfl) a).symm

/-- **The unit section**, from the prestack of tuples to the Grassmannian with roots. -/
def unitSection :
    (pointsStack X (ULift.{u} (Fin (n + 1)))).toBasedCategory ⥤ᵇ
      (grassmannianGerbe k H X n).toBasedCategory where
  obj e := ⟨unitPoint hH fun i => e.2 ⟨i⟩, Grassmannian.hasBaseChanges_point hH _⟩
  map f := ObjectProperty.homMk
    (unitPointMap hH _ f.1 _ fun i => (congrFun f.2 ⟨i⟩).symm)
  map_id _ := ObjectProperty.hom_ext _ (unitPointMap_id hH _ _)
  map_comp _ _ := ObjectProperty.hom_ext _
    (unitPointMap_comp hH _ _ _ _ _ _ _ _)
  w := rfl

end LanglandsTheory.UnitSection

end
