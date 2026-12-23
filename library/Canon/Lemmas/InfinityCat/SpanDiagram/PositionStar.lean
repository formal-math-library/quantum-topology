import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.SpanDiagram.EntryPoints
import Canon.Lemmas.InfinityCat.SpanDiagram.Partition

/-!
# The projections of an inert map to the positions

The projections of the inert pointed maps out of the positions to these positions form a star
over the base of a family.  At each point they are an inert partition, so coCartesian sections
along the inert points extend stably from the leaves of this star.

## Main definitions and results

* `InfinityCat.PointedTuple.starBase X`.
* `InfinityCat.IsCoCartesianFamily.isStablyExtendable_starBase`.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits

noncomputable section

namespace InfinityCat

namespace PointedTuple

variable {B : SSet.{w}} {n : ℕ}

/-- The projections of an inert map to the levels of the positions, as one diagram. -/
def positionSpan (n : ℕ) :
    WidePushoutShape (ULift.{w} (Fin n)) ⥤ InertPattern.{w} n ⥤ FinPtd.{w} :=
  WidePushoutShape.wideSpan (ObjectProperty.ι _ ⋙ Under.forget (FinPtd.of.{w} n))
    (fun i => level i.down ⋙ levelPositions) fun i => projection i.down

/-- The diagram of the projections, in both variables. -/
def positionPairing (n : ℕ) :
    InertPattern.{w} n × WidePushoutShape (ULift.{w} (Fin n)) ⥤ FinPtd.{w} :=
  Functor.uncurry.obj (positionSpan n).flip

/-- The pointed sets of the projections along a chain of inert maps and a simplex of the star. -/
def pairingMap (n : ℕ) : nerve (InertPattern.{w} n) ⊗ Star.{w} n ⟶ NFin.{w} where
  app d := ↾fun σ =>
    ((σ.1 : ComposableArrows _ d.unop.len).prod' (σ.2 : ComposableArrows _ d.unop.len)) ⋙
      positionPairing n
  naturality _ _ _ := rfl

/-- The star of the projections of an inert map. -/
def projectionStar (c : InertPattern.{w} n) : Star.{w} n ⟶ NFin.{w} where
  app _ := ↾fun x => (x : ComposableArrows _ _) ⋙ (positionSpan n).flip.obj c
  naturality _ _ _ := rfl

/-- A ray of the star of an inert map is its projection. -/
theorem projectionStar_rayEdge (c : InertPattern.{w} n) (i : Fin n) :
    ((Star.rayEdge i).map (projectionStar c)).edge =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{w} c.obj.right.card)
        (X₁ := FinPtd.of.{w} (levelCard ((level i).obj c))) (projectionMap i c) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change ((positionSpan.{w} n).flip.obj c).map
    ((Star.rayEdge i).edge : ComposableArrows _ 1).hom = _
  rw [Subsingleton.elim ((Star.rayEdge i).edge : ComposableArrows _ 1).hom
    (WidePushoutShape.Hom.init (⟨i⟩ : ULift.{w} (Fin n)))]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The projection of an inert map to a position is inert. -/
theorem isInert_projectionMap (c : InertPattern.{w} n) (i : Fin n) :
    FinPtd.IsInert (m := FinPtd.of.{w} c.obj.right.card)
      (n := FinPtd.of.{w} (levelCard ((level i).obj c))) (projectionMap i c) := by
  intro z
  obtain ⟨l, hl⟩ := (level_obj_eq_zero_iff i c).1 (eq_zero_of_fin z)
  refine ⟨l, (dif_pos hl).trans (congrArg some (levelPoint_eq _ z)), fun l' hl' => ?_⟩
  by_contra hne
  exact absurd ((dif_neg fun h => hne (Option.some.inj (h.symm.trans hl))).symm.trans hl') nofun

/-- Every point of an inert map goes to exactly one position. -/
theorem existsUnique_projectionMap (c : InertPattern.{w} n) (l : Fin c.obj.right.card) :
    ∃! i, projectionMap i c l ≠ none := by
  obtain ⟨i, hi, hu⟩ := c.property l
  refine ⟨i, fun h => absurd ((dif_pos hi).symm.trans h) nofun, fun j hj => hu j ?_⟩
  by_contra hne
  exact hj (dif_neg hne)

/-- The base of the inert points, with the projections to the positions. -/
def starBase (X : PointedTuple (Over B)) :
    X.inertPoints ⊗ Star.{w} X.index.card ⟶ B ⊗ NFin.{w} :=
  CartesianMonoidalCategory.lift (fst _ _ ≫ livePoints.baseMap _ _)
    ((livePoints.chainMap _ _ ▷ _) ≫ pairingMap X.index.card)

/-- At the centre it is the base of the points. -/
theorem baseAt_starBase_centre (X : PointedTuple (Over B)) :
    MarkedPair.baseAt (starBase X) (Star.centre X.index.card) =
      X.inertInclusion ≫ X.pointsBase := by
  refine SSet.hom_ext fun d => ?_
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Prod.ext rfl ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.comp_id _)

/-- At a leaf it is the base of the projection. -/
theorem baseAt_starBase_leaf (X : PointedTuple (Over B)) (i : Fin X.index.card) :
    MarkedPair.baseAt (starBase X) (Star.leaf i) = entryBase X i := by
  refine SSet.hom_ext fun d => ?_
  refine ConcreteCategory.hom_ext _ _ fun z => ?_
  refine Prod.ext rfl ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.comp_id _)

/-- At a point it is the star of its inert map. -/
theorem lift_const_starBase (X : PointedTuple (Over B)) (y : X.inertPoints _⦋0⦌) :
    CartesianMonoidalCategory.lift (𝟙 (Star.{w} X.index.card)) (SSet.const y) ≫
        CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ starBase X =
      projectionStar ((livePoints.toPoint y).chain.obj 0) ≫
        CartesianMonoidalCategory.lift (SSet.const (livePoints.toPoint y).base) (𝟙 NFin.{w}) := by
  refine SSet.hom_ext fun d => ?_
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  refine Prod.ext rfl ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
  have key : ∀ (u v : WidePushoutShape (ULift.{w} (Fin X.index.card))) (φ : u ⟶ v)
      (g : (livePoints.toPoint y).chain.obj 0 ⟶ (livePoints.toPoint y).chain.obj 0), g = 𝟙 _ →
      ((positionSpan.{w} _).flip.map g).app u ≫ ((positionSpan.{w} _).flip.obj _).map φ =
        ((positionSpan.{w} _).flip.obj _).map φ := fun u v φ g hg => by
    rw [hg, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  exact key _ _ _ _ ((congrArg (livePoints.toPoint y).chain.map (Subsingleton.elim _ (𝟙 _))).trans
    (CategoryTheory.Functor.map_id _ _))

variable [Quasicategory B] {E : SSet.{w}} {q : E ⟶ B ⊗ NFin.{w}}

/-- **Sections along the inert points extend from the leaves of the projections.** -/
theorem _root_.InfinityCat.IsCoCartesianFamily.isStablyExtendable_starBase
    (hq : IsCoCartesianFamily q) (X : PointedTuple (Over B)) :
    IsStablyExtendable (coCartesianSectionsProj q (starBase X)) (Star.points Star.leaf) Set.univ
      (𝟙 (Star.{w} X.index.card)) := by
  have := quasicategory_tensor_NFin B
  refine IsStablyExtendable.coCartesianSections hq.1
    (G := CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ starBase X)
    (by rw [Category.comp_id]) (IsStablyExtendable.of_forall_vertex hq.1 fun y => ?_)
  rw [lift_const_starBase X y]
  let c := (livePoints.toPoint y).chain.obj 0
  obtain ⟨F, hF, hE⟩ := (hq.2 (livePoints.toPoint y).base).exists_partition
    (α := fun i => projectionMap i c) (fun i => isInert_projectionMap c i)
    (existsUnique_projectionMap c) (fun i => (Star.rayEdge i).map (projectionStar c))
    (ComposableArrows.ext₀ rfl) (fun _ => ComposableArrows.ext₀ rfl) (projectionStar_rayEdge c)
  exact Star.isStablyExtendable_leaves_of_isPullback
    (isPullback_familyFibre q (livePoints.toPoint y).base) hq.1 (projectionStar c) F hF hE

end PointedTuple

end InfinityCat
