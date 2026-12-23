import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.SpanDiagram.LivePoints
import Canon.Lemmas.InfinityCat.SpanDiagram.Tuples

/-!
# CoCartesian sections on tuples

Let `q : E ⟶ B ⊗ N(Fin_*)` be a family over `B`.  A tuple of simplicial sets over `B` has
*points*: a simplex of `B`, a chain of pointed maps out of the positions and, for each entry, a
point over it as long as its position stays away from the base point.  The coCartesian sections
of `q` on these points form a strict functor of the tuple: a map of tuples precomposes the
pointed maps and moves the points back.  A section has at a vertex the tuple of the tensor
products over the fibres of the pointed map of the values at the entries.

## Main definitions

* `InfinityCat.PointedTuple.points X`, with `InfinityCat.PointedTuple.pointsBase X`.
* `InfinityCat.PointedTuple.tupleSections q`: the functor.
* `InfinityCat.PointedTuple.mapFunctor G`: tuples along a functor of the entries.
-/

universe w v v' t

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace InfinityCat.PointedTuple

section MapFunctor

variable {C : Type t} [Category.{v} C] {D : Type t} [Category.{v'} D]

/-- Tuples along a functor of the entries. -/
def mapFunctor (G : C ⥤ D) : PointedTuple C ⥤ PointedTuple D where
  obj X := ⟨X.index, fun i => G.obj (X.obj i)⟩
  map f := ⟨f.index, fun i j h => G.map (f.map i j h)⟩
  map_id X := Hom.ext' rfl fun i j hf hg => by
    obtain rfl : i = j := Option.some.inj hf
    exact G.map_id _
  map_comp {X Y Z} f g := Hom.ext' rfl fun i k hl hr => by
    obtain ⟨j, hf, hg⟩ := Option.bind_eq_some_iff.1 hl
    refine (congrArg G.map (Hom.comp_map f g hf hg hl)).trans (Eq.trans (G.map_comp _ _) ?_)
    exact (Hom.comp_map (_ : Hom (⟨X.index, fun i => G.obj (X.obj i)⟩ : PointedTuple D)
      ⟨Y.index, fun i => G.obj (Y.obj i)⟩) (_ : Hom _ (⟨Z.index, fun i => G.obj (Z.obj i)⟩ :
        PointedTuple D)) hf hg hr).symm

end MapFunctor

/-- The pointed maps out of `{*, 1, …, n}`. -/
abbrev Pattern (n : ℕ) : Type w :=
  Under (FinPtd.of.{w} n)

/-- A position is live at a pointed map that keeps it from the base point. -/
def liveAt {n : ℕ} (i : Fin n) (c : Pattern.{w} n) : Prop :=
  ∃ l, c.hom i = some l

variable {B : SSet.{w}}

/-- The points of a tuple of simplicial sets over `B`. -/
def points (X : PointedTuple (Over B)) : SSet.{w} :=
  livePoints (liveAt.{w} (n := X.index.card)) X.obj

/-- The simplicial algebra and the target of the pointed map under a point. -/
def pointsBase (X : PointedTuple (Over B)) : X.points ⟶ B ⊗ NFin.{w} :=
  CartesianMonoidalCategory.lift (livePoints.baseMap _ _)
    (livePoints.chainMap _ _ ≫ nerveMap (Under.forget (FinPtd.of.{w} X.index.card)))

variable {X Y Z : PointedTuple (Over B)}

/-- The precomposition with the positions of a map of tuples. -/
abbrev precomp (f : X ⟶ Y) : Pattern.{w} Y.index.card ⥤ Pattern.{w} X.index.card :=
  Under.map (show FinPtd.of.{w} X.index.card ⟶ FinPtd.of.{w} Y.index.card from f.index)

/-- A position is live after precomposition only where its image is. -/
theorem exists_live_of_precomp (f : X ⟶ Y) {i : Fin X.index.card} {c : Pattern.{w} Y.index.card}
    (h : liveAt i ((precomp f).obj c)) : ∃ j, f.index i = some j ∧ liveAt j c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨j, hj, hc⟩ := Option.bind_eq_some_iff.1 (show (f.index i).bind c.hom = some l from hl)
  exact ⟨j, hj, l, hc⟩

/-- The map of points of a map of tuples. -/
def pointsMap (f : X ⟶ Y) : Y.points ⟶ X.points :=
  livePoints.lift (𝟙 Y.points) (livePoints.chainMap _ _ ≫ nerveMap (precomp f)) f.index
    (fun i j h => f.map i j h) fun _ _ _ h => exists_live_of_precomp f h

/-- A map of tuples moves points over the base. -/
theorem pointsMap_base (f : X ⟶ Y) : pointsMap f ≫ X.pointsBase = Y.pointsBase := by
  exact CartesianMonoidalCategory.hom_ext _ _ rfl rfl

/-- A point moved along a map of tuples, at a position. -/
theorem pointsMap_point (f : X ⟶ Y) {d m : SimplexCategoryᵒᵖ} (z : Y.points.obj d)
    {i : Fin X.index.card} {j : Fin Y.index.card} (hf : f.index i = some j) (θ : d ⟶ m) (h) (h') :
    (livePoints.toPoint ((pointsMap f).app d z)).point i θ h =
      (f.map i j hf).left.app m ((livePoints.toPoint z).point j θ h') :=
  livePoints.liftValue_point (𝟙 Y.points) _ f.index (fun i j h => f.map i j h)
    (fun _ _ _ h => exists_live_of_precomp f h) z hf θ h h'

/-- The identity moves no point. -/
theorem pointsMap_id (X : PointedTuple (Over B)) : pointsMap (𝟙 X) = 𝟙 X.points := by
  refine livePoints.hom_ext ?_ rfl fun z i θ h h' => ?_
  · ext d z
    change (livePoints.toPoint z).chain ⋙ precomp (𝟙 X) = (livePoints.toPoint z).chain
    rw [show precomp (𝟙 X) = 𝟭 _ from Under.mapId_eq (FinPtd.of.{w} X.index.card),
      Functor.comp_id]
  · exact (pointsMap_point (𝟙 X) z (show (𝟙 X : X ⟶ X).index i = some i from rfl) θ h h').trans rfl

/-- Composites move points in turn. -/
theorem pointsMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pointsMap (f ≫ g) = pointsMap g ≫ pointsMap f := by
  refine livePoints.hom_ext ?_ rfl fun {d m} z i θ h h' => ?_
  · ext d z
    exact congrFun (congrArg (fun G => fun c : ComposableArrows _ _ => c ⋙ G)
      (Under.mapComp_eq (show FinPtd.of.{w} X.index.card ⟶ FinPtd.of.{w} Y.index.card from f.index)
        (show FinPtd.of.{w} Y.index.card ⟶ FinPtd.of.{w} Z.index.card from g.index))) _
  · obtain ⟨j, hj, hlj⟩ := exists_live_of_precomp f (h' 0)
    obtain ⟨k, hk, hlk⟩ := exists_live_of_precomp g hlj
    have hfg : (f ≫ g).index i = some k := by
      change (f.index i).bind g.index = some k
      rw [hj, Option.bind_some, hk]
    have hk' : ∀ a, liveAt k ((livePoints.toPoint z).chain.obj (θ.unop.toOrderHom a)) := fun a => by
      obtain ⟨j', hj', hl'⟩ := exists_live_of_precomp f (h' a)
      obtain ⟨k', hk', hlk'⟩ := exists_live_of_precomp g hl'
      obtain rfl : j = j' := Option.some.inj (hj.symm.trans hj')
      obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
      exact hlk'
    have hj' : ∀ a, liveAt j ((livePoints.toPoint ((pointsMap g).app d z)).chain.obj
        (θ.unop.toOrderHom a)) := fun a => by
      obtain ⟨j', hj'', hl'⟩ := exists_live_of_precomp f (h' a)
      obtain rfl : j = j' := Option.some.inj (hj.symm.trans hj'')
      exact hl'
    refine (pointsMap_point (f ≫ g) z hfg θ h hk').trans (Eq.symm ?_)
    refine (pointsMap_point f ((pointsMap g).app d z) hj θ h' hj').trans ?_
    refine (congrArg ((f.map i j hj).left.app m) (pointsMap_point g z hk θ hj' hk')).trans ?_
    rw [show (f ≫ g).map i k hfg = g.map j k hk ≫ f.map i j hj from Hom.comp_map f g hj hk hfg]
    rfl

variable {E : SSet.{w}} (q : E ⟶ B ⊗ NFin.{w})

/-- The coCartesian sections of a family on the points of tuples, as a functor. -/
def tupleSections : PointedTuple (Over B) ⥤ SSet.{w} where
  obj X := MarkedPair.sectionsOver q X.pointsBase
  map f := MarkedPair.restriction q (pointsMap f) (pointsMap_base f)
  map_id X := by
    rw [← MarkedPair.restriction_id q X.pointsBase]
    simp only [pointsMap_id]
  map_comp f g := by
    rw [MarkedPair.restriction_comp]
    congr 1
    all_goals exact pointsMap_comp f g

/-- The sections on a tuple form a quasicategory. -/
theorem quasicategory_tupleSections [Quasicategory B] (hq : IsCoCartesianFibration q)
    (X : PointedTuple (Over B)) : Quasicategory ((tupleSections q).obj X) :=
  MarkedPair.quasicategory_sectionsOver hq.1 _

end InfinityCat.PointedTuple
