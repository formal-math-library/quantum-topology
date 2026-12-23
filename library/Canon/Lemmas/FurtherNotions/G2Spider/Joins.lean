/-
Joins of two strands of G2 webs into a double one.
-/
import Canon.Lemmas.FurtherNotions.G2Spider.DoubleEnds
import Canon.Lemmas.FurtherNotions.G2Spider.OfSlices

/-!
# Two strands that join into a double one

In the G2 spider an arc and a vertex between two strands that join into a double one vanish, and a
rung between them is a scalar, since the double edge kills arcs and vertices.

## Main results

* `FurtherNotions.G2Spider.ofSlices_cup_join`, `FurtherNotions.G2Spider.ofSlices_fork_join`,
  `FurtherNotions.G2Spider.ofSlices_rung_join`: an arc, a vertex and a rung below a join.
-/

universe u

open CategoryTheory MonoidalCategory PresentedBicategory

namespace FurtherNotions.G2Spider

open Skein Skein.G2 Skein.PlanarWebSignature Skein.PlanarWebCategory
open FurtherTheory.G2Spider (inclusion Inverses allLayer isWeb_allLayer embedSingle_layerProd
  embedSingle_mem expansion_mem homMk_expansion merge_split toSpider spiderInclusion)
open Skein.G2Layers (fork hPiece exec runs_of_exec)

variable {K : Type u} [CommRing K] {v : Kˣ} {a b k : K}

/-- A slice of single strands among the slices of all webs. -/
def singleSlice (x : singleSignature.Slice) : signature.Slice :=
  (x.1, singlePiece x.2)

/-- The slices of a web of single strands among all webs. -/
theorem slicesOf_map_allLayer {n m : ℕ} {l : List G2Layers.Layer} (h : exec n l = some m) :
    slicesOf ((layersOf (strands n) l).map allLayer) = l.map singleSlice := by
  conv_rhs => rw [← slicesOf_layersOf (runs_of_exec h)]
  simp [slicesOf, allLayer, singleSlice]

/-- Slices of single strands fit among all webs. -/
theorem singleSlice_run {n m : ℕ} {l : List G2Layers.Layer} (h : exec n l = some m) :
    run (singleWord (strands n)) (l.map singleSlice) = some (singleWord (strands m)) :=
  slicesOf_map_allLayer h ▸ runs_slicesOf (isWeb_allLayer (isWeb_layersOf (runs_of_exec h)))

/-- A list of slices of single strands among all webs. -/
theorem inclusion_sliceHom {n m : ℕ} {l : List G2Layers.Layer} (h : exec n l = some m) :
    (inclusion v).map (sliceHom l h : strandsObj v n ⟶ strandsObj v m) =
      ofSlices (relations v) (singleWord (strands n)) (singleWord (strands m))
        (l.map singleSlice) := by
  rw [ofSlices_eq (singleSlice_run h)]
  refine homMk_congr ((embedSingle_layerProd _).trans (congrArg (layerProd K) ?_))
  rw [← slicesOf_map_allLayer h]
  exact (layersOf_slicesOf (isWeb_allLayer (isWeb_layersOf (runs_of_exec h)))).symm

/-- A list of slices of single strands in the G2 spider. -/
theorem spiderInclusion_sliceHom {n m : ℕ} {l : List G2Layers.Layer} (h : exec n l = some m) :
    (spiderInclusion v).map (sliceHom l h : strandsObj v n ⟶ strandsObj v m) =
      ofSlices (faceRelations v) (singleWord (strands n)) (singleWord (strands m))
        (l.map singleSlice) := by
  refine (congrArg (toSpider v).map (inclusion_sliceHom h)).trans ?_
  rw [ofSlices_eq (singleSlice_run h), ofSlices_eq (singleSlice_run h)]
  rfl

/-- Two strands joined and opened again are the double edge. -/
theorem joinDouble_comp_splitDouble (h : Inverses v a b k) :
    joinDouble v ≫ splitDouble v = (inclusion v).map ((a * b) • doubleEdge v) := by
  rw [← h.homMk_expansion_eq]
  have e := (diagEq_of_rel (rel := relations v) (Relation.doubleEdge a b h.left h.right)
    (prod_mem_cells doubleEdgeLayers_isWeb)
    (embedSingle_mem (expansion_mem a b))).mk_eq
  exact (homMk_congr merge_split).trans e

section

variable {C : Type*} [Category* C] [Preadditive C] [Linear K C] {x y z : C} {c : K} {j : y ⟶ z}
  {s : z ⟶ y}

/-- What vanishes before two strands that are joined and opened vanishes before the join. -/
theorem comp_eq_zero_of_comp {f : x ⟶ y} (hk : k * c = 1) (hs : s ≫ j = c • 𝟙 z)
    (e : f ≫ j ≫ s = 0) : f ≫ j = 0 := by
  have e₁ : k • ((f ≫ j ≫ s) ≫ j) = 0 := by rw [e, Limits.zero_comp, smul_zero]
  rwa [Category.assoc, Category.assoc, hs, Linear.comp_smul, Linear.comp_smul, smul_smul, hk,
    one_smul, Category.comp_id] at e₁

/-- The value of one summand of two strands that are joined and opened, before the join. -/
theorem comp_eq_smul_of_comp {r : y ⟶ y} {x' : C} {p : y ⟶ x} {q : x ⟶ y} {p' : y ⟶ x'}
    {q' : x' ⟶ y} (hs : s ≫ j = c • 𝟙 z) (e : j ≫ s = 𝟙 y - r - a • (p ≫ q) - b • (p' ≫ q'))
    (hq : q ≫ j = 0) (hq' : q' ≫ j = 0) : r ≫ j = (1 - c) • j := by
  have e₁ := congrArg (· ≫ j) e
  simp only [Category.assoc, hs, Preadditive.sub_comp, Linear.smul_comp, hq, hq', Limits.comp_zero,
    smul_zero, sub_zero, Linear.comp_smul, Category.comp_id, Category.id_comp] at e₁
  rw [sub_smul, one_smul, e₁, sub_sub_cancel]

end

/-- The join of two strands in the G2 spider. -/
abbrev spiderJoin (v : Kˣ) : (spiderInclusion v).obj (strandsObj v 2) ⟶ ⟨[Strand.double]⟩ :=
  (toSpider v).map (joinDouble v)

/-- Two strands joined and opened again are the double edge. -/
theorem spiderJoin_comp_splitDouble (h : Inverses v a b k) :
    spiderJoin v ≫ (toSpider v).map (splitDouble v) =
      (spiderInclusion v).map ((a * b) • doubleEdge v) :=
  ((toSpider v).map_comp _ _).symm.trans
    (congrArg (toSpider v).map (joinDouble_comp_splitDouble h))

/-- What the double edge kills vanishes at a join, wherever a double strand that is opened and
closed again is the right multiple of itself. -/
theorem map_comp_joinDouble_eq_zero (h : Inverses v a b k) {D : Type*} [Category* D] [Preadditive D]
    [Linear K D] (G : PlanarWebCategory signature (relations v) ⥤ D) [G.Additive]
    (hG : G.map (splitDouble v) ≫ G.map (joinDouble v) = (power v 2 + 2 + power v (-2)) • 𝟙 _)
    {x : Spider v} {f : x ⟶ strandsObj v 2} (e : f ≫ doubleEdge v = 0) :
    G.map ((inclusion v).map f) ≫ G.map (joinDouble v) = 0 := by
  refine comp_eq_zero_of_comp h.norm hG ?_
  refine (congrArg (G.map ((inclusion v).map f) ≫ ·) ((G.map_comp _ _).symm.trans
    (congrArg G.map (joinDouble_comp_splitDouble h)))).trans
      (((inclusion v ⋙ G).map_comp f _).symm.trans ?_)
  rw [Linear.comp_smul, e, smul_zero, Functor.map_zero]

/-- What the double edge kills vanishes at a join. -/
theorem comp_joinDouble_eq_zero (h : Inverses v a b k) {x : Spider v} {f : x ⟶ strandsObj v 2}
    (e : f ≫ doubleEdge v = 0) : (spiderInclusion v).map f ≫ spiderJoin v = 0 :=
  map_comp_joinDouble_eq_zero h (toSpider v) (splitDouble_comp_joinDouble v) e

/-- A rung between two strands that are joined. -/
theorem rung_comp_joinDouble (h : Inverses v a b k) :
    (spiderInclusion v).map (rungHom v) ≫ spiderJoin v =
      (1 - (power v 2 + 2 + power v (-2))) • spiderJoin v := by
  refine comp_eq_smul_of_comp (C := G2.Spider v) (splitDouble_comp_joinDouble v) (a := a) (b := b)
    ((spiderJoin_comp_splitDouble h).trans ?_) (comp_joinDouble_eq_zero h (cup_doubleEdge v))
    (comp_joinDouble_eq_zero h (fork_doubleEdge v))
    (p := (spiderInclusion v).map (arcBelow v)) (p' := (spiderInclusion v).map (joinHom v))
  rw [← h.homMk_expansion_eq, homMk_expansion]
  rw [Functor.map_sub, Functor.map_sub, Functor.map_sub, Functor.map_smul, Functor.map_smul,
    Functor.map_comp, Functor.map_comp]
  exact congrArg (· - _ - _ - _) ((spiderInclusion v).map_id (strandsObj v 2))

/-- The slices that join two strands into a double one. -/
def joinSlices (i : ℕ) : List signature.Slice :=
  [(i, .vertex (some 2)), (i + 2, .cap Strand.single), (i + 1, .cap Strand.single)]

/-- The join of two strands in slices. -/
theorem joinDouble_eq : spiderJoin v =
    ofSlices (faceRelations v) (singleWord (strands 2)) [Strand.double] (joinSlices 0) :=
  (ofSlices_eq (rel := faceRelations v) (w := singleWord (strands 2)) (t := [Strand.double])
    (a := joinSlices 0) rfl).symm

/-- A join above single strands. -/
theorem inclusion_comp_joinDouble {n : ℕ} {l : List G2Layers.Layer} (h : exec n l = some 2) :
    (spiderInclusion v).map (sliceHom l h : strandsObj v n ⟶ strandsObj v 2) ≫ spiderJoin v =
      ofSlices (faceRelations v) (singleWord (strands n)) [Strand.double]
        (l.map singleSlice ++ joinSlices 0) := by
  rw [spiderInclusion_sliceHom, joinDouble_eq]
  exact (ofSlices_append (singleSlice_run h)).symm

/-- An arc between two strands that are joined vanishes. -/
theorem ofSlices_cup_join (h : Inverses v a b k) : ofSlices (faceRelations v) [] [Strand.double]
    ((0, .cup Strand.single) :: joinSlices 0) = 0 :=
  (inclusion_comp_joinDouble (n := 0) (l := [(0, .cup ())]) rfl).symm.trans
    (comp_joinDouble_eq_zero h (cup_doubleEdge v))

/-- A vertex between two strands that are joined vanishes. -/
theorem ofSlices_fork_join (h : Inverses v a b k) :
    ofSlices (faceRelations v) [Strand.single] [Strand.double]
      ((fork 0).map singleSlice ++ joinSlices 0) = 0 :=
  (inclusion_comp_joinDouble (n := 1) rfl).symm.trans
    (comp_joinDouble_eq_zero h (fork_doubleEdge v))

/-- A rung between two strands that are joined. -/
theorem ofSlices_rung_join (h : Inverses v a b k) :
    ofSlices (faceRelations v) [Strand.single, Strand.single] [Strand.double]
      ((hPiece 0).map singleSlice ++ joinSlices 0) = (1 - (power v 2 + 2 + power v (-2))) •
        ofSlices (faceRelations v) [Strand.single, Strand.single] [Strand.double] (joinSlices 0) :=
  (inclusion_comp_joinDouble (n := 2) rfl).symm.trans ((rung_comp_joinDouble h).trans
    (congrArg _ joinDouble_eq))

end FurtherNotions.G2Spider
