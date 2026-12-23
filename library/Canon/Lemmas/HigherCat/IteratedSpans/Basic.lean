import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.Strictification
import Canon.Lemmas.Supplements.HigherCat.EquivalenceCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Order.Interval.Basic

/-!
# Iterated spans of spaces

A span of spaces from `X` to `Y` is a space with a map to `X` and a map to `Y`.  Spans are composed
by homotopy pullback, and there are spans between spans: the spaces are the objects of a symmetric
monoidal `(∞, n)`-category with duals, whose `k`-morphisms for `0 < k ≤ n` are the spans between
`(k - 1)`-morphisms.  A string of spans is a diagram of spaces on the intervals of a finite linear
order in which the value at an interval is the homotopy pullback of the values at two parts of it.

The same is done for diagrams of spaces of a fixed shape `R` with contractible values at some of the
objects of `R`.  For the shape with one arrow and contractible values at its source these are the
spaces with a point.

## Main definitions

* `HigherCat.SpanShape m k`: the boxes of intervals with a set of labels.
* `HigherCat.IsSpanFamily F`: `F` is a grid of iterated spans for each label.
* `HigherCat.spans n S`: the symmetric monoidal `(∞, n)`-category of iterated spans of diagrams of
  spaces with contractible values at the objects in `S`.

See more: Lurie, *On the classification of topological field theories*, Section 3.2.
-/

open CategoryTheory Simplicial Opposite Limits CartesianMonoidalCategory Supplements

namespace HigherCat

noncomputable section

variable {n : ℕ}

/-- A *shape* in a grid with `k i` steps in direction `i` and with the labels `1, …, m`: an interval
in each direction and a set of labels. -/
@[ext]
structure SpanShape (m : ℕ) (k : Fin n → SimplexCategory) where
  /-- The interval in each direction. -/
  box (i : Fin n) : NonemptyInterval (Fin ((k i).len + 1))
  /-- The labels. -/
  labels : Set (Fin (m + 1))
  /-- The base point is no label. -/
  zero_notMem : 0 ∉ labels

namespace SpanShape

section

variable {m : ℕ} {k : Fin n → SimplexCategory}

instance : PartialOrder (SpanShape m k) :=
  PartialOrder.lift (fun x => (x.box, x.labels)) fun _ _ h =>
    SpanShape.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The same box with the labels in `U`. -/
def part (x : SpanShape m k) (U : Set (Fin (m + 1))) : SpanShape m k :=
  ⟨x.box, x.labels ∩ U, fun h => x.zero_notMem h.1⟩

theorem part_le (x : SpanShape m k) (U : Set (Fin (m + 1))) : x.part U ≤ x :=
  ⟨le_rfl, Set.inter_subset_left⟩

/-- The shape `x` is cut in direction `i` into the shapes `y` and `z`, and `w` is the place where
they meet. -/
structure IsCut (i : Fin n) (x y z w : SpanShape m k) : Prop where
  left_fst : (y.box i).fst = (x.box i).fst
  left_snd : (y.box i).snd = (w.box i).fst
  right_fst : (z.box i).fst = (w.box i).snd
  right_snd : (z.box i).snd = (x.box i).snd
  place : (w.box i).fst = (w.box i).snd
  others : ∀ j ≠ i, y.box j = x.box j ∧ z.box j = x.box j ∧ w.box j = x.box j
  labels : y.labels = x.labels ∧ z.labels = x.labels ∧ w.labels = x.labels

end

variable {m m' : SegalGamma} {k k' : Fin n → SimplexCategory}

/-- The shape that a shape becomes under maps of its directions, with the labels that a pointed map
takes to its labels. -/
def map (g : m ⟶ m') (h : k' ⟶ k) : SpanShape m' k' →o SpanShape m k where
  toFun x := ⟨fun i => (x.box i).map (h i).toOrderHom, g.hom.toFun ⁻¹' x.labels, fun h₀ =>
    x.zero_notMem (Set.mem_of_eq_of_mem g.hom.map_point.symm h₀)⟩
  monotone' _ _ hxy := ⟨fun i => ⟨(h i).toOrderHom.monotone (hxy.1 i).1,
    (h i).toOrderHom.monotone (hxy.1 i).2⟩, fun _ ha => hxy.2 ha⟩

end SpanShape

/-- A diagram of spaces on the shapes of a grid is a *family of grids of iterated spans*: a shape
that is cut in one direction has the homotopy pullback of the values at its parts, a box with a
single place in one direction has the same value as its parts in the later directions, and the value
at a set of labels is the product of the values at the parts of any partition. -/
structure IsSpanFamily {m : ℕ} {k : Fin n → SimplexCategory} (F : (SpanShape m k)ᵒᵖ ⥤ SSet.{0}) :
    Prop where
  kanComplex (x) : SSet.KanComplex (F.obj x)
  isHomotopyPullback {i : Fin n} {x y z w : SpanShape m k} (h : SpanShape.IsCut i x y z w)
    (hy : y ≤ x) (hz : z ≤ x) (hwy : w ≤ y) (hwz : w ≤ z) :
    IsHomotopyPullback (F.map (homOfLE hy).op) (F.map (homOfLE hz).op) (F.map (homOfLE hwy).op)
      (F.map (homOfLE hwz).op)
  isWeakEquivalence {i : Fin n} {x y : SpanShape m k} (h : y ≤ x)
    (hi : (x.box i).fst = (x.box i).snd) (hj : ∀ j < i, y.box j = x.box j)
    (hl : y.labels = x.labels) : IsWeakEquivalence (F.map (homOfLE h).op)
  isWeakEquivalence_lift {ι : Type} [Finite ι] (x : SpanShape m k) (U : ι → Set (Fin (m + 1)))
    (hU : ∀ a ∈ x.labels, ∃! j, a ∈ U j) :
    IsWeakEquivalence (Pi.lift fun j => F.map (homOfLE (x.part_le (U j))).op)

variable {m m' : SegalGamma} {k k' : Fin n → SimplexCategory}

/-- Reindexing a family of grids of iterated spans gives one. -/
theorem IsSpanFamily.comp {F : (SpanShape m k)ᵒᵖ ⥤ SSet.{0}} (hF : IsSpanFamily F) (g : m ⟶ m')
    (h : k' ⟶ k) : IsSpanFamily ((SpanShape.map g h).monotone.functor.op ⋙ F) where
  kanComplex _ := hF.kanComplex _
  isHomotopyPullback {i _ _ _ _} c _ _ _ _ := hF.isHomotopyPullback (i := i)
    { left_fst := congrArg (h i).toOrderHom c.left_fst
      left_snd := congrArg (h i).toOrderHom c.left_snd
      right_fst := congrArg (h i).toOrderHom c.right_fst
      right_snd := congrArg (h i).toOrderHom c.right_snd
      place := congrArg (h i).toOrderHom c.place
      others := fun j hj => ⟨congrArg (NonemptyInterval.map _) (c.others j hj).1,
        congrArg (NonemptyInterval.map _) (c.others j hj).2.1,
        congrArg (NonemptyInterval.map _) (c.others j hj).2.2⟩
      labels := ⟨congrArg (g.hom.toFun ⁻¹' ·) c.labels.1,
        congrArg (g.hom.toFun ⁻¹' ·) c.labels.2.1, congrArg (g.hom.toFun ⁻¹' ·) c.labels.2.2⟩ }
    _ _ _ _
  isWeakEquivalence {i _ _} _ hi hj hl := hF.isWeakEquivalence (i := i) _
    (congrArg (h i).toOrderHom hi) (fun j hji => congrArg (NonemptyInterval.map _) (hj j hji))
    (congrArg (g.hom.toFun ⁻¹' ·) hl)
  isWeakEquivalence_lift x U hU := hF.isWeakEquivalence_lift (SpanShape.map g h x)
    (fun j => g.hom.toFun ⁻¹' U j) fun _ ha => hU _ ha

variable {R R' : Type} [SmallCategory R] [SmallCategory R'] (S : Set R) (S' : Set R')

/-- A diagram of shape `R` of families of grids of iterated spans, with contractible values at the
objects in `S`. -/
def IsSpanDiagram (m : ℕ) (k : Fin n → SimplexCategory) :
    ObjectProperty ((SpanShape m k)ᵒᵖ × R ⥤ SSet.{0}) := fun F =>
  (∀ r, IsSpanFamily (Prod.sectL _ r ⋙ F)) ∧
    ∀ r ∈ S, ∀ x, IsWeakEquivalence (toUnit (F.obj (x, r)))

/-- Reindexing as a functor of the diagrams and their natural weak equivalences. -/
def spanReindex (g : m ⟶ m') (h : k' ⟶ k) :
    EquivalenceCategory (IsSpanDiagram S m k) ⥤ EquivalenceCategory (IsSpanDiagram S m' k') :=
  EquivalenceCategory.restrict ((SpanShape.map g h).monotone.functor.op.prod (𝟭 R)) fun _ hF =>
    ⟨fun r => (hF.1 r).comp g h, fun r hr _ => hF.2 r hr _⟩

variable (n) in
/-- The spaces of grids of iterated spans, as nerves of categories of natural weak equivalences. -/
def spanNerve : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{1} where
  obj a := nerve (EquivalenceCategory (IsSpanDiagram S a.1 a.2.unop))
  map f := nerveMap (spanReindex S f.1 f.2.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

variable (n) in
/-- The symmetric monoidal `(∞, n)`-category of *iterated spans of diagrams of spaces* of shape `R`
with contractible values at the objects in `S`: its objects are these diagrams, with their products
as tensor products, and its `k`-morphisms for `0 < k ≤ n` are the spans between
`(k - 1)`-morphisms, composed by homotopy pullback. -/
def spans : SegalGamma ⥤ NUpleSimplicialSpace.{1} n :=
  Functor.curry.obj (spanNerve n S ⋙ kanReplacement)

variable {S S'}

/-- Restriction of the diagrams of spaces along a functor that takes `S'` to `S`. -/
def spanRestrict (Q : R' ⥤ R) (hQ : ∀ r ∈ S', Q.obj r ∈ S) (m : ℕ) (k : Fin n → SimplexCategory) :
    EquivalenceCategory (IsSpanDiagram S m k) ⥤ EquivalenceCategory (IsSpanDiagram S' m k) :=
  EquivalenceCategory.restrict ((𝟭 _).prod Q) fun F hF => ⟨fun r => by
    have h : Prod.sectL _ r ⋙ (𝟭 _).prod Q ⋙ F = Prod.sectL _ (Q.obj r) ⋙ F :=
      CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
        (congrArg (fun g => F.map (Prod.mkHom f g)) (Q.map_id r)).trans
          ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact h ▸ hF.1 (Q.obj r), fun r hr x => hF.2 _ (hQ r hr) x⟩

variable (n) in
/-- Restriction along a functor, as a symmetric monoidal functor of iterated spans. -/
def spansMap (Q : R' ⥤ R) (hQ : ∀ r ∈ S', Q.obj r ∈ S) : spans n S ⟶ spans n S' :=
  Functor.curry.map (Functor.whiskerRight
    { app a := nerveMap (spanRestrict Q hQ a.1 a.2.unop)
      naturality _ _ _ := rfl } kanReplacement)

end

end HigherCat
