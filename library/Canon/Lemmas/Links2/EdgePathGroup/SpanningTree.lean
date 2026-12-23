import Canon.Published2.EdgePathGroup.Basic
import Mathlib.Combinatorics.Quiver.Arborescence

/-!
# The edge-path group of a 2-complex with a spanning tree

When every vertex is joined to the base vertex by an edge path through a tree, the edge-path group
is presented by the edges, with the edges of the tree and the boundaries of the 2-cells trivial. An
edge goes to the loop that runs through the tree to the beginning of the edge, along the edge, and
back through the tree.

## Main definitions and results

* `Published2.QuiverEdgePathGroup.Gauge T x`: edge paths from `x` to all vertices, through edges of
  `T`.
* `Published2.QuiverEdgePathGroup.Gauge.equiv`: the isomorphism of the presentation relative to `T`
  with the edge-path group at `x`.
* `Published2.QuiverEdgePathGroup.treeGauge`: the edge paths that a spanning tree gives.
-/

universe u v w

open CategoryTheory

namespace Published2.QuiverEdgePathGroup

/-- Given a functor `F` to a groupoid and arrows `g a : x ⟶ F a`, the functor to the group of
loops at `x` that joins the ends of an arrow to `x`. -/
def loops {C D : Type*} [Category* C] [Groupoid D] (F : C ⥤ D) {x : D} (g : ∀ a : C, x ⟶ F.obj a) :
    C ⥤ SingleObj (End x) where
  obj _ := SingleObj.star _
  map {a b} p := (g a ≫ F.map p ≫ Groupoid.inv (g b) : x ⟶ x)
  map_id a := by
    have : g a ≫ F.map (𝟙 a) ≫ Groupoid.inv (g a) = 𝟙 x := by simp
    exact this
  map_comp {a b c} p q := by
    have : g a ≫ F.map (p ≫ q) ≫ Groupoid.inv (g c) =
      (g a ≫ F.map p ≫ Groupoid.inv (g b)) ≫ (g b ≫ F.map q ≫ Groupoid.inv (g c)) := by simp
    exact this

variable {V : Type u} [Quiver.{v} V]

variable (r : HomRel (Quiver.FreeGroupoid V)) (T : Set (Quiver.Total V))

/-- A choice, for every vertex, of an edge path from `x` that runs through edges of `T` alone, so
that the path to the end of an edge of `T` is the path to its beginning followed by the edge. A
spanning tree has one. -/
structure Gauge (x : V) where
  /-- the path from `x` to a vertex -/
  path : ∀ a : Quiver.FreeGroupoid V, (Quiver.FreeGroupoid.of V).obj x ⟶ a
  path_self : path ((Quiver.FreeGroupoid.of V).obj x) = 𝟙 _
  path_edge : ∀ e ∈ T, path ((Quiver.FreeGroupoid.of V).obj e.left) ≫
    (Quiver.FreeGroupoid.of V).map e.hom = path ((Quiver.FreeGroupoid.of V).obj e.right)
  word_path : ∀ a, (show FreeGroup (Quiver.Total V) from word.map (path a)) ∈
    Subgroup.closure (FreeGroup.of '' T)

variable {r T} {x : V} (g : Gauge T x)

/-- The loop at `x` of an edge path. -/
def Gauge.loop : Quiver.FreeGroupoid V ⥤ SingleObj (QuiverEdgePathGroup r x) :=
  loops (CategoryTheory.Quotient.functor r) fun a =>
    (CategoryTheory.Quotient.functor r).map (g.path a)

/-- The loop of an edge. -/
def Gauge.edgeLoop (e : Quiver.Total V) : QuiverEdgePathGroup r x :=
  g.loop.map ((Quiver.FreeGroupoid.of V).map e.hom)

/-- The loop of an edge path is the product of the loops of its edges. -/
theorem Gauge.lift_word {a b : Quiver.FreeGroupoid V} (p : a ⟶ b) :
    FreeGroup.lift (g.edgeLoop (r := r)) (show FreeGroup (Quiver.Total V) from word.map p) =
      (show QuiverEdgePathGroup r x from g.loop.map p) := by
  refine map_eq_of_edges
    (E := word ⋙ SingleObj.mapHom _ _ (FreeGroup.lift (g.edgeLoop (r := r)))) (F := g.loop) ?_ p
  intro a b e
  change FreeGroup.lift (g.edgeLoop (r := r))
    (show FreeGroup (Quiver.Total V) from word.map ((Quiver.FreeGroupoid.of V).map e)) = _
  rw [word_of, FreeGroup.lift_apply_of]
  rfl

/-- An edge of `T` gives the trivial loop. -/
theorem Gauge.edgeLoop_eq_one {e : Quiver.Total V} (he : e ∈ T) : g.edgeLoop (r := r) e = 1 := by
  have h := congrArg (CategoryTheory.Quotient.functor r).map (g.path_edge e he)
  rw [Functor.map_comp] at h
  have : (CategoryTheory.Quotient.functor r).map (g.path ((Quiver.FreeGroupoid.of V).obj e.left)) ≫
      (CategoryTheory.Quotient.functor r).map ((Quiver.FreeGroupoid.of V).map e.hom) ≫
      Groupoid.inv ((CategoryTheory.Quotient.functor r).map
        (g.path ((Quiver.FreeGroupoid.of V).obj e.right))) = 𝟙 _ := by
    rw [← Category.assoc, h]
    simp
  exact this

/-- The homomorphism from the presentation to the edge-path group: an edge goes to its loop. -/
noncomputable def Gauge.toEdgePathGroup : TreePresentation r T →* QuiverEdgePathGroup r x :=
  PresentedGroup.toGroup (f := g.edgeLoop) (by
    rintro w (⟨e, he, rfl⟩ | ⟨a, b, p, q, hpq, rfl⟩)
    · rw [FreeGroup.lift_apply_of, g.edgeLoop_eq_one he]
    · rw [map_mul, map_inv, g.lift_word, g.lift_word, mul_inv_eq_one]
      have : (CategoryTheory.Quotient.functor r).map p =
          (CategoryTheory.Quotient.functor r).map q :=
        CategoryTheory.Quotient.sound r hpq
      change (_ ≫ (CategoryTheory.Quotient.functor r).map p ≫ _ : _ ⟶ _) = _
      rw [this]
      rfl)

variable (r T) in
/-- The word of an edge path in the presentation, for edge paths up to the 2-cells. -/
noncomputable def treeWord : CategoryTheory.Quotient r ⥤ SingleObj (TreePresentation r T) :=
  CategoryTheory.Quotient.lift r (word ⋙ SingleObj.mapHom _ _ (PresentedGroup.mk _))
    (fun a b p q h => by
      have := PresentedGroup.one_of_mem (rels := treeRelations r T) (Or.inr ⟨a, b, p, q, h, rfl⟩)
      rw [map_mul, map_inv, mul_inv_eq_one] at this
      exact this)

variable (r T) in
/-- The homomorphism from the edge-path group to the presentation. -/
noncomputable def toTreePresentation (x : V) : QuiverEdgePathGroup r x →* TreePresentation r T :=
  (SingleObj.toEnd _).symm.toMonoidHom.comp ((treeWord r T).mapEnd _)

/-- The words of the paths of a gauge are trivial in the presentation. -/
theorem Gauge.mk_word_path (a : Quiver.FreeGroupoid V) :
    PresentedGroup.mk (treeRelations r T) (word.map (g.path a)) = 1 := by
  have : Subgroup.closure (FreeGroup.of '' T) ≤ (PresentedGroup.mk (treeRelations r T)).ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨e, he, rfl⟩
    exact PresentedGroup.one_of_mem (Or.inl ⟨e, he, rfl⟩)
  exact this (g.word_path a)

/-- The word of an edge path, in the presentation. -/
theorem treeWord_map {a b : Quiver.FreeGroupoid V} (p : a ⟶ b) :
    (show TreePresentation r T from
        (treeWord r T).map ((CategoryTheory.Quotient.functor r).map p)) =
      PresentedGroup.mk (treeRelations r T) (word.map p) := rfl

/-- An edge path gives the same element as its loop. -/
theorem Gauge.toEdgePathGroup_treeWord {a b : Quiver.FreeGroupoid V} (p : a ⟶ b) :
    g.toEdgePathGroup (r := r)
      (show TreePresentation r T from
        (treeWord r T).map ((CategoryTheory.Quotient.functor r).map p)) =
      (show QuiverEdgePathGroup r x from g.loop.map p) := by
  rw [treeWord_map, ← g.lift_word p]
  rfl

/-- The loop of an edge path is the class of the path from `x`, the edge path and the path back. -/
theorem Gauge.loop_map {a b : Quiver.FreeGroupoid V} (p : a ⟶ b) :
    (show QuiverEdgePathGroup r x from g.loop.map p) =
      (CategoryTheory.Quotient.functor r).map (g.path a ≫ p ≫ Groupoid.inv (g.path b)) := rfl

/-- The word of the loop of an edge path is the word of the edge path. -/
theorem Gauge.toTreePresentation_loop {a b : Quiver.FreeGroupoid V} (p : a ⟶ b) :
    toTreePresentation r T x (show QuiverEdgePathGroup r x from g.loop.map p) =
      PresentedGroup.mk (treeRelations r T) (word.map p) := by
  rw [g.loop_map]
  change PresentedGroup.mk (treeRelations r T)
    (word.map (g.path a ≫ p ≫ Groupoid.inv (g.path b))) = _
  rw [Functor.map_comp, Functor.map_comp, Groupoid.inv_eq_inv, Functor.map_inv]
  simp only [SingleObj.comp_as_mul, SingleObj.inv_as_inv]
  erw [map_mul, map_mul, map_inv, g.mk_word_path, g.mk_word_path]
  simp

/-- The edge-path group at `x` is presented by the edges, with the edges of a spanning tree
trivial. -/
noncomputable def Gauge.equiv : TreePresentation r T ≃* QuiverEdgePathGroup r x :=
  MonoidHom.toMulEquiv g.toEdgePathGroup (toTreePresentation r T x)
    (by
      ext e
      have h1 : g.toEdgePathGroup (r := r) (PresentedGroup.of e) = g.edgeLoop e :=
        PresentedGroup.toGroup.of _
      change toTreePresentation r T x (g.toEdgePathGroup (PresentedGroup.of e)) =
        PresentedGroup.of e
      rw [h1]
      refine (g.toTreePresentation_loop _).trans ?_
      exact congrArg _ (word_of e.hom))
    (by
      ext p
      obtain ⟨q, rfl⟩ := (CategoryTheory.Quotient.functor r).map_surjective p
      refine (g.toEdgePathGroup_treeWord q).trans ?_
      rw [g.loop_map, g.path_self]
      simp)

section SpanningTree

variable (A : WideSubquiver (Quiver.Symmetrify V))

/-- The edges that a subgraph contains in one of the two directions. -/
def edgesOf : Set (Quiver.Total V) :=
  {e | Quiver.Hom.toPos e.hom ∈ A e.left e.right ∨ Quiver.Hom.toNeg e.hom ∈ A e.right e.left}

/-- A vertex of the graph as a vertex of a subgraph. -/
def inTree (a : V) : A := a

/-- A path in a subgraph as an edge path. -/
def pathIn {a : A} : ∀ {b : A}, Quiver.Path a b →
    ((Quiver.FreeGroupoid.of V).obj a ⟶ (Quiver.FreeGroupoid.of V).obj b)
  | _, .nil => 𝟙 _
  | _, .cons p e => pathIn p ≫ Sum.rec (fun f => (Quiver.FreeGroupoid.of V).map f)
      (fun f => Groupoid.inv ((Quiver.FreeGroupoid.of V).map f)) e.1

/-- The word of a path in a subgraph is a product of edges of the subgraph and their inverses. -/
theorem word_pathIn {a : A} {b : A} (p : Quiver.Path a b) :
    (show FreeGroup (Quiver.Total V) from word.map (pathIn A p)) ∈
      Subgroup.closure (FreeGroup.of '' edgesOf A) := by
  induction p with
  | nil =>
    have h : (show FreeGroup (Quiver.Total V) from
      word.map (pathIn A (.nil : Quiver.Path a a))) = 1 := word.map_id _
    rw [h]
    exact Subgroup.one_mem _
  | @cons b c p e ih =>
    obtain ⟨e | e, he⟩ := e
    · have h : (show FreeGroup (Quiver.Total V) from
        word.map (pathIn A (p.cons ⟨.inl e, he⟩))) = FreeGroup.of (Quiver.Total.mk (V := V) b c e) *
          (show FreeGroup (Quiver.Total V) from word.map (pathIn A p)) :=
        (word.map_comp _ _).trans (congrArg
          (· * (show FreeGroup (Quiver.Total V) from word.map (pathIn A p))) (word_of (V := V) e))
      rw [h]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨_, Or.inl he, rfl⟩) ih
    · have h : (show FreeGroup (Quiver.Total V) from
        word.map (pathIn A (p.cons ⟨.inr e, he⟩))) =
          (FreeGroup.of (Quiver.Total.mk (V := V) c b e))⁻¹ *
          (show FreeGroup (Quiver.Total V) from word.map (pathIn A p)) := by
        refine (word.map_comp _ _).trans ?_
        exact congrArg (· * (show FreeGroup (Quiver.Total V) from word.map (pathIn A p)))
          (word_inv_of (V := V) e)
      rw [h]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure ⟨_, Or.inr he, rfl⟩)) ih

variable [Quiver.Arborescence A]

/-- A spanning tree gives a gauge: the path to a vertex runs through the tree. -/
def treeGauge : Gauge (edgesOf A) (show V from Quiver.root A) where
  path a := pathIn A (default : Quiver.Path (Quiver.root A) (inTree A a.as))
  path_self := by
    have : (default : Quiver.Path (Quiver.root A) (inTree A (Quiver.root A))) = .nil :=
      Subsingleton.elim _ _
    exact congrArg (pathIn A) this
  path_edge e he := by
    rcases he with he | he
    · have : (default : Quiver.Path (Quiver.root A) (inTree A e.right)) =
        .cons (default : Quiver.Path (Quiver.root A) (inTree A e.left)) ⟨.inl e.hom, he⟩ :=
        Subsingleton.elim _ _
      exact (congrArg (pathIn A) this).symm
    · have : (default : Quiver.Path (Quiver.root A) (inTree A e.left)) =
        .cons (default : Quiver.Path (Quiver.root A) (inTree A e.right)) ⟨.inr e.hom, he⟩ :=
        Subsingleton.elim _ _
      have h := congrArg (pathIn A) this
      refine (congrArg (· ≫ (Quiver.FreeGroupoid.of V).map e.hom) h).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg _ (Groupoid.inv_comp ((Quiver.FreeGroupoid.of V).map e.hom))).trans ?_
      exact Category.comp_id _
  word_path a := word_pathIn A _

end SpanningTree

end Published2.QuiverEdgePathGroup
