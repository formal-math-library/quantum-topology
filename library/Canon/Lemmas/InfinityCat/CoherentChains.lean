import Canon.InfinityCat.CoherentNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Chains of paths in a linear order and diagrams on them

A simplicial functor from the simplicial thickening of a linear order `J` to a simplicial
category `C` is, once its objects are fixed, a family of maps from the simplicial sets of chains
of paths of `J` to the mapping objects of `C` that respects identities and composition.  This
file sets up the vocabulary to build such functors simplex by simplex.

## Main definitions

* `CoherentNerve.Chains a b`: the simplicial set of chains of paths from `a` to `b`, with its
  composition `Chains.comp`, its identities `Chains.id`, the chains `Chains.avoid c a b` that
  avoid `c` and the chains `Chains.through c a b` that pass through `c`, and the two halves
  `Chains.cutLeft`, `Chains.cutRight` of a chain cut at `c`.
* `CoherentNerve.sComp`, `CoherentNerve.sId`: composition and identities of simplices in the
  mapping objects of a simplicial category.
* `CoherentNerve.Diagram obj`: a coherent diagram with the objects `obj a`, and the simplicial
  functor `Diagram.toFunctor` that it defines.
* `CoherentNerve.HornDiagram z obj`: a diagram defined only on the chains that avoid some
  element other than `z`; this is what a horn of the coherent nerve with the vertex `z` gives.
* `CoherentNerve.Over G γ x`: all vertices of the simplex `x` of a mapping object lie over `γ`.
* `CoherentNerve.IsStrictlyCoCartesian G e`: composition with `e` is bijective from the
  simplices of the mapping objects out of the target of `e` over `β` to those out of its source
  over `G e ≫ β`.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite EnrichedCategory

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {J : Type v} [LinearOrder J]

/-! ### Simplices of mapping objects -/

/-- The composite of two simplices of the same dimension of mapping objects of a simplicial
category. -/
noncomputable def sComp {X Y Z : C} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d)
    (y : (sHom Y Z).obj d) : (sHom X Z).obj d :=
  (sHomComp X Y Z).app d (x, y)

/-- The identity simplex of dimension `d` of the mapping object from `X` to `X`. -/
noncomputable def sId (X : C) (d : SimplexCategoryᵒᵖ) : (sHom X X).obj d :=
  (eId SSet X).app d PUnit.unit

/-- The composition of simplices of mapping objects is associative. -/
theorem sComp_assoc {W X Y Z : C} {d : SimplexCategoryᵒᵖ} (x : (sHom W X).obj d)
    (y : (sHom X Y).obj d) (z : (sHom Y Z).obj d) :
    sComp (sComp x y) z = sComp x (sComp y z) :=
  congrArg (fun φ : (sHom W X ⊗ (sHom X Y ⊗ sHom Y Z) : SSet.{v}) ⟶ sHom W Z =>
    φ.app d (show (sHom W X ⊗ (sHom X Y ⊗ sHom Y Z) : SSet.{v}).obj d from (x, (y, z))))
    (e_assoc SSet W X Y Z)

/-- The identity simplex is a left unit for the composition of simplices. -/
theorem sId_comp {X Y : C} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) :
    sComp (sId X d) x = x :=
  congrArg (fun φ : sHom X Y ⟶ sHom X Y => φ.app d x) (e_id_comp SSet X Y)

/-- The identity simplex is a right unit for the composition of simplices. -/
theorem sComp_id {X Y : C} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d) :
    sComp x (sId Y d) = x :=
  congrArg (fun φ : sHom X Y ⟶ sHom X Y => φ.app d x) (e_comp_id SSet X Y)

/-- The simplicial operators commute with the composition of simplices. -/
theorem sComp_map {X Y Z : C} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (x : (sHom X Y).obj d)
    (y : (sHom Y Z).obj d) :
    (sHom X Z).map θ (sComp x y) = sComp ((sHom X Y).map θ x) ((sHom Y Z).map θ y) := by
  have h := NatTrans.naturality_apply (sHomComp X Y Z) θ
    (show (sHom X Y ⊗ sHom Y Z : SSet.{v}).obj d from (x, y))
  exact h.symm

/-! ### Chains of paths -/

/-- The simplicial set of chains of paths from `a` to `b` in the linear order `J`: the mapping
object from `a` to `b` of the simplicial thickening of `J`.  A simplex of dimension `r` is a
chain `I₀ ⊆ I₁ ⊆ ⋯ ⊆ I_r` of subsets of the interval from `a` to `b` that contain `a` and
`b`. -/
abbrev Chains (a b : J) : SSet.{v} :=
  (SimplicialThickening.mk a) ⟶[SSet] (SimplicialThickening.mk b)

namespace Chains

/-- Two chains of paths are equal when they consist of the same sets. -/
theorem ext {a b : J} {d : SimplexCategoryᵒᵖ} {s t : (Chains a b).obj d}
    (h : ∀ i, (s.obj i).I = (t.obj i).I) : s = t := by
  refine CategoryTheory.Functor.ext (fun i => SimplicialThickening.Path.ext (h i)) ?_
  intro i j f
  apply InducedCategory.hom_ext
  exact Subsingleton.elim _ _

/-- The composite of a chain of paths from `a` to `c` and a chain of paths from `c` to `b`: the
chain of the unions. -/
noncomputable def comp {a c b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d)
    (t : (Chains c b).obj d) : (Chains a b).obj d :=
  (eComp SSet (SimplicialThickening.mk a) (SimplicialThickening.mk c)
    (SimplicialThickening.mk b)).app d (s, t)

/-- The sets of a composite chain are the unions of the sets of the two chains. -/
theorem comp_obj {a c b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d)
    (t : (Chains c b).obj d) (i : Fin (d.unop.len + 1)) :
    ((comp s t).obj i).I = (s.obj i).I ∪ (t.obj i).I := rfl

/-- The identity chain at `a`: the constant chain at the path `{a}`. -/
noncomputable def id (a : J) (d : SimplexCategoryᵒᵖ) : (Chains a a).obj d :=
  (eId SSet (SimplicialThickening.mk a)).app d PUnit.unit

/-- All sets of the identity chain at `a` are `{a}`. -/
theorem id_obj (a : J) (d : SimplexCategoryᵒᵖ) (i : Fin (d.unop.len + 1)) :
    ((id a d).obj i).I = {a} := rfl

/-- The constant chain at the path from `a` to `b` without intermediate vertex. -/
noncomputable def edge (a b : J) (h : a ≤ b) (d : SimplexCategoryᵒᵖ) : (Chains a b).obj d :=
  (Functor.const _).obj (edgePath a b h)

/-- All sets of the constant chain at the path without intermediate vertex are `{a, b}`. -/
theorem edge_obj (a b : J) (h : a ≤ b) (d : SimplexCategoryᵒᵖ) (i : Fin (d.unop.len + 1)) :
    ((edge a b h d).obj i).I = {a, b} := rfl

/-- The chains of paths from `a` to `b` that avoid `c`. -/
def avoid (c a b : J) : (Chains a b).Subcomplex where
  obj _ := {s | ∀ i, c ∉ (s.obj i).I}
  map _ _ hs _ := hs _

/-- The chains of paths from `a` to `b` that pass through `c`. -/
def through (c a b : J) : (Chains a b).Subcomplex where
  obj _ := {s | ∀ i, c ∈ (s.obj i).I}
  map _ _ hs _ := hs _

/-- The image of a chain of paths of a linear order `K` under a monotone map `f` from `K` to
`J`: the chain of the images of its sets. -/
noncomputable def push {K : Type v} [LinearOrder K] (f : K →o J) {i j : K}
    {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) : (Chains (f i) (f j)).obj d :=
  ((SimplicialThickening.functor f).map ⟨i⟩ ⟨j⟩).app d s

/-- The sets of the image of a chain under a monotone map are the images of its sets. -/
theorem push_obj {K : Type v} [LinearOrder K] (f : K →o J) {i j : K} {d : SimplexCategoryᵒᵖ}
    (s : (Chains i j).obj d) (k : Fin (d.unop.len + 1)) :
    ((push f s).obj k).I = f '' (s.obj k).I := rfl

/-- The image of a chain under a monotone map that omits `c` avoids `c`. -/
theorem push_mem_avoid {K : Type v} [LinearOrder K] (f : K →o J) (c : J) (hc : ∀ k, f k ≠ c)
    {i j : K} {d : SimplexCategoryᵒᵖ} (s : (Chains i j).obj d) :
    push f s ∈ (avoid c (f i) (f j)).obj d := by
  rintro k ⟨x, -, hx⟩
  exact hc x hx

/-- The part up to `c` of a path from `a` to `b`, for `a ≤ c`: the elements of the path that are
at most `c`, together with `c`. -/
def cutLeftFunctor (a b c : J) (hac : a ≤ c) :
    (SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) ⥤
      (SimplicialThickening.mk a ⟶ SimplicialThickening.mk c) where
  obj I :=
    { I := {x | x ∈ I.I ∧ x ≤ c} ∪ {c}
      left := Or.inl ⟨I.left, hac⟩
      right := Or.inr rfl
      left_le := fun k hk => by
        rcases hk with hk | rfl
        · exact I.left_le k hk.1
        · exact hac
      le_right := fun k hk => by
        rcases hk with hk | rfl
        · exact hk.2
        · exact le_rfl }
  map f := ⟨⟨⟨Set.union_subset_union (fun _ hx => ⟨f.1.1.1 hx.1, hx.2⟩) subset_rfl⟩⟩⟩

/-- The part from `c` on of a path from `a` to `b`, for `c ≤ b`: the elements of the path that
are at least `c`, together with `c`. -/
def cutRightFunctor (a b c : J) (hcb : c ≤ b) :
    (SimplicialThickening.mk a ⟶ SimplicialThickening.mk b) ⥤
      (SimplicialThickening.mk c ⟶ SimplicialThickening.mk b) where
  obj I :=
    { I := {x | x ∈ I.I ∧ c ≤ x} ∪ {c}
      left := Or.inr rfl
      right := Or.inl ⟨I.right, hcb⟩
      left_le := fun k hk => by
        rcases hk with hk | rfl
        · exact hk.2
        · exact le_rfl
      le_right := fun k hk => by
        rcases hk with hk | rfl
        · exact I.le_right k hk.1
        · exact hcb }
  map f := ⟨⟨⟨Set.union_subset_union (fun _ hx => ⟨f.1.1.1 hx.1, hx.2⟩) subset_rfl⟩⟩⟩

/-- The part up to `c` of a chain of paths from `a` to `b`. -/
def cutLeft {a b : J} (c : J) (hac : a ≤ c) {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    (Chains a c).obj d :=
  s ⋙ cutLeftFunctor a b c hac

/-- The part from `c` on of a chain of paths from `a` to `b`. -/
def cutRight {a b : J} (c : J) (hcb : c ≤ b) {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    (Chains c b).obj d :=
  s ⋙ cutRightFunctor a b c hcb

/-- The sets of the part up to `c` of a chain. -/
theorem cutLeft_obj {a b : J} (c : J) (hac : a ≤ c) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) (i : Fin (d.unop.len + 1)) :
    ((cutLeft c hac s).obj i).I = {x | x ∈ (s.obj i).I ∧ x ≤ c} ∪ {c} := rfl

/-- The sets of the part from `c` on of a chain. -/
theorem cutRight_obj {a b : J} (c : J) (hcb : c ≤ b) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) (i : Fin (d.unop.len + 1)) :
    ((cutRight c hcb s).obj i).I = {x | x ∈ (s.obj i).I ∧ c ≤ x} ∪ {c} := rfl

/-- A chain of paths that passes through `c` is the composite of its two halves. -/
theorem comp_cutLeft_cutRight {a b c : J} (hac : a ≤ c) (hcb : c ≤ b) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) (hs : s ∈ (through c a b).obj d) :
    comp (cutLeft c hac s) (cutRight c hcb s) = s := by
  refine ext fun i => ?_
  rw [comp_obj, cutLeft_obj, cutRight_obj]
  ext x
  constructor
  · rintro ((⟨hx, -⟩ | rfl) | (⟨hx, -⟩ | rfl))
    · exact hx
    · exact hs i
    · exact hx
    · exact hs i
  · intro hx
    rcases le_total x c with h | h
    · exact Or.inl (Or.inl ⟨hx, h⟩)
    · exact Or.inr (Or.inl ⟨hx, h⟩)

/-- The part up to `c` of a composite of a chain to `c` and a chain from `c` is the first
chain. -/
theorem cutLeft_comp {a c b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d)
    (t : (Chains c b).obj d) (hac : a ≤ c) : cutLeft c hac (comp s t) = s := by
  refine ext fun i => ?_
  rw [cutLeft_obj, comp_obj]
  ext x
  constructor
  · rintro (⟨hx | hx, hxc⟩ | rfl)
    · exact hx
    · have := (t.obj i).left_le x hx
      obtain rfl : x = c := le_antisymm hxc this
      exact (s.obj i).right
    · exact (s.obj i).right
  · intro hx
    exact Or.inl ⟨Or.inl hx, (s.obj i).le_right x hx⟩

/-- The part from `c` on of a composite of a chain to `c` and a chain from `c` is the second
chain. -/
theorem cutRight_comp {a c b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d)
    (t : (Chains c b).obj d) (hcb : c ≤ b) : cutRight c hcb (comp s t) = t := by
  refine ext fun i => ?_
  rw [cutRight_obj, comp_obj]
  ext x
  constructor
  · rintro (⟨hx | hx, hxc⟩ | rfl)
    · have := (s.obj i).le_right x hx
      obtain rfl : x = c := le_antisymm this hxc
      exact (t.obj i).left
    · exact hx
    · exact (t.obj i).left
  · intro hx
    exact Or.inl ⟨Or.inr hx, (t.obj i).left_le x hx⟩

/-- A composite of a chain to `c` and a chain from `c` passes through `c`. -/
theorem comp_mem_through {a c b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a c).obj d)
    (t : (Chains c b).obj d) : comp s t ∈ (through c a b).obj d :=
  fun i => Or.inl (s.obj i).right

/-- The identity chain is a left unit for the composition of chains. -/
theorem id_comp {a b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    comp (id a d) s = s := by
  refine ext fun i => ?_
  rw [comp_obj, id_obj]
  exact Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.2 (s.obj i).left)

/-- The identity chain is a right unit for the composition of chains. -/
theorem comp_id {a b : J} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d) :
    comp s (id b d) = s := by
  refine ext fun i => ?_
  rw [comp_obj, id_obj]
  exact Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.2 (s.obj i).right)

end Chains

/-! ### Diagrams -/

/-- A coherent diagram in the simplicial category `C` indexed by the linear order `J`, with the
objects `obj a`: maps from the chains of paths from `a` to `b` to the mapping object from
`obj a` to `obj b`, compatible with the simplicial operators, the identities and the
composition.  This is a simplicial functor from the simplicial thickening of `J` to `C` whose
objects are the `obj a`. -/
structure Diagram (obj : J → C) where
  /-- The value of the diagram on a chain of paths from `a` to `b`. -/
  app : ∀ (a b : J) (d : SimplexCategoryᵒᵖ), (Chains a b).obj d → (sHom (obj a) (obj b)).obj d
  app_map : ∀ (a b : J) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : (Chains a b).obj d),
    app a b d' ((Chains a b).map θ s) = (sHom (obj a) (obj b)).map θ (app a b d s)
  app_id : ∀ (a : J) (d : SimplexCategoryᵒᵖ), app a a d (Chains.id a d) = sId (obj a) d
  app_comp : ∀ (a c b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a c).obj d)
    (t : (Chains c b).obj d),
    app a b d (Chains.comp s t) = sComp (app a c d s) (app c b d t)

/-- The simplicial functor from the simplicial thickening of `J` defined by a coherent
diagram. -/
noncomputable def Diagram.toFunctor {obj : J → C} (F : Diagram obj) :
    EnrichedFunctor SSet.{v} (SimplicialThickening J) C where
  obj i := obj i.as
  map i j :=
    { app := fun d => ↾(F.app i.as j.as d)
      naturality := fun d d' θ => by
        ext s
        exact F.app_map i.as j.as θ s }
  map_id i := by
    ext d ⟨⟩
    exact F.app_id i.as d
  map_comp i j k := by
    ext d ⟨s, t⟩
    exact F.app_comp i.as j.as k.as d s t

/-- A coherent diagram indexed by the linear order `J` with the objects `obj a` that is
defined only on the chains of paths that avoid some element of `J` other than `z`.  The value
on a chain is given together with an element `c ≠ z` that the chain avoids, and does not depend
on this element.  A horn of the coherent nerve of `C` whose missing face is opposite to the
vertex `z` gives such a diagram. -/
structure HornDiagram (z : J) (obj : J → C) where
  /-- The value of the diagram on a chain of paths from `a` to `b` that avoids `c ≠ z`. -/
  app : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J), c ≠ z →
    s ∈ (Chains.avoid c a b).obj d → (sHom (obj a) (obj b)).obj d
  app_congr : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c c' : J)
    (hc : c ≠ z) (hc' : c' ≠ z) (h : s ∈ (Chains.avoid c a b).obj d)
    (h' : s ∈ (Chains.avoid c' a b).obj d), app a b d s c hc h = app a b d s c' hc' h'
  app_map : ∀ (a b : J) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : (Chains a b).obj d)
    (c : J) (hc : c ≠ z) (h : s ∈ (Chains.avoid c a b).obj d),
    app a b d' ((Chains a b).map θ s) c hc ((Chains.avoid c a b).map θ h) =
      (sHom (obj a) (obj b)).map θ (app a b d s c hc h)
  app_id : ∀ (a : J) (d : SimplexCategoryᵒᵖ) (c : J) (hc : c ≠ z)
    (h : Chains.id a d ∈ (Chains.avoid c a a).obj d),
    app a a d (Chains.id a d) c hc h = sId (obj a) d
  app_comp : ∀ (a e b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a e).obj d)
    (t : (Chains e b).obj d) (c : J) (hc : c ≠ z) (hs : s ∈ (Chains.avoid c a e).obj d)
    (ht : t ∈ (Chains.avoid c e b).obj d)
    (hst : Chains.comp s t ∈ (Chains.avoid c a b).obj d),
    app a b d (Chains.comp s t) c hc hst = sComp (app a e d s c hc hs) (app e b d t c hc ht)

/-- The restriction of the partial diagram `P` along a monotone map `f` that omits `c ≠ z` is
the simplicial functor `x`: for every chain of paths of the source of `f`, the value of `P` on
its image, with its source and target objects, is the value of `x` on the chain. -/
def HornDiagram.IsFace {z : J} {obj : J → C} (P : HornDiagram z obj) {K : Type v}
    [LinearOrder K] (f : K →o J) (c : J) (hc : c ≠ z) (hf : ∀ k, f k ≠ c)
    (x : EnrichedFunctor SSet.{v} (SimplicialThickening K) C) : Prop :=
  ∀ (i j : K) (d : SimplexCategoryᵒᵖ) (s : (Chains i j).obj d),
    (⟨obj (f i), obj (f j), P.app (f i) (f j) d (Chains.push f s) c hc
        (Chains.push_mem_avoid f c hf s)⟩ : Σ X Y : C, (sHom X Y).obj d) =
      ⟨x.obj ⟨i⟩, x.obj ⟨j⟩, (x.map ⟨i⟩ ⟨j⟩).app d s⟩

/-- The coherent diagram `F` extends the partial diagram `P`. -/
def Diagram.Extends {z : J} {obj : J → C} (F : Diagram obj) (P : HornDiagram z obj) : Prop :=
  ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J) (hc : c ≠ z)
    (h : s ∈ (Chains.avoid c a b).obj d), F.app a b d s = P.app a b d s c hc h

/-! ### Simplices over a morphism -/

variable {D : Type w} [Category D]

/-- All vertices of the simplex `x` of the mapping object from `X` to `Y` are morphisms whose
image under the functor `G` is `γ`. -/
def Over (G : C ⥤ D) {X Y : C} (γ : G.obj X ⟶ G.obj Y) {d : SimplexCategoryᵒᵖ}
    (x : (sHom X Y).obj d) : Prop :=
  ∀ i : Fin (d.unop.len + 1),
    G.map ((homEquiv' X Y).symm ((sHom X Y).map (SimplexCategory.const ⦋0⦌ d.unop i).op x)) = γ

/-- The morphism `e : X ⟶ Y` of a simplicial category is *strictly coCartesian* for a functor
`G` on the underlying category: for every object `Z`, every morphism `β` from `G Y` to `G Z`
and every dimension, composition with the constant simplex at `e` is a bijection from the
simplices of the mapping object from `Y` to `Z` over `β` to the simplices of the mapping
object from `X` to `Z` over `G e ≫ β`. -/
def IsStrictlyCoCartesian (G : C ⥤ D) {X Y : C} (e : X ⟶ Y) : Prop :=
  ∀ (Z : C) (β : G.obj Y ⟶ G.obj Z) (d : SimplexCategoryᵒᵖ) (x : (sHom X Z).obj d),
    Over G (G.map e ≫ β) x → ∃! y : (sHom Y Z).obj d, Over G β y ∧ sComp (constSimplex e d) y = x

end CoherentNerve
