import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Frames over a simplex

A frame over `Δ[n]` is a vertex `i` of `Δ[n]` with a dimension `m`.  A morphism to `(m', i')` is an
operator `⦋m'⦌ ⟶ ⦋m⦌` with an increasing family, indexed by `⦋m'⦌`, of paths from `i` to `i'`: the
Grothendieck construction of the simplicial thickening, read as a simplicial object in categories.
The vertex gives a map from the nerve of frames to the simplex, which has a section by the frames
of dimension zero and the full paths; the composite the other way is joined to the identity by
transformations that fix the vertices.

## Main definitions

* `InfinityCat.Frame n`: the category of frames, with `Frame.map`.
* `InfinityCat.Frame.toSimplex`, `InfinityCat.Frame.fromSimplex`: the projection and its section.
* `InfinityCat.Frame.collapse`, `InfinityCat.Frame.extend`, with `Frame.extendToId` and
  `Frame.extendToCollapse`.
-/

universe w w'

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

/-- A vertex of `Δ[n]` with a dimension. -/
structure Frame (n : ℕ) : Type w where
  /-- The dimension. -/
  len : SimplexCategory
  /-- The vertex. -/
  index : Fin (n + 1)

namespace Frame

variable {n k : ℕ}

/-- An operator and an increasing family of paths between the vertices. -/
structure Hom (x y : Frame.{w} n) where
  /-- The operator. -/
  operator : y.len ⟶ x.len
  /-- The paths. -/
  path : Fin (y.len.len + 1) → Set (Fin (n + 1))
  monotone : Monotone path
  left_mem : ∀ t, x.index ∈ path t
  right_mem : ∀ t, y.index ∈ path t
  subset_Icc : ∀ t, path t ⊆ Set.Icc x.index y.index

/-- A morphism of frames goes up. -/
theorem Hom.le {x y : Frame.{w} n} (f : Hom x y) : x.index ≤ y.index :=
  (f.subset_Icc 0 (f.right_mem 0)).1

/-- Morphisms are given by the operator and the paths. -/
@[ext]
theorem Hom.ext' {x y : Frame.{w} n} {f g : Hom x y} (h : f.operator = g.operator)
    (h' : f.path = g.path) : f = g := by
  cases f
  cases g
  subst h h'
  rfl

instance category : Category.{0} (Frame.{w} n) where
  Hom := Hom
  id x :=
    { operator := 𝟙 _
      path := fun _ => {x.index}
      monotone := fun _ _ _ => le_rfl
      left_mem := fun _ => rfl
      right_mem := fun _ => rfl
      subset_Icc := fun _ _ h => by
        rw [Set.mem_singleton_iff.1 h]
        exact ⟨le_rfl, le_rfl⟩ }
  comp {x y z} f g :=
    { operator := g.operator ≫ f.operator
      path := fun t => f.path (g.operator.toOrderHom t) ∪ g.path t
      monotone := fun s t h =>
        Set.union_subset_union (f.monotone (g.operator.toOrderHom.monotone h)) (g.monotone h)
      left_mem := fun _ => Or.inl (f.left_mem _)
      right_mem := fun _ => Or.inr (g.right_mem _)
      subset_Icc := fun t => Set.union_subset
        ((f.subset_Icc _).trans (Set.Icc_subset_Icc le_rfl g.le))
        ((g.subset_Icc t).trans (Set.Icc_subset_Icc f.le le_rfl)) }
  id_comp f := Hom.ext' (Category.comp_id _) (funext fun t =>
    Set.union_eq_right.2 (Set.singleton_subset_iff.2 (f.left_mem t)))
  comp_id f := Hom.ext' (Category.id_comp _) (funext fun t =>
    Set.union_eq_left.2 (Set.singleton_subset_iff.2 (f.right_mem t)))
  assoc f g h := Hom.ext' (Category.assoc _ _ _).symm (funext fun _ => Set.union_assoc _ _ _)

/-- Morphisms of the category are given by the operator and the paths. -/
theorem hom_ext {x y : Frame.{w} n} {f g : x ⟶ y} (h : f.operator = g.operator)
    (h' : ∀ t, f.path t = g.path t) : f = g :=
  Hom.ext' h (funext h')

/-- A monotone map of vertices gives a functor of frames. -/
def map (α : Fin (k + 1) →o Fin (n + 1)) : Frame.{w} k ⥤ Frame.{w} n where
  obj x := ⟨x.len, α x.index⟩
  map f :=
    { operator := f.operator
      path := fun t => α '' f.path t
      monotone := fun _ _ h => Set.image_mono (f.monotone h)
      left_mem := fun t => Set.mem_image_of_mem α (f.left_mem t)
      right_mem := fun t => Set.mem_image_of_mem α (f.right_mem t)
      subset_Icc := fun t _ ⟨_, ha, hb⟩ =>
        hb ▸ ⟨α.monotone (f.subset_Icc t ha).1, α.monotone (f.subset_Icc t ha).2⟩ }
  map_id _ := hom_ext rfl fun _ => Set.image_singleton
  map_comp _ _ := hom_ext rfl fun _ => Set.image_union _ _ _

/-- The identity of vertices gives the identity functor. -/
theorem map_id : map.{w} (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
    heq_of_eq (hom_ext rfl fun _ => Set.image_id _)

/-- Composites of monotone maps give composite functors. -/
theorem map_comp {l : ℕ} (α : Fin (k + 1) →o Fin (n + 1)) (β : Fin (l + 1) →o Fin (k + 1)) :
    map.{w} (α.comp β) = map β ⋙ map α :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
    heq_of_eq (hom_ext rfl fun _ => Set.image_comp α β _)

/-- The vertex of a frame. -/
def indexFunctor (n : ℕ) : Frame.{w} n ⥤ Fin (n + 1) where
  obj x := x.index
  map f := homOfLE (Hom.le f)

/-- The edges that fix the vertex. -/
def fixesIndex (n : ℕ) : MorphismProperty (Frame.{w} n) :=
  fun x y _ => x.index = y.index

/-- The projection of the nerve of frames to the simplex. -/
def toSimplex (n : ℕ) : nerve (Frame.{w} n) ⟶ Δ[n] where
  app _ := ↾fun c => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun a => (c.obj a).index, fun _ _ h => Hom.le (c.map (homOfLE h))⟩)
  naturality _ _ _ := rfl

/-- The frame of dimension zero at a vertex and the full paths between them. -/
def fullPath (n : ℕ) : Fin (n + 1) ⥤ Frame.{w} n where
  obj i := ⟨⦋0⦌, i⟩
  map {i j} h :=
    { operator := 𝟙 _
      path := fun _ => Set.Icc i j
      monotone := fun _ _ _ => le_rfl
      left_mem := fun _ => ⟨le_rfl, leOfHom h⟩
      right_mem := fun _ => ⟨leOfHom h, le_rfl⟩
      subset_Icc := fun _ => subset_rfl }
  map_id i := hom_ext rfl fun _ => Set.Icc_self i
  map_comp f g := hom_ext (Category.comp_id _).symm fun _ =>
    (Set.Icc_union_Icc_eq_Icc (leOfHom f) (leOfHom g)).symm

/-- The section of the projection. -/
def fromSimplex (n : ℕ) : (Δ[n] : SSet.{w}) ⟶ nerve (Frame.{w} n) where
  app _ := ↾fun x => (SSet.stdSimplex.asOrderHom x).monotone.functor ⋙ fullPath n
  naturality _ _ _ := rfl

/-- The section is a section. -/
theorem fromSimplex_toSimplex (n : ℕ) : fromSimplex.{w} n ≫ toSimplex n = 𝟙 _ := by
  refine SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine stdSimplex.objEquiv.injective ?_
  ext a : 3
  rfl

/-- The collapse to dimension zero. -/
def collapse (n : ℕ) : Frame.{w} n ⥤ Frame.{w} n := indexFunctor n ⋙ fullPath n

/-- The projection followed by the section is the nerve of the collapse. -/
theorem toSimplex_fromSimplex (n : ℕ) :
    toSimplex.{w} n ≫ fromSimplex n = nerveMap (collapse n) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_
  refine congrArg (· ⋙ fullPath n) (?_ : _ = (c : ComposableArrows _ _) ⋙ indexFunctor n)
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _

/-- An operator extended by the last vertex. -/
def extendOperator {a b : SimplexCategory} (θ : a ⟶ b) : ⦋a.len + 1⦌ ⟶ ⦋b.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (motive := fun _ => Fin (b.len + 1 + 1)) (Fin.last _)
        fun t => (θ.toOrderHom t).castSucc
      monotone' := fun s t h => by
        induction t using Fin.lastCases with
        | last => simp [Fin.le_last]
        | cast t =>
          induction s using Fin.lastCases with
          | last => exact absurd h (not_le_of_gt (Fin.castSucc_lt_last t))
          | cast s =>
            simpa using θ.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 h) }

/-- The extended operator on an old vertex. -/
theorem extendOperator_castSucc {a b : SimplexCategory} (θ : a ⟶ b) (t : Fin (a.len + 1)) :
    (extendOperator θ).toOrderHom t.castSucc = (θ.toOrderHom t).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (b.len + 1 + 1)) t

/-- The extended operator at the last vertex. -/
theorem extendOperator_last {a b : SimplexCategory} (θ : a ⟶ b) :
    (extendOperator θ).toOrderHom (Fin.last _) = Fin.last _ :=
  Fin.lastCases_last (motive := fun _ => Fin (b.len + 1 + 1))

/-- The paths extended by the full path. -/
def extendPath {x y : Frame.{w} n} (f : x ⟶ y) : Fin (y.len.len + 1 + 1) → Set (Fin (n + 1)) :=
  Fin.lastCases (motive := fun _ => Set (Fin (n + 1))) (Set.Icc x.index y.index) f.path

/-- The extended paths on an old vertex. -/
theorem extendPath_castSucc {x y : Frame.{w} n} (f : x ⟶ y) (t : Fin (y.len.len + 1)) :
    extendPath f t.castSucc = f.path t :=
  Fin.lastCases_castSucc (motive := fun _ => Set (Fin (n + 1))) t

/-- The extended paths at the last vertex. -/
theorem extendPath_last {x y : Frame.{w} n} (f : x ⟶ y) :
    extendPath f (Fin.last _) = Set.Icc x.index y.index :=
  Fin.lastCases_last (motive := fun _ => Set (Fin (n + 1)))

/-- One more vertex, with the full path. -/
def extend (n : ℕ) : Frame.{w} n ⥤ Frame.{w} n where
  obj x := ⟨⦋x.len.len + 1⦌, x.index⟩
  map {x y} f :=
    { operator := extendOperator f.operator
      path := extendPath f
      monotone := fun s t h => by
        induction t using Fin.lastCases with
        | last =>
          induction s using Fin.lastCases with
          | last => exact le_rfl
          | cast s =>
            exact (extendPath_castSucc f s).trans_subset
              ((f.subset_Icc s).trans (extendPath_last f).ge)
        | cast t =>
          induction s using Fin.lastCases with
          | last => exact absurd h (not_le_of_gt (Fin.castSucc_lt_last t))
          | cast s =>
            exact (extendPath_castSucc f s).trans_subset
              ((f.monotone (Fin.castSucc_le_castSucc_iff.1 h)).trans (extendPath_castSucc f t).ge)
      left_mem := fun t => by
        induction t using Fin.lastCases with
        | last => exact (extendPath_last f).symm ▸ ⟨le_rfl, Hom.le (x := x) (y := y) f⟩
        | cast t => exact (extendPath_castSucc f t).symm ▸ f.left_mem t
      right_mem := fun t => by
        induction t using Fin.lastCases with
        | last => exact (extendPath_last f).symm ▸ ⟨Hom.le (x := x) (y := y) f, le_rfl⟩
        | cast t => exact (extendPath_castSucc f t).symm ▸ f.right_mem t
      subset_Icc := fun t => by
        induction t using Fin.lastCases with
        | last => exact (extendPath_last f).subset
        | cast t => exact (extendPath_castSucc f t).trans_subset (f.subset_Icc t) }
  map_id x := by
    refine hom_ext ?_ fun t => ?_
    · ext t : 3
      induction t using Fin.lastCases with
      | last => exact extendOperator_last _
      | cast t => exact extendOperator_castSucc _ t
    · induction t using Fin.lastCases with
      | last => exact (extendPath_last (𝟙 x)).trans (Set.Icc_self _)
      | cast t => exact extendPath_castSucc (𝟙 x) t
  map_comp {x y z} f g := by
    refine hom_ext ?_ fun t => ?_
    · ext t : 3
      induction t using Fin.lastCases with
      | last =>
        refine (extendOperator_last _).trans ?_
        exact (congrArg (extendOperator f.operator).toOrderHom (extendOperator_last _)).trans
          (extendOperator_last _) |>.symm
      | cast t =>
        refine (extendOperator_castSucc _ t).trans ?_
        exact (congrArg (extendOperator f.operator).toOrderHom (extendOperator_castSucc _ t)).trans
          (extendOperator_castSucc _ _) |>.symm
    · induction t using Fin.lastCases with
      | last =>
        refine (extendPath_last _).trans (Eq.symm ?_)
        refine (congrArg₂ (· ∪ ·) ((congrArg (extendPath f) (extendOperator_last _)).trans
          (extendPath_last f)) (extendPath_last g)).trans ?_
        exact Set.Icc_union_Icc_eq_Icc (Hom.le f) (Hom.le g)
      | cast t =>
        refine (extendPath_castSucc _ t).trans (Eq.symm ?_)
        exact congrArg₂ (· ∪ ·) ((congrArg (extendPath f) (extendOperator_castSucc _ _)).trans
          (extendPath_castSucc f _)) (extendPath_castSucc g t)

/-- Forgetting the added vertex. -/
def extendToId (n : ℕ) : extend.{w} n ⟶ 𝟭 _ where
  app x :=
    { operator := SimplexCategory.δ (Fin.last (x.len.len + 1))
      path := fun _ => {x.index}
      monotone := fun _ _ _ => le_rfl
      left_mem := fun _ => rfl
      right_mem := fun _ => rfl
      subset_Icc := fun _ _ h => by
        rw [Set.mem_singleton_iff.1 h]
        exact ⟨le_rfl, le_rfl⟩ }
  naturality x y f := by
    have h : ∀ (m : SimplexCategory) (t : Fin (m.len + 1)),
        (SimplexCategory.δ (Fin.last (m.len + 1))).toOrderHom t = t.castSucc := fun m t =>
      Fin.succAbove_last_apply t
    refine hom_ext ?_ fun t => ?_
    · ext t : 3
      exact (congrArg (extendOperator f.operator).toOrderHom (h _ t)).trans
        ((extendOperator_castSucc _ t).trans (h _ _).symm)
    · refine (congrArg (· ∪ ({y.index} : Set (Fin (n + 1))))
        ((congrArg (extendPath f) (h _ t)).trans (extendPath_castSucc f t))).trans ?_
      exact (Set.union_eq_left.2 (Set.singleton_subset_iff.2 (f.right_mem t))).trans
        (Set.union_eq_right.2 (Set.singleton_subset_iff.2 (f.left_mem t))).symm

/-- The added vertex. -/
def extendToCollapse (n : ℕ) : extend.{w} n ⟶ collapse n where
  app x :=
    { operator := SimplexCategory.const ⦋0⦌ ⦋x.len.len + 1⦌ (Fin.last _)
      path := fun _ => {x.index}
      monotone := fun _ _ _ => le_rfl
      left_mem := fun _ => rfl
      right_mem := fun _ => rfl
      subset_Icc := fun _ _ h => by
        rw [Set.mem_singleton_iff.1 h]
        exact ⟨le_rfl, le_rfl⟩ }
  naturality x y f := by
    refine hom_ext ?_ fun t => ?_
    · ext t : 3
      exact extendOperator_last f.operator
    · refine (congrArg (· ∪ ({y.index} : Set (Fin (n + 1)))) (extendPath_last f)).trans ?_
      have hx : x.index ∈ Set.Icc x.index y.index := ⟨le_rfl, Hom.le f⟩
      have hy : y.index ∈ Set.Icc x.index y.index := ⟨Hom.le f, le_rfl⟩
      exact (Set.union_eq_left.2 (Set.singleton_subset_iff.2 hy)).trans
        (Set.union_eq_right.2 (Set.singleton_subset_iff.2 hx)).symm

/-- The projection is natural in the simplex. -/
theorem nerveMap_map_toSimplex {k n : SimplexCategory} (α : k ⟶ n) :
    nerveMap (map.{w} α.toOrderHom) ≫ toSimplex n.len =
      toSimplex k.len ≫ SSet.stdSimplex.map α := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_
  refine stdSimplex.objEquiv.injective ?_
  ext a : 3
  rfl

end Frame

end InfinityCat
