import Canon.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid

/-!
# The graph and the triangles of a simplicial complex, and their map to the realization

The graph of a simplicial complex has an edge from `v` to `w` when the two vertices lie in a common
simplex. In the geometric realization an edge becomes the homotopy class of the paths that run
inside a closed simplex from one vertex to the other; it does not depend on the simplex.
-/

universe u

open CategoryTheory

namespace Published2.QuiverEdgePathGroup.Simplicial

variable {V : Type u} (K : AbstractSimplicialComplex V)

/-- The vertices of a simplicial complex, as the vertices of its graph. -/
def OneSkeleton (_ : AbstractSimplicialComplex V) : Type u := V

/-- The graph of a simplicial complex has one edge from `v` to `w` when `v` and `w` lie in a common
simplex. -/
instance : Quiver.{0} (OneSkeleton K) where
  Hom v w := PLift (∃ s ∈ K.faces, v ∈ s ∧ w ∈ s)

/-- The edge from `v` to `w`, for two vertices of a simplex, as an edge path. -/
def edge {s : Finset V} (hs : s ∈ K.faces) {v w : V} (hv : v ∈ s) (hw : w ∈ s) :
    (Quiver.FreeGroupoid.of (OneSkeleton K)).obj v ⟶
      (Quiver.FreeGroupoid.of (OneSkeleton K)).obj w :=
  (Quiver.FreeGroupoid.of (OneSkeleton K)).map ⟨s, hs, hv, hw⟩

/-- The relation between edge paths given by the triangles of a simplicial complex: for three
vertices `u`, `v`, `w` of a simplex, the edge path from `u` through `v` to `w` is related to the
edge from `u` to `w`. -/
inductive Triangle : HomRel (Quiver.FreeGroupoid (OneSkeleton K))
  | mk {s : Finset V} (hs : s ∈ K.faces) {u v w : V} (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) :
      Triangle (edge K hs hu hv ≫ edge K hs hv hw) (edge K hs hu hw)

variable {K}

/-- The closed simplex of a face in the realization. -/
def simplexMap {s : Finset V} (hs : s ∈ K.faces) : C(stdSimplex ℝ s, K.realization) where
  toFun x := Quot.mk _ ⟨⟨s, hs⟩, x⟩
  continuous_toFun := continuous_quot_mk.comp
    (continuous_sigmaMk (σ := fun σ : K.faces => stdSimplex ℝ σ.1) (i := ⟨s, hs⟩))

theorem simplexMap_map {s t : Finset V} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (h : s ⊆ t)
    (x : stdSimplex ℝ s) :
    simplexMap ht (stdSimplex.map (Set.inclusion h) x) = simplexMap hs x := by
  classical
  refine (Quot.sound ⟨h, fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩).symm
  · have hv := FunOnFinite.linearMap_apply_apply ℝ ℝ (Set.inclusion h) (x : s → ℝ) w
    refine hv.trans (Finset.sum_eq_single_of_mem (f := (x : s → ℝ)) (⟨w.1, hw⟩ : s) ?_ ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    · intro i hi hne
      have hi' := congrArg Subtype.val (Finset.mem_filter.1 hi).2
      exact (hne (Subtype.ext hi')).elim
  · have hv := FunOnFinite.linearMap_apply_apply ℝ ℝ (Set.inclusion h) (x : s → ℝ) w
    refine hv.trans (Finset.sum_eq_zero fun i hi => absurd ?_ hw)
    have := (congrArg Subtype.val (Finset.mem_filter.1 hi).2)
    rw [← this]
    exact i.2

/-- The point of the realization at a vertex of the complex. -/
noncomputable def vertex (K : AbstractSimplicialComplex V) (v : V) : K.realization :=
  haveI := Classical.decEq V
  simplexMap (K.singleton_mem v) (stdSimplex.vertex ⟨v, Finset.mem_singleton_self v⟩)

theorem simplexMap_vertex [DecidableEq V] {s : Finset V} (hs : s ∈ K.faces) {v : V} (hv : v ∈ s) :
    simplexMap hs (stdSimplex.vertex ⟨v, hv⟩) = vertex K v := by
  have := simplexMap_map (K.singleton_mem v) hs (Finset.singleton_subset_iff.2 hv)
    (stdSimplex.vertex ⟨v, Finset.mem_singleton_self v⟩)
  rw [stdSimplex.map_vertex] at this
  refine this.trans ?_
  unfold vertex
  congr!

/-- A closed simplex of the realization, being convex, has one class of paths between two points. -/
theorem simplyConnected {s : Finset V} (hs : s ∈ K.faces) : SimplyConnectedSpace (stdSimplex ℝ s) :=
  haveI : Nonempty s := (K.isRelLowerSet_faces hs).1.coe_sort
  haveI := (convex_stdSimplex ℝ s).contractibleSpace ⟨_, (Classical.arbitrary (stdSimplex ℝ s)).2⟩
  inferInstance

section

variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [SimplyConnectedSpace A] [SimplyConnectedSpace B]

/-- For a map `f` from a simply connected space, the class of the images of the paths from `a` to
`b`. -/
noncomputable def imageClass (f : C(A, X)) {x y : X} (a b : A) (ha : f a = x) (hb : f b = y) :
    FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
    (((PathConnectedSpace.somePath a b).map f.continuous).cast ha.symm hb.symm))

theorem imageClass_eq (f : C(A, X)) {x y : X} {a b : A} (ha : f a = x) (hb : f b = y)
    (p : Path a b) :
    imageClass f a b ha hb = FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
      ((p.map f.continuous).cast ha.symm hb.symm)) := by
  subst ha hb
  exact (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).2
    ((SimplyConnectedSpace.paths_homotopic _ p).map f)

theorem imageClass_comp (f : C(A, X)) {x y z : X} {a b c : A} (ha : f a = x) (hb : f b = y)
    (hc : f c = z) :
    imageClass f a b ha hb ≫ imageClass f b c hb hc = imageClass f a c ha hc := by
  subst ha hb hc
  rw [imageClass_eq f rfl rfl
    ((PathConnectedSpace.somePath a b).trans (PathConnectedSpace.somePath b c))]
  exact (congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ f.continuous)).symm

theorem imageClass_comap (f : C(A, X)) (g : C(B, A)) {x y : X} {a b : B} (ha : f (g a) = x)
    (hb : f (g b) = y) :
    imageClass (f.comp g) a b ha hb = imageClass f (g a) (g b) ha hb := by
  subst ha hb
  rw [imageClass_eq f rfl rfl ((PathConnectedSpace.somePath a b).map g.continuous)]
  rfl

end

/-- The class of the paths that run inside a closed simplex from one vertex to another. -/
noncomputable def edgeClass {s : Finset V} (hs : s ∈ K.faces) {v w : V} (hv : v ∈ s) (hw : w ∈ s) :
    FundamentalGroupoid.mk (vertex K v) ⟶ FundamentalGroupoid.mk (vertex K w) :=
  haveI := Classical.decEq V
  haveI := simplyConnected hs
  imageClass (simplexMap hs) (stdSimplex.vertex ⟨v, hv⟩) (stdSimplex.vertex ⟨w, hw⟩)
    (simplexMap_vertex hs hv) (simplexMap_vertex hs hw)

theorem edgeClass_comp {s : Finset V} (hs : s ∈ K.faces) {u v w : V} (hu : u ∈ s) (hv : v ∈ s)
    (hw : w ∈ s) : edgeClass hs hu hv ≫ edgeClass hs hv hw = edgeClass hs hu hw :=
  haveI := simplyConnected hs
  imageClass_comp _ _ _ _

theorem edgeClass_of_subset {s t : Finset V} (hs : s ∈ K.faces) (ht : t ∈ K.faces) (h : s ⊆ t)
    {v w : V} (hv : v ∈ s) (hw : w ∈ s) :
    edgeClass hs hv hw = edgeClass ht (h hv) (h hw) := by
  classical
  have := simplyConnected hs
  have := simplyConnected ht
  let g : C(stdSimplex ℝ s, stdSimplex ℝ t) :=
    ⟨stdSimplex.map (Set.inclusion h), stdSimplex.continuous_map _⟩
  have hg : (simplexMap ht).comp g = simplexMap hs := ContinuousMap.ext (simplexMap_map hs ht h)
  unfold edgeClass
  simp only [← hg]
  rw [imageClass_comap]
  congr! 1
  · exact stdSimplex.map_vertex _ _
  · exact stdSimplex.map_vertex _ _

theorem edgeClass_eq {s t : Finset V} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {v w : V} (hv : v ∈ s)
    (hw : w ∈ s) (hv' : v ∈ t) (hw' : w ∈ t) : edgeClass hs hv hw = edgeClass ht hv' hw' := by
  classical
  have h1 : ({v, w} : Finset V) ⊆ s := by simp [Finset.insert_subset_iff, hv, hw]
  have h2 : ({v, w} : Finset V) ⊆ t := by simp [Finset.insert_subset_iff, hv', hw']
  have h3 : ({v, w} : Finset V) ∈ K.faces := (K.isRelLowerSet_faces hs).2 h1 (by simp)
  rw [← edgeClass_of_subset h3 hs h1 (by simp) (by simp),
    ← edgeClass_of_subset h3 ht h2 (by simp) (by simp)]

variable (K) in
/-- The map of the graph of a simplicial complex to its realization. -/
noncomputable def graphMap : OneSkeleton K ⥤q FundamentalGroupoid K.realization where
  obj v := FundamentalGroupoid.mk (vertex K v)
  map e := edgeClass e.down.choose_spec.1 e.down.choose_spec.2.1 e.down.choose_spec.2.2

theorem lift_graphMap_edge {s : Finset V} (hs : s ∈ K.faces) {v w : V} (hv : v ∈ s) (hw : w ∈ s) :
    (Quiver.FreeGroupoid.lift (graphMap K)).map (edge K hs hv hw) = edgeClass hs hv hw :=
  (Category.id_comp _).trans (edgeClass_eq _ _ _ _ _ _)

end Published2.QuiverEdgePathGroup.Simplicial
