/-
Characteristic maps of the simplices of a triangulation.
-/
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Published2.GeometricComplex.Barycentric
import Canon.Topology.PiecewiseLinear.LocallyFinite

/-!
# Characteristic maps of the simplices of a triangulation

A characteristic map describes a simplex of a triangulated space by its barycentric coordinates.
Here it is shown that every simplex has one, that it is an embedding, and that two of them differ by
a map of the vertices if an inner point of one simplex lies in the other.
-/

open Set Topology Geometry Geometry.SimplicialComplex

namespace Published2.NormalPosition

variable {X : Type*} [TopologicalSpace X] {E : Type*} {m n : ℕ}

/-- The barycentric coordinates of a point of the simplex with the vertices `v`, as a family of
weights on all points of the ambient space. -/
noncomputable def weights (v : Fin (n + 1) ↪ E) (x : stdSimplex ℝ (Fin (n + 1))) : E →₀ ℝ :=
  Finsupp.embDomain v (Finsupp.equivFunOnFinite.symm x)

/-- The weight of a vertex. -/
theorem weights_apply (v : Fin (n + 1) ↪ E) (x : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    weights v x (v i) = x i :=
  Finsupp.embDomain_apply_self _ _ _

/-- The weight of a point that is no vertex. -/
theorem weights_of_notMem (v : Fin (n + 1) ↪ E) (x : stdSimplex ℝ (Fin (n + 1))) {u : E}
    (hu : u ∉ range v) : weights v x u = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ hu

/-- The vertices of a simplex can be put in order. -/
theorem exists_map_eq_of_card {s : Finset E} (hs : s.card = n + 1) :
    ∃ v : Fin (n + 1) ↪ E, Finset.univ.map v = s :=
  ⟨(s.equivFinOfCardEq hs).symm.toEmbedding.trans (.subtype _), by
    ext u
    constructor
    · intro hu
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hu
      exact Subtype.prop _
    · exact fun hu => Finset.mem_map.2 ⟨s.equivFinOfCardEq hs ⟨u, hu⟩, Finset.mem_univ _, by simp⟩⟩

/-- A map of the vertices moves the weights. -/
theorem sum_map_smul [AddCommGroup E] [Module ℝ E] (f : Fin (m + 1) → Fin (n + 1))
    (v : Fin (n + 1) → E) (x : stdSimplex ℝ (Fin (m + 1))) :
    ∑ i, stdSimplex.map f x i • v i = ∑ j, x j • v (f j) := by
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ f]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
    rw [(Finset.mem_filter.1 hj).2]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {T : SpaceTriangulation X E}

/-- A point of a simplex is the combination of the vertices with its weights. -/
theorem weightedSum_weights (v : Fin (n + 1) ↪ E) (x : stdSimplex ℝ (Fin (n + 1))) :
    weightedSum E (weights v x) = ∑ i, x i • v i := by
  rw [weightedSum_eq_sum (s := Finset.univ.map v) fun u hu => weights_of_notMem v x fun ⟨i, hi⟩ =>
    hu (Finset.mem_map.2 ⟨i, Finset.mem_univ i, hi⟩), Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by rw [weights_apply]

/-- The weights of a point of a simplex of `K` are barycentric coordinates for `K`. -/
theorem weights_mem [DecidableEq E] {K : SimplicialComplex ℝ E} {v : Fin (n + 1) ↪ E}
    (hv : Finset.univ.map v ∈ K.faces) (x : stdSimplex ℝ (Fin (n + 1))) :
    weights v x ∈ (onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex).space := by
  refine (mem_space_onFinsupp _ _).2 ⟨_, hv, fun u => ?_, ?_, fun u hu => ?_⟩
  · by_cases hu : u ∈ range v
    · obtain ⟨i, rfl⟩ := hu
      rw [weights_apply]
      exact stdSimplex.zero_le x i
    · exact (weights_of_notMem v x hu).ge
  · rw [Finset.sum_map]
    simp only [weights_apply]
    exact stdSimplex.sum_eq_one x
  · exact weights_of_notMem v x fun ⟨i, hi⟩ => hu (Finset.mem_map.2 ⟨i, Finset.mem_univ i, hi⟩)

/-- A point has the same weights in all simplices that contain it. -/
theorem weights_eq {K : SimplicialComplex ℝ E} {v : Fin (n + 1) ↪ E} {w : Fin (m + 1) ↪ E}
    (hv : Finset.univ.map v ∈ K.faces) (hw : Finset.univ.map w ∈ K.faces)
    {x : stdSimplex ℝ (Fin (n + 1))} {y : stdSimplex ℝ (Fin (m + 1))}
    (h : ∑ i, x i • v i = ∑ j, y j • w j) : weights v x = weights w y := by
  classical
  exact injOn_weightedSum K (weights_mem hv x) (weights_mem hw y)
    (by rw [weightedSum_weights, weightedSum_weights, h])

/-- The weights of a point of a simplex are its barycentric coordinates, and it has no others. -/
theorem isBarycentric_iff {K : SimplicialComplex ℝ E} {v : Fin (n + 1) ↪ E}
    (hv : Finset.univ.map v ∈ K.faces) (x : stdSimplex ℝ (Fin (n + 1))) (w : E →₀ ℝ) :
    GeometricComplex.IsBarycentric K (∑ i, x i • v i) w ↔ w = weights v x := by
  classical
  have hsupp : ∀ {w : E →₀ ℝ}, ∀ u, u ∉ w.support → w u = 0 := fun _ => Finsupp.notMem_support_iff.1
  constructor
  · intro h
    refine injOn_weightedSum K ((mem_space_onFinsupp_iff_support _ _).2 ⟨h.nonneg,
      (coordSum_eq_sum hsupp).trans h.sum_eq_one, h.support_mem⟩) (weights_mem hv x) ?_
    rw [weightedSum_weights, weightedSum_eq_sum hsupp, h.sum_smul_eq]
  · rintro rfl
    obtain ⟨h0, h1, h2⟩ := (mem_space_onFinsupp_iff_support _ _).1 (weights_mem hv x)
    exact ⟨h2, h0, (coordSum_eq_sum hsupp).symm.trans h1,
      (weightedSum_eq_sum hsupp).symm.trans (weightedSum_weights v x)⟩

/-- A combination of the vertices of a simplex with weights lies in the simplex. -/
theorem sum_smul_mem_convexHull (v : Fin (n + 1) ↪ E) (x : stdSimplex ℝ (Fin (n + 1))) :
    ∑ i, x i • v i ∈ convexHull ℝ ((Finset.univ.map v : Finset E) : Set E) :=
  (convex_convexHull ℝ _).sum_mem (fun i _ => stdSimplex.zero_le x i) (stdSimplex.sum_eq_one x)
    fun i _ => subset_convexHull ℝ _ (by simp)

/-- Every point of a simplex is a combination of its vertices with weights. -/
theorem exists_sum_smul_eq {v : Fin (n + 1) ↪ E} {p : E}
    (hp : p ∈ convexHull ℝ ((Finset.univ.map v : Finset E) : Set E)) :
    ∃ x : stdSimplex ℝ (Fin (n + 1)), ∑ i, x i • v i = p := by
  obtain ⟨w, hw, hw1, hwp⟩ := Finset.mem_convexHull'.1 hp
  rw [Finset.sum_map] at hw1 hwp
  exact ⟨⟨fun i => w (v i), fun i => hw _ (Finset.mem_map_of_mem v (Finset.mem_univ i)), hw1⟩, hwp⟩

/-- The polyhedron of a complex lies continuously in the ambient space. -/
theorem continuous_coe (K : SimplicialComplex ℝ E) :
    Continuous fun y : K.Polyhedron => (y.1 : E) :=
  continuous_iSup_dom.2 fun _ => continuous_coinduced_dom.2 continuous_subtype_val

/-- The map of the standard simplex onto the simplex of `T` with the vertices `v`. -/
noncomputable def simplexMap (T : SpaceTriangulation X E) {v : Fin (n + 1) ↪ E}
    (hv : Finset.univ.map v ∈ T.complex.faces) (x : stdSimplex ℝ (Fin (n + 1))) : X :=
  T.homeo ⟨∑ i, x i • v i, convexHull_subset_space hv (sum_smul_mem_convexHull v x)⟩

/-- The point of the complex under a point of a simplex. -/
theorem symm_simplexMap {v : Fin (n + 1) ↪ E} (hv : Finset.univ.map v ∈ T.complex.faces)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    (T.homeo.symm (simplexMap T hv x)).1 = ∑ i, x i • v i :=
  congrArg Subtype.val (T.homeo.symm_apply_apply _)

/-- The map of a simplex is determined by the barycentric coordinates. -/
theorem eq_simplexMap {v : Fin (n + 1) ↪ E} (hv : Finset.univ.map v ∈ T.complex.faces)
    {τ : stdSimplex ℝ (Fin (n + 1)) → X} (h : ∀ x, (T.homeo.symm (τ x)).1 = ∑ i, x i • v i) :
    τ = simplexMap T hv :=
  funext fun x => T.homeo.symm.injective (Subtype.ext ((h x).trans (symm_simplexMap hv x).symm))

/-- The map of a simplex is continuous. -/
theorem continuous_simplexMap {v : Fin (n + 1) ↪ E} (hv : Finset.univ.map v ∈ T.complex.faces) :
    Continuous (simplexMap T hv) := by
  refine T.homeo.continuous.comp ?_
  have h : Continuous (Y := T.complex.Polyhedron)
      fun y : convexHull ℝ ((Finset.univ.map v : Finset E) : Set E) =>
        ⟨y.1, convexHull_subset_space hv y.2⟩ :=
    continuous_iSup_rng (i := (⟨_, hv⟩ : T.complex.faces)) continuous_coinduced_rng
  exact h.comp (Continuous.subtype_mk (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)
    (sum_smul_mem_convexHull v))

/-- A point of the space lies in at most one place of a simplex. -/
theorem injective_simplexMap {v : Fin (n + 1) ↪ E} (hv : Finset.univ.map v ∈ T.complex.faces) :
    Function.Injective (simplexMap T hv) := fun x y h => by
  have h' := weights_eq hv hv ((symm_simplexMap hv x).symm.trans (h ▸ symm_simplexMap hv y))
  refine stdSimplex.ext (funext fun i => ?_)
  rw [← weights_apply v, h', weights_apply]

/-- A simplex is embedded by its characteristic map. -/
theorem isEmbedding_simplexMap {v : Fin (n + 1) ↪ E} (hv : Finset.univ.map v ∈ T.complex.faces) :
    IsEmbedding (simplexMap T hv) := by
  have hval : Continuous fun p : X => (T.homeo.symm p).1 :=
    (continuous_coe T.complex).comp T.homeo.symm.continuous
  refine IsEmbedding.of_comp (continuous_simplexMap hv) hval ?_
  have hK : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  exact ((hval.comp (continuous_simplexMap hv)).isClosedEmbedding ((Subtype.val_injective.comp
    T.homeo.symm.injective).comp (injective_simplexMap hv))).isEmbedding

/-- The points of a simplex in the triangulated space. -/
theorem mem_range_simplexMap {v : Fin (n + 1) ↪ E} (hv : Finset.univ.map v ∈ T.complex.faces)
    {p : X} : p ∈ range (simplexMap T hv) ↔
      (T.homeo.symm p).1 ∈ convexHull ℝ ((Finset.univ.map v : Finset E) : Set E) := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [symm_simplexMap]
    exact sum_smul_mem_convexHull v x
  · intro h
    obtain ⟨x, hx⟩ := exists_sum_smul_eq h
    exact ⟨x, T.homeo.symm.injective (Subtype.ext ((symm_simplexMap hv x).trans hx))⟩

/-- The vertices of a face of a simplex. -/
theorem map_trans_mem {v : Fin (n + 1) ↪ E} (hv : Finset.univ.map v ∈ T.complex.faces)
    (f : Fin (m + 1) ↪ Fin (n + 1)) : Finset.univ.map (f.trans v) ∈ T.complex.faces :=
  T.complex.down_closed hv (fun u hu => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hu
    exact Finset.mem_map_of_mem v (Finset.mem_univ _)) (Finset.univ_nonempty.map)

/-- The restriction of the map of a simplex to a face is the map of this face. -/
theorem simplexMap_comp_map {v : Fin (n + 1) ↪ E} (hv : Finset.univ.map v ∈ T.complex.faces)
    (f : Fin (m + 1) ↪ Fin (n + 1)) :
    simplexMap T hv ∘ stdSimplex.map f = simplexMap T (map_trans_mem hv f) :=
  funext fun x => T.homeo.symm.injective (Subtype.ext (by
    rw [symm_simplexMap]
    exact (symm_simplexMap hv _).trans (sum_map_smul f v x)))

/-- A simplex of which an inner point lies in another simplex is a face of that simplex. -/
theorem exists_simplexMap_eq_comp {v : Fin (n + 1) ↪ E} (hv : Finset.univ.map v ∈ T.complex.faces)
    {w : Fin (m + 1) ↪ E} (hw : Finset.univ.map w ∈ T.complex.faces)
    {x : stdSimplex ℝ (Fin (m + 1))} (hx : ∀ j, x j ≠ 0)
    (h : simplexMap T hw x ∈ range (simplexMap T hv)) :
    ∃ f : Fin (m + 1) ↪ Fin (n + 1), w = f.trans v := by
  obtain ⟨y, hy⟩ := h
  have h' := weights_eq hv hw ((symm_simplexMap hv y).symm.trans (hy ▸ symm_simplexMap hw x))
  have hr : ∀ j, w j ∈ range v := fun j => by
    by_contra hj
    refine hx j ?_
    rw [← weights_apply w, ← h', weights_of_notMem v y hj]
  choose f hf using hr
  exact ⟨⟨f, fun i j hij => w.injective (by rw [← hf, ← hf, hij])⟩, by ext j; exact (hf j).symm⟩

end Published2.NormalPosition
