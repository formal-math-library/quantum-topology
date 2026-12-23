/-
The cells of a map of a triangulated space.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Bordism.CellCoordinates
import Canon.Lemmas.Triangulation.SimplexLocalHomology

/-!
# The cells of a map of a triangulated space

A map `f` of a triangulated space to a space `X` sends each simplex of the triangulation to a
singular simplex of `X`.  So it factors through the space of these cells.
-/

open Set Function Topology AbstractSimplicialComplex

noncomputable section

namespace FurtherTheorems.StableTheory

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] {T : TriangulationB M} {j k : ℕ}

/-- The face of a simplex of a triangulation spanned by some of its vertices. -/
def subSimplex (s : T.Simplex k) {φ : Fin (j + 1) → Fin (k + 1)} (hφ : StrictMono φ) :
    T.Simplex j :=
  ⟨Finset.univ.map ⟨fun i => s.vertex (φ i), s.vertex.injective.comp hφ.injective⟩,
    (T.complex.isRelLowerSet_faces s.2.1).2 (fun v hv => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
      exact Finset.orderEmbOfFin_mem s.1 s.2.2 _) Finset.univ_nonempty.map, by simp⟩

/-- The vertices of the face. -/
theorem vertex_subSimplex (s : T.Simplex k) {φ : Fin (j + 1) → Fin (k + 1)} (hφ : StrictMono φ)
    (i : Fin (j + 1)) : (subSimplex s hφ).vertex i = s.vertex (φ i) :=
  (congrFun (Finset.orderEmbOfFin_unique (s := (subSimplex s hφ).1) (subSimplex s hφ).2.2
    (f := fun i => s.vertex (φ i)) (fun i => Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)
    (s.vertex.strictMono.comp hφ)) i).symm

/-- The face as a singular simplex. -/
theorem toSingular_subSimplex (s : T.Simplex k) {φ : Fin (j + 1) → Fin (k + 1)}
    (hφ : StrictMono φ) (t : stdSimplex ℝ (Fin (j + 1))) :
    (subSimplex s hφ).toSingular t = s.toSingular (stdSimplex.map φ t) := by
  have h : stdSimplex.map (subSimplex s hφ).vertex t =
      stdSimplex.map s.vertex (stdSimplex.map φ t) := by
    rw [stdSimplex.map_comp_apply]
    exact congrArg (fun g => stdSimplex.map g t) (funext (vertex_subSimplex s hφ))
  exact congrArg T.toHomeomorph (Subtype.ext
    (congrArg (fun z : stdSimplex ℝ (Fin T.numVertices) => (z : Fin T.numVertices → ℝ)) h))

/-- The cell of a face is the face of the cell. -/
theorem face_comp_toSingular (f : C(M, X)) (s : T.Simplex k) {φ : Fin (j + 1) → Fin (k + 1)}
    (hφ : StrictMono φ) : face (f.comp s.toSingular) φ = f.comp (subSimplex s hφ).toSingular :=
  ContinuousMap.ext fun t => congrArg f (toSingular_subSimplex s hφ t).symm

open Classical in
/-- The map to the space of cells: the coordinates of a point at a singular simplex come from the
simplices of the triangulation which are sent to it. -/
def cellMap (T : TriangulationB M) (f : C(M, X)) (x : M) : CoordSpace X := fun τ i =>
  ∑ u : T.Simplex τ.1, if f.comp u.toSingular = τ.2 then
    (∏ l, (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) (u.vertex l)) *
      (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) (u.vertex i) else 0

/-- The map to the space of cells is continuous. -/
theorem continuous_cellMap (T : TriangulationB M) (f : C(M, X)) : Continuous (cellMap T f) := by
  classical
  have h : ∀ v : Fin T.numVertices, Continuous fun x : M =>
      (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) v := fun v =>
    (continuous_apply v).comp (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)
  refine continuous_pi fun τ => continuous_pi fun i => continuous_finsetSum _ fun u _ => ?_
  by_cases hu : f.comp u.toSingular = τ.2
  · simp only [if_pos hu]
    exact (continuous_finsetProd _ fun l _ => h _).mul (h _)
  · simp only [if_neg hu]
    exact continuous_const

/-- **The map to the space of cells on a simplex of the triangulation** is the inclusion of the
cell. -/
theorem cellMap_toSingular (f : C(M, X)) (s : T.Simplex k) (t : stdSimplex ℝ (Fin (k + 1))) :
    cellMap T f (s.toSingular t) = coord (f.comp s.toSingular) t := by
  classical
  funext τ i
  have hy : ∀ v, (T.toHomeomorph.symm (s.toSingular t) : Fin T.numVertices → ℝ) v =
      (stdSimplex.map s.vertex t : Fin T.numVertices → ℝ) v := fun v => by
    rw [show s.toSingular t = T.toHomeomorph ⟨stdSimplex.map s.vertex t,
      T.complex.map_mem_realization s.vertex s.2.1 (Finset.orderEmbOfFin_mem _ _) t⟩ from rfl,
      Homeomorph.symm_apply_apply]
  have key : ∀ (φ : Fin (τ.1 + 1) → Fin (k + 1)) (hφ : StrictMono φ),
      (if StrictMono φ ∧ face (f.comp s.toSingular) φ = τ.2 then (∏ l, t (φ l)) * t (φ i) else 0) =
        if f.comp (subSimplex s hφ).toSingular = τ.2 then
          (∏ l, (T.toHomeomorph.symm (s.toSingular t) : Fin T.numVertices → ℝ)
            ((subSimplex s hφ).vertex l)) *
          (T.toHomeomorph.symm (s.toSingular t) : Fin T.numVertices → ℝ)
            ((subSimplex s hφ).vertex i) else 0 := fun φ hφ => by
    simp only [hφ, true_and, face_comp_toSingular, vertex_subSimplex, hy, s.map_vertex_apply]
  refine (Finset.sum_bij_ne_zero (fun φ _ h => subSimplex s (ite_ne_right_iff.1 h).1.1)
    (fun _ _ _ => Finset.mem_univ _)
    (fun φ _ hφ φ' _ hφ' h => funext fun l => s.vertex.injective ?_) (fun u _ hu => ?_)
    fun φ _ h => key φ _).symm
  · exact (vertex_subSimplex s (ite_ne_right_iff.1 hφ).1.1 l).symm.trans
      ((congrArg (fun u : T.Simplex τ.1 => u.vertex l) h).trans
        (vertex_subSimplex s (ite_ne_right_iff.1 hφ').1.1 l))
  · have hu1 : ∀ l, ∃ l', s.vertex l' = u.vertex l := fun l => by
      by_contra! hl
      refine hu ((ite_eq_right_iff.2 fun _ => ?_))
      rw [Finset.prod_eq_zero (Finset.mem_univ l), zero_mul]
      rw [hy]
      exact (map_mem_closedFace s.vertex (Finset.orderEmbOfFin_mem _ _) t).2 _ fun h => by
        obtain ⟨l', hl'⟩ := (Finset.range_orderEmbOfFin s.1 s.2.2) ▸ (Finset.mem_coe.2 h)
        exact hl l' hl'
    choose φ hφ using hu1
    have hφm : StrictMono φ := fun a b hab => s.vertex.lt_iff_lt.1 (by
      rw [hφ, hφ]
      exact u.vertex.strictMono hab)
    have hsub : subSimplex s hφm = u := Subtype.ext (Finset.coe_injective (by
      rw [← Finset.range_orderEmbOfFin _ (subSimplex s hφm).2.2,
        ← Finset.range_orderEmbOfFin _ u.2.2]
      exact congrArg range (funext fun l => (vertex_subSimplex s hφm l).trans (hφ l))))
    exact ⟨φ, Finset.mem_univ _, fun h => hu ((hsub ▸ key φ hφm).symm.trans h), hsub⟩

end FurtherTheorems.StableTheory
