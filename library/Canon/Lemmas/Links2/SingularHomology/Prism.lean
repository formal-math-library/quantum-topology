import Canon.Published2.SingularHomology.Prism

/-!
# The simplices of a prism and the maps of standard simplices

The affine simplices of the prism `I × Δⁿ` are determined by their lists of vertices.  This file
gives their first vertices, their faces, and those that lie in the bottom and in the top.
-/

namespace Published2.SingularHomology

/-- The vertex `j` of the simplex with the list `t` of vertices, a vertex of the bottom. -/
theorem prismSimplex_vertex_of_fst_eq_zero {m n : ℕ} (t : Fin (m + 1) → Fin 2 × Fin (n + 1))
    {j : Fin (m + 1)} (h : (t j).1 = 0) :
    prismSimplex t (stdSimplex.vertex j) = (0, stdSimplex.vertex (t j).2) := by
  change (stdSimplexHomeomorphUnitInterval (stdSimplex.map _ _), stdSimplex.map _ _) = _
  rw [stdSimplex.map_vertex, stdSimplex.map_vertex, Function.comp_apply, Function.comp_apply, h]
  exact congrArg (Prod.mk · _) stdSimplexHomeomorphUnitInterval_zero

/-- All simplices into which the prism is cut start at the vertex `0` of the bottom. -/
theorem prismSimplex_vertices_vertex_zero {n : ℕ} (i : Fin (n + 1)) :
    prismSimplex (Prism.vertices (fun k : Fin (n + 1) => (0, k)) (fun k => (1, k)) i)
      (stdSimplex.vertex 0) = (0, stdSimplex.vertex 0) := by
  have h : Prism.vertices (fun k : Fin (n + 1) => ((0 : Fin 2), k)) (fun k => (1, k)) i 0 = (0, 0) := by
    simp [Prism.vertices]
  rw [prismSimplex_vertex_of_fst_eq_zero _ (congrArg Prod.fst h), h]

/-- For a homotopy `F` from `f` to `g` and a singular simplex `σ`, the images of all simplices into
which the prism is cut start at the image of the vertex `0` of `σ` under `f`. -/
theorem apply_vertex_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (F : f.Homotopy g) {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (i : Fin (n + 1)) :
    f (σ (stdSimplex.vertex 0)) =
      F.toContinuousMap.comp (((ContinuousMap.id unitInterval).prodMap σ).comp
        (prismSimplex (Prism.vertices (fun k => (0, k)) (fun k => (1, k)) i)))
        (stdSimplex.vertex 0) :=
  (F.apply_zero _).symm.trans
    (congrArg (fun p => F (p.1, σ p.2)) (prismSimplex_vertices_vertex_zero i).symm)

/-- An affine map of standard simplices given by a map `α` of the vertices, followed by the simplex
of the prism with the list `t`, is the simplex with the list `t ∘ α`. -/
theorem prismSimplex_comp {k m n : ℕ} (t : Fin (m + 1) → Fin 2 × Fin (n + 1))
    (α : Fin (k + 1) → Fin (m + 1)) :
    (prismSimplex t).comp ⟨stdSimplex.map α, stdSimplex.continuous_map α⟩ = prismSimplex (t ∘ α) :=
  ContinuousMap.ext fun s => Prod.ext
    (congrArg stdSimplexHomeomorphUnitInterval (stdSimplex.map_comp_apply α (Prod.fst ∘ t) s))
    (stdSimplex.map_comp_apply α (Prod.snd ∘ t) s)

/-- The map of prisms given by a map `α` of the vertices of the bases sends the simplex with the
list `t` to the simplex with the list of the images of the vertices. -/
theorem prodMap_comp_prismSimplex {k m n : ℕ} (t : Fin (m + 1) → Fin 2 × Fin (n + 1))
    (α : Fin (n + 1) → Fin (k + 1)) :
    ((ContinuousMap.id unitInterval).prodMap
      ⟨stdSimplex.map α, stdSimplex.continuous_map α⟩).comp (prismSimplex t) =
      prismSimplex (Prod.map id α ∘ t) :=
  ContinuousMap.ext fun s => Prod.ext rfl (stdSimplex.map_comp_apply (Prod.snd ∘ t) α s)

/-- The simplex whose vertices are those of the bottom is the inclusion of the bottom. -/
theorem prismSimplex_bottom (n : ℕ) :
    prismSimplex (fun k : Fin (n + 1) => (0, k)) = (ContinuousMap.const _ 0).prodMk (.id _) := by
  refine ContinuousMap.ext fun s => Prod.ext ?_ (stdSimplex.map_id_apply s)
  have h : stdSimplex.map (fun _ : Fin (n + 1) => (0 : Fin 2)) s = stdSimplex.vertex 0 := by
    ext j
    fin_cases j <;> simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact (congrArg stdSimplexHomeomorphUnitInterval h).trans stdSimplexHomeomorphUnitInterval_zero

/-- The simplex whose vertices are those of the top is the inclusion of the top. -/
theorem prismSimplex_top (n : ℕ) :
    prismSimplex (fun k : Fin (n + 1) => (1, k)) = (ContinuousMap.const _ 1).prodMk (.id _) := by
  refine ContinuousMap.ext fun s => Prod.ext ?_ (stdSimplex.map_id_apply s)
  have h : stdSimplex.map (fun _ : Fin (n + 1) => (1 : Fin 2)) s = stdSimplex.vertex 1 := by
    ext j
    fin_cases j <;> simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact (congrArg stdSimplexHomeomorphUnitInterval h).trans stdSimplexHomeomorphUnitInterval_one

end Published2.SingularHomology
