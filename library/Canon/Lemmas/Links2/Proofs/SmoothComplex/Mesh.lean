import Canon.Lemmas.Links2.Proofs.SmoothComplex.Nondegenerate
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.IsMesh

/-!
# Meshes

A mesh, `Canon.IsMesh`, is a finite complex with an injective map to a 3-manifold that is smooth
near the polyhedron and has injective differentials along the faces.  Among the maps that are smooth
near the polyhedron these are the injective and nondegenerate maps of finite complexes,
`Published2.SmoothComplex.IsNondegenerate`.

## Main results

* `Published2.Links.SmoothComplex.isNondegenerateOn_iff`: a map that is smooth near a simplex is
  nondegenerate on it just when its differentials are injective on the directions of the simplex.
* `Published2.Links.SmoothComplex.isMesh_iff`.
-/

open Geometry Set
open scoped ContDiff Manifold Topology

namespace Published2.Links.SmoothComplex

open Published2.SmoothComplex

variable {E G H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [TopologicalSpace H] {I : ModelWithCorners ℝ G H} [TopologicalSpace M]
  [ChartedSpace H M]

/-- Two derivatives of a map to a manifold within a simplex agree on its directions. -/
theorem mfderiv_eq_of_mem_vectorSpan {f : E → M} {s : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) {L L' : E →L[ℝ] G}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, E) I f (convexHull ℝ (s : Set E)) x L)
    (hL' : HasMFDerivWithinAt 𝓘(ℝ, E) I f (convexHull ℝ (s : Set E)) x L') {w : E}
    (hw : w ∈ vectorSpan ℝ (s : Set E)) : L w = L' w :=
  eq_of_mem_vectorSpan hx (hL.2.mono fun y hy => ⟨hy, mem_range_self y⟩)
    (hL'.2.mono fun y hy => ⟨hy, mem_range_self y⟩) hw

/-- A map of class `C^r`, `r ≥ 1`, near a simplex is nondegenerate on it just when its differentials
are injective on the directions of the simplex. -/
theorem isNondegenerateOn_iff {r : WithTop ℕ∞} [IsManifold I r M] (hr : 1 ≤ r) {f : E → M}
    {s : Finset E} (hf : ∀ x ∈ convexHull ℝ (s : Set E), ContMDiffAt 𝓘(ℝ, E) I r f x) :
    IsNondegenerateOn I r f s ↔ ∀ x ∈ convexHull ℝ (s : Set E), ∀ w ∈ vectorSpan ℝ (s : Set E),
      mfderiv 𝓘(ℝ, E) I f x w = 0 → w = 0 := by
  have hd {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) :
      HasMFDerivWithinAt 𝓘(ℝ, E) I f (convexHull ℝ (s : Set E)) x (mfderiv 𝓘(ℝ, E) I f x) :=
    ((hf x hx).mdifferentiableAt (one_pos.trans_le hr).ne').hasMFDerivAt.hasMFDerivWithinAt
  refine ⟨fun h x hx w hw => h.2.2 x hx _ (hd hx) w hw, fun h => ⟨hr, fun x hx =>
    (hf x hx).contMDiffWithinAt, fun x hx L hL w hw h0 => h x hx w hw ?_⟩⟩
  exact (mfderiv_eq_of_mem_vectorSpan hx (hd hx) hL hw).trans h0

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- **A mesh in a 3-manifold is a finite complex with an injective and nondegenerate smooth map that
is smooth on a neighbourhood of the polyhedron.** -/
theorem isMesh_iff {K : SimplicialComplex ℝ E} {f : E → N} :
    Canon.IsMesh K f ↔ K.faces.Finite ∧ InjOn f K.space ∧ IsNondegenerate (𝓡 3) ∞ K f ∧
      ∃ U, IsOpen U ∧ K.space ⊆ U ∧ ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ f U := by
  have key (h : ∃ U, IsOpen U ∧ K.space ⊆ U ∧ ContMDiffOn 𝓘(ℝ, E) (𝓡 3) ∞ f U) :
      IsNondegenerate (𝓡 3) ∞ K f ↔ ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
        ∀ w ∈ vectorSpan ℝ (s : Set E), mfderiv 𝓘(ℝ, E) (𝓡 3) f x w = 0 → w = 0 := by
    obtain ⟨U, hU, hKU, hf⟩ := h
    exact forall₂_congr fun s hs => isNondegenerateOn_iff (mod_cast le_top) fun x hx =>
      hf.contMDiffAt (hU.mem_nhds (hKU (K.convexHull_subset_space hs hx)))
  exact ⟨fun h => ⟨h.finite, h.injOn, (key h.contMDiffOn).2 h.injective_mfderiv, h.contMDiffOn⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.2, (key h.2.2.2).1 h.2.2.1⟩⟩

end Published2.Links.SmoothComplex
