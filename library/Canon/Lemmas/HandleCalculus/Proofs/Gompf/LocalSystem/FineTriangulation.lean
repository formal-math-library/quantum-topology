/-
Smooth triangulations of closed manifolds with small simplices.
-/
import Canon.Bridge.Proofs.SmithConjecture.Core.Subdivision
import Canon.Bridge.Proofs.Triangulation.PLEquiv

/-!
# Fine triangulations

A closed smooth manifold has smooth triangulations whose simplices are as small as one wishes: a
smooth complex that triangulates it is subdivided.

## Main results

* `HandleCalculus.Gompf.exists_isOfClass_forall_simplex`.
-/

open Set Topology AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- **Fine triangulations.**  Let each point of a closed manifold have a neighbourhood with a
property that passes to smaller sets.  Then the manifold has a smooth triangulation all of whose
simplices have the property. -/
theorem exists_isOfClass_forall_simplex {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]
    [BoundarylessManifold I M] {p : Set M → Prop} (hp : ∀ s t, s ⊆ t → p t → p s)
    (hx : ∀ x, ∃ U ∈ 𝓝 x, p U) :
    ∃ T : TriangulationB M, T.IsOfClass I ∞ ∧ ∀ s ∈ T.faces, p (T.simplex s) := by
  obtain ⟨m, K, h, hh, hcov⟩ := Canon.exists_isSmoothComplexIn_covering I (M := M) isCompact_univ
  choose U hU hpU using hx
  have hV : ∀ y : K.space, ∃ V, IsOpen V ∧ (y : Fin m → ℝ) ∈ V ∧ V ∩ K.space ⊆ h ⁻¹' U (h y) :=
    fun y => by
      obtain ⟨V, hV, hyV, h1⟩ := mem_nhdsWithin.1 (hh.continuousOn y y.2 (hU (h y)))
      exact ⟨V, hV, hyV, h1⟩
  choose V hVo hyV hVU using hV
  have hK : IsCompact K.space := hh.finite.isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨δ, hδ, hδV⟩ := lebesgue_number_lemma_of_metric hK hVo fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, hyV _⟩
  -- a fine subdivision
  obtain ⟨K', hfin, hsub, -, -, -, -, hdist⟩ := SmithConjecture.exists_symmetric_subdivision
    hh.finite (g := .refl ℝ _) one_pos (fun x => rfl) (mapsTo_id _) ∅ (S := ∅) finite_empty
    (half_pos hδ)
  have hh' := hh.of_isSubdivision hfin hsub
  obtain ⟨T, ι, hfaces, hT⟩ := hh'.exists_triangulation
  have hu : h '' K'.space = univ := by
    rw [hsub.space_eq]
    exact univ_subset_iff.1 (hcov.trans interior_subset)
  let e := T.homeo.trans ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ M))
  refine ⟨.ofHomeomorph T.complex e, TriangulationB.isOfClass_infty_of_isSmoothComplexIn hh'
    (ι := ι) (fun s hs => (hfaces s).1 hs) hT, fun s hs => ?_⟩
  have hs' := (hfaces s).1 hs
  obtain ⟨v, hv⟩ := K'.nonempty_of_mem_faces hs'
  have hv' : v ∈ convexHull ℝ ((s.map ι : Finset _) : Set (Fin m → ℝ)) := subset_convexHull ℝ _ hv
  obtain ⟨y, hy⟩ := hδV v (hsub.space_eq ▸ K'.convexHull_subset_space hs' hv')
  refine hp _ _ ?_ (hpU (h y))
  rintro _ ⟨x, hx, rfl⟩
  have hFx : ∑ i, x.1 i • ι i ∈ convexHull ℝ ((s.map ι : Finset _) : Set (Fin m → ℝ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hx.2 i hi, zero_smul]]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1.1 i)
      ((Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hx.2 i hi).trans hx.1.2)
      fun i hi => subset_convexHull ℝ _ (Finset.mem_map_of_mem ι hi)
  rw [show (TriangulationB.ofHomeomorph T.complex e).toHomeomorph x = _ from hT x]
  exact hVU y ⟨hy (Metric.mem_ball.2 ((hdist _ hs' _ hFx _ hv').trans_lt (half_lt_self hδ))),
    hsub.space_eq ▸ K'.convexHull_subset_space hs' hFx⟩

end HandleCalculus.Gompf
