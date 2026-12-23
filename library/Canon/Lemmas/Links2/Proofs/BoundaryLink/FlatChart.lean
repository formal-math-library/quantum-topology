/-
Embedded surfaces with boundary in 3-manifolds are flattened by charts of the manifold.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.InteriorFlatChart

/-!
# Flattening charts of embedded surfaces

Near each point of a smoothly embedded surface with boundary some chart of the surrounding
3-manifold carries the surface onto the closed half-plane `y₀ = 0`, `y₁ ≥ 0` and its boundary to
the edge `y₀ = y₁ = 0`.

## Main results

* `Published2.Links.BoundaryLink.exists_flat_chart`: the flattening chart.
-/

open Function Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace Published2.Links.BoundaryLink

/-- The linear coordinates `(u, t) ↦ (t, u₀, u₁)`. -/
def normalFirst : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q.2, q.1 0, q.1 1]
      invFun := fun w => (!₂[w 1, w 2], w 0)
      left_inv := fun q => by
        refine Prod.ext (PiLp.ext fun i => ?_) (by simp)
        fin_cases i <;> simp
      right_inv := fun w => by ext i; fin_cases i <;> simp
      map_add' := fun q q' => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp }

theorem normalFirst_apply (q : EuclideanSpace ℝ (Fin 2) × ℝ) :
    normalFirst q 0 = q.2 ∧ normalFirst q 1 = q.1 0 ∧ normalFirst q 2 = q.1 1 :=
  ⟨rfl, rfl, rfl⟩

variable {X M : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f : X → M}

/-- **Flattening charts.**  Let the surface `X` with boundary be smoothly embedded in the
3-manifold `M`.  At each point of the surface some chart of `M` carries the surface onto the
half-plane `y₀ = 0`, `y₁ ≥ 0`, and exactly the points of its boundary to the edge. -/
theorem exists_flat_chart (hf : IsEmbedding f) (hs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x)) (x : X) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, f x ∈ φ.source ∧
      (∀ y ∈ φ.source, y ∈ range f ↔ φ y 0 = 0 ∧ 0 ≤ φ y 1) ∧
      ∀ z, f z ∈ φ.source → (z ∈ (𝓡∂ 2).boundary X ↔ φ (f z) 1 = 0) := by
  obtain ⟨e, c, L, hxe, hxc, hc, hec, hL⟩ : ∃ (e : OpenPartialHomeomorph X (EuclideanHalfSpace 2))
      (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
      (L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)),
      x ∈ e.source ∧ f x ∈ c.source ∧ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
      (∀ z ∈ e.source, f z ∈ c.source) ∧ ∀ z ∈ e.source, c (f z) = L ((e z).1, 0) := by
    have h := HalfSpace.isImmersionAtOfComplement_of_injective_mfderiv ℝ (by simp) hs (hd x)
    refine ⟨h.domChart, h.codChart, h.equiv, h.mem_domChart_source, h.mem_codChart_source,
      h.codChart_mem_maximalAtlas, h.source_subset_preimage_source, fun z hz => ?_⟩
    have hz' : z ∈ (h.domChart.extend (𝓡∂ 2)).source := by
      rwa [OpenPartialHomeomorph.extend_source]
    have h1 := h.writtenInCharts ((h.domChart.extend (𝓡∂ 2)).map_source hz')
    simp only [comp_apply, (h.domChart.extend (𝓡∂ 2)).left_inv hz'] at h1
    exact h1
  -- open sets of the two ambient spaces that cut out the chart of the surface
  obtain ⟨N, hN, hNe⟩ := hf.isInducing.isOpen_iff.1 e.open_source
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 e.open_target
  have hpre : ∀ z, z ∈ e.source ↔ f z ∈ N := fun z => by rw [← hNe]; rfl
  have hpreU : ∀ u : EuclideanHalfSpace 2, u ∈ e.target ↔ u.1 ∈ U := fun u => by rw [← hUe]; rfl
  set V : Set (EuclideanSpace ℝ (Fin 3)) :=
    (c.target ∩ c.symm ⁻¹' N) ∩ {w | (L.symm w).1 ∈ U} with hVdef
  have hV : IsOpen V := (c.symm.isOpen_inter_preimage hN).inter
    (hU.preimage (continuous_fst.comp L.symm.continuous))
  have hxV : c (f x) ∈ V := by
    refine ⟨⟨c.map_source hxc, ?_⟩, ?_⟩
    · rw [mem_preimage, c.left_inv hxc]
      exact (hpre x).1 hxe
    · rw [mem_ofPred_eq, hL x hxe, L.symm_apply_apply]
      exact (hpreU _).1 (e.map_source hxe)
  obtain ⟨φ, hφ, hxφ, hφV⟩ := exists_mem_maximalAtlas_comp hc hV (fun w hw => hw.1.1) hxV
    (G := L.symm.trans normalFirst) (L.symm.trans normalFirst).contDiff.contDiffOn
    (L.symm.trans normalFirst).hasFDerivAt
  rw [c.left_inv hxc] at hxφ
  have key : ∀ z, f z ∈ φ.source → z ∈ e.source ∧ φ (f z) = normalFirst ((e z).1, 0) :=
    fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hφV _ hz
      have h4 : z ∈ e.source := by
        rw [hpre, ← c.left_inv h1]
        exact h2.1.2
      refine ⟨h4, h3.trans ?_⟩
      rw [hL z h4, ContinuousLinearEquiv.trans_apply, L.symm_apply_apply]
  refine ⟨φ, hφ, hxφ, fun y hy => ⟨?_, fun hy' => ?_⟩, fun z hz => ?_⟩
  · rintro ⟨z, rfl⟩
    rw [(key z hy).2]
    exact ⟨rfl, (e z).2⟩
  · obtain ⟨h1, h2, h3⟩ := hφV _ hy
    rw [h3] at hy'
    obtain ⟨u, hu⟩ : ∃ u, L u = c y := L.surjective _
    rw [ContinuousLinearEquiv.trans_apply, ← hu, L.symm_apply_apply] at hy'
    have hu2 : u.2 = 0 := hy'.1
    have hu1 : 0 ≤ u.1 0 := hy'.2
    have hue : (⟨u.1, hu1⟩ : EuclideanHalfSpace 2) ∈ e.target := by
      rw [hpreU]
      have h4 := h2.2
      rwa [mem_ofPred_eq, ← hu, L.symm_apply_apply] at h4
    refine ⟨e.symm ⟨u.1, hu1⟩, c.injOn (hec _ (e.map_target hue)) h1 ?_⟩
    rw [hL _ (e.map_target hue), e.right_inv hue, ← hu]
    exact congrArg L (Prod.ext rfl hu2.symm)
  · obtain ⟨h1, h2⟩ := key z hz
    rw [h2, ← ModelWithCorners.compl_interior, mem_compl_iff,
      show z ∈ (𝓡∂ 2).interior X ↔ 0 < (e z).1 0 from isInteriorPoint_iff_pos e h1, not_lt]
    exact ⟨fun h => le_antisymm h (e z).2, fun h => h.le⟩

end Published2.Links.BoundaryLink

end
