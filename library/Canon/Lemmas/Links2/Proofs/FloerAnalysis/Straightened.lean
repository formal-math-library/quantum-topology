import Canon.Lemmas.FloerAnalysis.CPT.Setting
import Canon.Published2.Submanifold.SliceChart

/-!
# Charts in which a subset is a linear subspace

The compactness theory of holomorphic strips uses charts of a manifold with values in a normed space
in which a subset becomes a linear subspace. If the normed space has finite dimension, these are the
official slice charts, read in linear coordinates in which the subspace is a coordinate plane.

## Main results

* `Published2.Links.FloerAnalysis.isStraightened_iff_isSliceChart`: the charts of the proofs are the
  official slice charts, for all coordinates in which the subspace is a coordinate plane.
* `Published2.Links.FloerAnalysis.exists_coordinates`: there are such coordinates for every subspace
  of a space of finite dimension.
* `Published2.Links.FloerAnalysis.exists_chartedSpace`: a manifold with charts in a normed space has
  the same smooth structure with charts in `ℝⁿ`.
-/

open Set Module
open scoped Manifold ContDiff

namespace Published2.Links.FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {n k : ℕ}

/-- **Slice charts.** Let `X` be a manifold with charts in the normed space `E`, and also with
charts in `ℝⁿ`, for the same smooth structure, and let `A : E ≃ ℝⁿ` be linear coordinates in which
the subspace `L` is the coordinate plane of the first `k` coordinates. A chart `φ` sends the points
of the subset `T`, and these alone, into `L`, if and only if `φ` read in these coordinates is a
slice chart of dimension `k` for `T`. -/
theorem isStraightened_iff_isSliceChart [IsManifold 𝓘(ℝ, E) ∞ X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    (hE : ContMDiff 𝓘(ℝ, E) (𝓡 n) ∞ (id : X → X)) (hn : ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ (id : X → X))
    {L : Submodule ℝ E} (A : E ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : ∀ v, v ∈ L ↔ ∀ i : Fin n, k ≤ i → A v i = 0) (φ : OpenPartialHomeomorph X E) (T : Set X) :
    _root_.FloerAnalysis.IsStraightened φ L T ↔
      Submanifold.IsSliceChart (φ.transHomeomorph A.toHomeomorph) T {i | k ≤ i} := by
  have hA₁ : ContMDiff 𝓘(ℝ, E) (𝓡 n) ∞ A := A.contDiff.contMDiff
  have hA₂ : ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ A.symm := A.symm.contDiff.contMDiff
  have h : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X ↔
      φ.transHomeomorph A.toHomeomorph ∈ IsManifold.maximalAtlas (𝓡 n) ∞ X := by
    rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn, IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨hA₁.comp_contMDiffOn (h₁.comp hn.contMDiffOn fun x hx => hx), ?_⟩
      exact hE.comp_contMDiffOn (h₂.comp hA₂.contMDiffOn fun x hx => hx)
    · rintro ⟨h₁, h₂⟩
      constructor
      · refine (hA₂.comp_contMDiffOn (h₁.comp hE.contMDiffOn fun x hx => hx)).congr fun x hx => ?_
        exact (A.symm_apply_apply _).symm
      · refine (hn.comp_contMDiffOn (h₂.comp hA₁.contMDiffOn fun x hx => ?_)).congr fun x hx => ?_
        · simpa using hx
        · simp
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h.1 h₁, fun x hx => (h₂ x hx).trans (hA _)⟩,
    fun ⟨h₁, h₂⟩ => ⟨h.2 h₁, fun x hx => (h₂ x hx).trans (hA _).symm⟩⟩

/-- A subspace of dimension `k` of a normed space of dimension `n` is the coordinate plane of the
first `k` coordinates in suitable linear coordinates. -/
theorem exists_coordinates [FiniteDimensional ℝ E] (L : Submodule ℝ E) :
    ∃ A : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)),
      ∀ v, v ∈ L ↔ ∀ i : Fin (finrank ℝ E), finrank ℝ L ≤ i → A v i = 0 := by
  obtain ⟨C, hC⟩ := L.exists_isCompl
  let b := ((finBasis ℝ L).prod (finBasis ℝ C)).map (L.prodEquivOfIsCompl C hC)
  let e := finSumFinEquiv.trans (finCongr (Submodule.finrank_add_eq_of_isCompl hC))
  refine ⟨(b.reindex e).equivFun.toContinuousLinearEquiv.trans (EuclideanSpace.equiv _ ℝ).symm,
    fun v => ?_⟩
  have h (i : Fin (finrank ℝ E)) : ((b.reindex e).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv _ ℝ).symm) v i = b.repr v (e.symm i) := by
    simp
  have h' : v ∈ L ↔ ∀ c, b.repr v (Sum.inr c) = 0 := by
    rw [← Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero _ _ hC,
      ← (finBasis ℝ C).repr.map_eq_zero_iff, Finsupp.ext_iff]
    simp [b]
  rw [h', ← e.forall_congr_right]
  simp only [h, Equiv.symm_apply_apply, Sum.forall]
  simp [e]

/-- A manifold with charts in a normed space of dimension `n` has the same smooth structure with
charts in `ℝⁿ`. -/
theorem exists_chartedSpace [IsManifold 𝓘(ℝ, E) ∞ X] (A : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) X) (_ : IsManifold (𝓡 n) ∞ X),
      ContMDiff 𝓘(ℝ, E) (𝓡 n) ∞ (id : X → X) ∧ ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ (id : X → X) := by
  let c : ChartedSpace (EuclideanSpace ℝ (Fin n)) X :=
    { atlas := (fun φ => φ.transHomeomorph A.toHomeomorph) '' atlas E X
      chartAt x := (chartAt E x).transHomeomorph A.toHomeomorph
      mem_chart_source := mem_chart_source E
      chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas E x) }
  have hM : IsManifold (𝓡 n) ∞ X := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨φ', hφ', rfl⟩
    have h := contMDiffOn_iff_contDiffOn.1 (contMDiffOn_of_mem_contDiffGroupoid
      ((contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible hφ hφ'))
    refine (A.contDiff.comp_contDiffOn (h.comp A.symm.contDiff.contDiffOn fun v hv => ?_))
    simpa using hv
  have hA₁ : ContMDiff 𝓘(ℝ, E) (𝓡 n) ∞ A := A.contDiff.contMDiff
  have hA₂ : ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ A.symm := A.symm.contDiff.contMDiff
  refine ⟨c, hM, fun x => ?_, fun x => ?_⟩
  · have h : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ((chartAt E x).transHomeomorph A.toHomeomorph).symm
        ((chartAt E x).transHomeomorph A.toHomeomorph).target := contMDiffOn_chart_symm
    refine ((h.comp (hA₁.comp_contMDiffOn contMDiffOn_chart) fun y hy => ?_).congr
      fun y hy => ?_).contMDiffAt (chart_source_mem_nhds E x)
    · simpa using (chartAt E x).map_source hy
    · simp [(chartAt E x).left_inv hy]
  · have h : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ((chartAt E x).transHomeomorph A.toHomeomorph) _ :=
      contMDiffOn_chart
    have h' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (chartAt E x).symm _ := contMDiffOn_chart_symm
    refine ((h'.comp (hA₂.comp_contMDiffOn h) fun y hy => ?_).congr
      fun y hy => ?_).contMDiffAt (chart_source_mem_nhds E x)
    · simpa using (chartAt E x).map_source hy
    · simp [(chartAt E x).left_inv hy]

end Published2.Links.FloerAnalysis
