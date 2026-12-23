/-
Charts that straighten a manifold with boundary in a manifold of the same dimension.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Embedded manifolds with boundary of full dimension

A smooth embedding of a manifold `W` with boundary in a manifold `M` of the same dimension without
boundary has the form of a half-space in suitable charts of `M`.

## Main result

* `Manifold.exists_mem_maximalAtlas_mem_range_iff`: the chart at a point of the image.
-/

open Set Function Filter Topology
open scoped ContDiff Manifold

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {W : Type*}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

/-- Let `j` be a smooth embedding of a manifold with boundary in a manifold of the same dimension.
Around the image of a point where the differential of `j` is invertible, there is a chart in which the
image of `j` is the half-space of non-negative first coordinate.  The chart is the inverse of a smooth
continuation of `j`, in the coordinates of a chart of the manifold with boundary. -/
theorem exists_mem_maximalAtlas_mem_range_iff {j : W → M} (hj : ContMDiff (𝓡∂ n) (𝓡 n) ∞ j)
    (hemb : IsEmbedding j) {w : W} (hw : Bijective (mfderiv (𝓡∂ n) (𝓡 n) j w)) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, j w ∈ e.source ∧
      ∀ y ∈ e.source, y ∈ range j ↔ 0 ≤ e y 0 := by
  set φ := extChartAt (𝓡∂ n) w with hφ
  set ψ := extChartAt (𝓡 n) (j w) with hψ
  have hφw : φ.symm (φ w) = w := extChartAt_to_inv w
  have hrange : range (𝓡∂ n) = {y | 0 ≤ y 0} := range_modelWithCornersEuclideanHalfSpace n
  have hφ0 (v : W) (hv : v ∈ φ.source) : 0 ≤ φ v 0 :=
    hrange.subset (extChartAt_target_subset_range w (φ.map_source hv))
  -- the map in charts, on the part of a neighbourhood in the half-space
  have hjψ : j ⁻¹' ψ.source ∈ 𝓝 w :=
    hj.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  have hpre : φ.target ∩ φ.symm ⁻¹' (j ⁻¹' ψ.source) ∈ 𝓝[range (𝓡∂ n)] φ w := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin w) ?_
    exact (continuousAt_extChartAt_symm w).continuousWithinAt.preimage_mem_nhdsWithin
      (by rwa [hφw])
  obtain ⟨U, hU, hUs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hpre
  rw [hrange] at hUs
  have hF : ContDiffOn ℝ ∞ (ψ ∘ j ∘ φ.symm) (U ∩ {y | 0 ≤ y 0}) :=
    ((contMDiffOn_extChartAt (x := j w)).comp (hj.comp_contMDiffOn
      ((contMDiffOn_extChartAt_symm w).mono fun q hq => (hUs hq).1)) fun q hq => by
        rw [← extChartAt_source (𝓡 n)]
        exact (hUs hq).2).contDiffOn
  obtain ⟨g, O, hO, hwO, hg, hgF⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (e := EuclideanSpace.single 0 1) (by simp) (a := 0)
    hF hU
  -- the continued map
  let β : EuclideanSpace ℝ (Fin n) → M := ψ.symm ∘ g
  have hβ {q} (hq : q ∈ O ∩ U) (h0 : 0 ≤ q 0) : β q = j (φ.symm q) := by
    refine (congrArg ψ.symm (hgF q hq.1 h0)).trans (ψ.left_inv (hUs ⟨hq.2, h0⟩).2)
  have hg0 : g (φ w) = ψ (j w) := by
    rw [hgF _ hwO (hφ0 w (mem_extChartAt_source w))]
    exact congrArg (ψ ∘ j) hφw
  have hβs : ∀ᶠ q in 𝓝 (φ w), ContMDiffAt (𝓡 n) (𝓡 n) ∞ β q := by
    have h1 : ∀ᶠ q in 𝓝 (φ w), g q ∈ ψ.target := by
      refine (hg.continuousOn.continuousAt (hO.mem_nhds hwO)).preimage_mem_nhds ?_
      rw [hg0]
      exact extChartAt_target_mem_nhds _
    filter_upwards [h1, hO.mem_nhds hwO] with q h1 h2
    exact ((contMDiffOn_extChartAt_symm _).contMDiffAt
      ((isOpen_extChartAt_target _).mem_nhds h1)).comp q
      (hg.contDiffAt (hO.mem_nhds h2)).contMDiffAt
  have hφc : ContinuousAt φ w := continuousAt_extChartAt w
  have hφs : ∀ᶠ v in 𝓝 w, v ∈ φ.source ∧ φ v ∈ O ∩ U :=
    inter_mem (extChartAt_source_mem_nhds w)
      (hφc.preimage_mem_nhds (inter_mem (hO.mem_nhds hwO) hU))
  have hev : j =ᶠ[𝓝 w] β ∘ φ := by
    filter_upwards [hφs] with v hv
    exact (congrArg j (φ.left_inv hv.1)).symm.trans (hβ hv.2 (hφ0 v hv.1)).symm
  have hbij : Bijective (mfderiv (𝓡 n) (𝓡 n) β (φ w)) := by
    obtain ⟨A, hA⟩ :=
      isInvertible_mfderiv_extChartAt (I := 𝓡∂ n) (mem_extChartAt_source (I := 𝓡∂ n) w)
    rw [hev.mfderiv_eq, mfderiv_comp w (hβs.self_of_nhds.mdifferentiableAt (by simp))
      ((contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)), ← hA] at hw
    exact (Bijective.of_comp_iff _ A.bijective).1 hw
  obtain ⟨Φ, hΦ, hβΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hβs hbij
  -- a neighbourhood on which the points of the range come from near `w`
  have hw' : {v | v ∈ φ.source ∧ φ v ∈ Φ.source ∩ (O ∩ U)} ∈ 𝓝 w :=
    inter_mem (extChartAt_source_mem_nhds w)
      (hφc.preimage_mem_nhds (inter_mem (Φ.open_source.mem_nhds hΦ)
        (inter_mem (hO.mem_nhds hwO) hU)))
  rw [hemb.isInducing.nhds_eq_comap] at hw'
  obtain ⟨V, hV, hVj⟩ := hw'
  have hΦw : Φ (φ w) = j w := (hβΦ hΦ).symm.trans hev.self_of_nhds.symm
  let e := Φ.toOpenPartialHomeomorph.symm
  have hes : j w ∈ e.source := hΦw ▸ Φ.map_source hΦ
  have hew : e (j w) = φ w := hΦw ▸ Φ.left_inv hΦ
  have hV' : V ∩ e ⁻¹' (O ∩ U) ∈ 𝓝 (j w) := by
    refine inter_mem hV ((e.continuousAt hes).preimage_mem_nhds ?_)
    rw [hew]
    exact inter_mem (hO.mem_nhds hwO) hU
  refine ⟨e.restr (interior (V ∩ e ⁻¹' (O ∩ U))), restr_mem_maximalAtlas _
    (e.mem_maximalAtlas_of_contMDiffOn Φ.contMDiffOn_invFun Φ.contMDiffOn_toFun) isOpen_interior,
    ?_, fun y hy => ?_⟩
  · rw [e.restr_source' _ isOpen_interior]
    exact ⟨hes, mem_interior_iff_mem_nhds.2 hV'⟩
  · rw [e.restr_source' _ isOpen_interior] at hy
    obtain ⟨hyV, hyO⟩ := interior_subset hy.2
    have hey : e y ∈ Φ.source := e.map_source hy.1
    have hΦy : Φ (e y) = y := e.left_inv hy.1
    change _ ↔ 0 ≤ e y 0
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨hv, hvΦ, hvO⟩ := hVj hyV
      have h1 : Φ (φ v) = j v := (hβΦ hvΦ).symm.trans
        ((hβ hvO (hφ0 v hv)).trans (congrArg j (φ.left_inv hv)))
      rw [Φ.injOn hey hvΦ (hΦy.trans h1.symm)]
      exact hφ0 v hv
    · intro h0
      exact ⟨_, (hβ hyO h0).symm.trans ((hβΦ hey).trans hΦy)⟩

end Manifold
