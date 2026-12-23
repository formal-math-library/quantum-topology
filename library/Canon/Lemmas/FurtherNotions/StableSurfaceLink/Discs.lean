/-
Small smooth discs on a surface.
-/
import Canon.Virtual.StableEquivalence
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Small smooth discs

Every neighbourhood of a point of a surface without boundary contains a smooth closed disc around
the point.

* `exists_isSmoothDisc_subset`: the disc in a given neighbourhood.
* `exists_isSmoothDisc_pair`: disjoint discs around two points, off a closed set.
-/

open scoped Manifold ContDiff Topology
open Set Module Virtual

namespace FurtherNotions.StableSurfaceLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Every neighbourhood of a point of a surface without boundary contains a smooth disc around the
point. -/
theorem exists_isSmoothDisc_subset [BoundarylessManifold I M] (hE : finrank ℝ E = 2) {x : M}
    {U : Set M} (hU : U ∈ 𝓝 x) : ∃ D ⊆ U, x ∈ D ∧ IsSmoothDisc I D := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E := .ofFinrankEq (by simp [hE])
  let e := extChartAt I x
  -- a ball of the plane whose image lies in the chart and in the neighbourhood
  have h1 : interior e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    Filter.inter_mem (isOpen_interior.mem_nhds
      (ModelWithCorners.isInteriorPoint_iff.1 (BoundarylessManifold.isInteriorPoint (I := I))))
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv]))
  have h2 : (fun z => e x + L z) ⁻¹' (interior e.target ∩ e.symm ⁻¹' U) ∈ 𝓝 0 :=
    (continuous_const.add L.continuous).continuousAt.preimage_mem_nhds (by simpa using h1)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 h2
  let b := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r
  have hb : ∀ z, b z ∈ Metric.ball 0 r := fun z => by
    have := b.map_source (x := z) (by simp [b])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this
  let f : EuclideanSpace ℝ (Fin 2) → E := fun z => e x + L (b z)
  have hf : ∀ z, f z ∈ interior e.target := fun z => (hball (hb z)).1
  have hfs : ContDiff ℝ ∞ f :=
    contDiff_const.add (L.contDiff.comp OpenPartialHomeomorph.contDiff_univBall)
  -- a smooth left inverse
  let g : M → EuclideanSpace ℝ (Fin 2) := fun y => b.symm (L.symm (e y - e x))
  have hg : ∀ z, g (e.symm (f z)) = z := fun z => by
    simp only [g]
    rw [e.right_inv (interior_subset (hf z))]
    simp only [f, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]
    exact b.left_inv (by simp [b])
  have hd : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ fun z => e.symm (f z) := fun z =>
    ((contMDiffOn_extChartAt_symm x).contMDiffAt (mem_interior_iff_mem_nhds.1 (hf z))).comp z
      hfs.contMDiff.contMDiffAt
  refine ⟨(fun z => e.symm (f z)) '' Metric.closedBall 0 1, ?_, ⟨0, by simp, ?_⟩,
    fun z => e.symm (f z), hd, Function.LeftInverse.injective hg, fun z => ?_, rfl⟩
  · rintro _ ⟨z, -, rfl⟩
    exact (hball (hb z)).2
  · simp only [f, b, OpenPartialHomeomorph.univBall_apply_zero, map_zero, add_zero]
    exact extChartAt_to_inv x
  · have hz : e.symm (f z) ∈ (chartAt H x).source := by
      rw [← extChartAt_source I x]
      exact e.map_target (interior_subset (hf z))
    have hez : L.symm (e (e.symm (f z)) - e x) = b z := by
      rw [e.right_inv (interior_subset (hf z))]
      simp [f]
    have hgz : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g (e.symm (f z)) := by
      have h3 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
          (fun y => L.symm (e y - e x)) (e.symm (f z)) :=
        (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt.comp _
          (contMDiffAt_extChartAt' hz)
      have h4 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ b.symm
          (L.symm (e (e.symm (f z)) - e x)) := by
        rw [hez]
        exact (OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
          (Metric.isOpen_ball.mem_nhds (hb z))).contMDiffAt
      exact (ContMDiffAt.comp (f := fun y => L.symm (e y - e x)) (g := b.symm) (e.symm (f z)) h4
        h3).mdifferentiableAt (by simp)
    have h5 := mfderiv_comp z hgz ((hd z).mdifferentiableAt (by simp))
    rw [show g ∘ (fun z => e.symm (f z)) = id from funext hg, mfderiv_id] at h5
    exact Function.LeftInverse.injective (g := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g
      (e.symm (f z))) fun v => (DFunLike.congr_fun h5 v).symm

/-- Two points off a closed set have disjoint smooth discs around them off the set. -/
theorem exists_isSmoothDisc_pair (Q : SurfaceLink) {K : Set Q.S} (hK : IsClosed K) {x y : Q.S}
    (hx : x ∉ K) (hy : y ∉ K) (hxy : x ≠ y) :
    ∃ D₁ D₂ : Set Q.S, IsSmoothDisc Q.model D₁ ∧ IsSmoothDisc Q.model D₂ ∧ Disjoint D₁ D₂ ∧
      Disjoint (D₁ ∪ D₂) K ∧ x ∈ D₁ ∧ y ∈ D₂ := by
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨D₁, h₁, hx₁, hD₁⟩ := exists_isSmoothDisc_subset (I := Q.model) Q.finrank_eq
    (Filter.inter_mem (hU.mem_nhds hxU) (hK.isOpen_compl.mem_nhds hx))
  obtain ⟨D₂, h₂, hy₂, hD₂⟩ := exists_isSmoothDisc_subset (I := Q.model) Q.finrank_eq
    (Filter.inter_mem (hV.mem_nhds hyV) (hK.isOpen_compl.mem_nhds hy))
  exact ⟨D₁, D₂, hD₁, hD₂, hUV.mono (fun _ h => (h₁ h).1) fun _ h => (h₂ h).1,
    disjoint_left.2 fun _ h => h.elim (fun h => (h₁ h).2) fun h => (h₂ h).2, hx₁, hy₂⟩

end FurtherNotions.StableSurfaceLink
