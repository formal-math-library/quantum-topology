/-
Homeomorphisms preserve the interior points of manifolds.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Manifold.OrientedHomeomorphic

/-!
# Homeomorphisms preserve interior points

By invariance of domain a homeomorphism between manifolds with boundary, modelled on vector spaces
of one dimension, sends exactly the interior points to interior points.

## Main results

* `Manifold.isInteriorPoint_homeomorph_iff`: the statement above.
* `Manifold.Orientation.HomeomorphPreserves.isInteriorPoint_iff`: the same for a homeomorphism that
  preserves orientation, where the dimensions agree.
-/

open Set Module
open scoped Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A continuous injective map between manifolds of the same dimension sends interior points to
interior points. -/
theorem isInteriorPoint_of_injective (hd : finrank ℝ E = finrank ℝ E') {f : M → M'}
    (hf : Continuous f) (hi : Function.Injective f) {x : M} (hx : I.IsInteriorPoint x) :
    I'.IsInteriorPoint (f x) := by
  have hT : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) := by
    rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hx)]
    exact extChartAt_target_mem_nhdsWithin x
  have hS : (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt I' (f x)).source) ∈ 𝓝 (extChartAt I x x) := by
    refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
    rw [extChartAt_to_inv]
    exact hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x))
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (Filter.inter_mem hT hS)
  have hg : ContinuousOn (fun z => extChartAt I' (f x) (f ((extChartAt I x).symm z))) V :=
    (continuousOn_extChartAt (f x)).comp
      (hf.comp_continuousOn ((continuousOn_extChartAt_symm x).mono fun z hz => (hV hz).1))
      fun z hz => (hV hz).2
  have hgi : InjOn (fun z => extChartAt I' (f x) (f ((extChartAt I x).symm z))) V :=
    fun a ha b hb hab => (extChartAt I x).symm.injOn (hV ha).1 (hV hb).1
      (hi ((extChartAt I' (f x)).injOn (hV ha).2 (hV hb).2 hab))
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq hd hVo hg hgi
  refine interior_maximal ?_ hopen ⟨_, hxV, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact extChartAt_target_subset_range (f x) ((extChartAt I' (f x)).map_source (hV hz).2)
  · simp only [extChartAt_to_inv]

/-- A homeomorphism between manifolds of the same dimension sends exactly the interior points to
interior points. -/
theorem isInteriorPoint_homeomorph_iff (hd : finrank ℝ E = finrank ℝ E') (h : M ≃ₜ M') (x : M) :
    I'.IsInteriorPoint (h x) ↔ I.IsInteriorPoint x := by
  refine ⟨fun hx => ?_, isInteriorPoint_of_injective hd h.continuous h.injective⟩
  have := isInteriorPoint_of_injective (I := I') (I' := I) hd.symm h.symm.continuous
    h.symm.injective hx
  rwa [h.symm_apply_apply] at this

/-- An orientation-preserving homeomorphism sends exactly the interior points to interior points. -/
theorem Orientation.HomeomorphPreserves.isInteriorPoint_iff [IsManifold I 1 M] [IsManifold I' 1 M']
    {o : Orientation I M} {o' : Orientation I' M'} {h : M ≃ₜ M'} (ho : o.HomeomorphPreserves o' h)
    (x : M) : I'.IsInteriorPoint (h x) ↔ I.IsInteriorPoint x := by
  have : Nonempty M := ⟨x⟩
  obtain ⟨y, hy⟩ := (I.dense_interior (M := M)).nonempty
  obtain ⟨A, -⟩ := ho y hy
  exact isInteriorPoint_homeomorph_iff (LinearEquiv.finrank_eq (show E ≃ₗ[ℝ] E' from A)) h x

end Manifold
