/-
Identifications of flat bundles off small sets extend over them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ByFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.DenseIdentification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Parallel

/-!
# Identifications of flat bundles off small sets

Let a partial diffeomorphism identify two bundles at the points of an open dense set.  Where the
bundles have no curvature and the complement of the set does not separate small neighbourhoods, the
maps of the fibres extend smoothly over the complement.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.exists_isIdentificationOn`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ}
  {T : MetricFrame I M n} {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {R : Set N} {hR : IsOpen R} {x : N}

/-- **Flat bundles which are identified off a set** that does not separate small neighbourhoods:
the maps of the fibres extend smoothly over the set. -/
theorem IsIdentification.exists_isIdentificationOn (hd : Dense R)
    (hj : ContMDiffOn I' I ∞ j j.source) (hj' : ContMDiffOn I I' ∞ j.symm j.target)
    (h : F'.IsIdentification F (j.restrOpen R hR)) (hx : x ∈ j.source)
    (hF : ∀ᶠ z in 𝓝 x, ∀ i l, F'.curvatureMap i l z = 0)
    (hc : ∀ U ∈ 𝓝 x, ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ IsPreconnected (O ∩ R)) :
    ∃ s, ∃ hs : IsOpen s, x ∈ s ∧ F'.IsIdentificationOn F (j.restrOpen s hs) hR := by
  have hF' : ∀ᶠ y in 𝓝 (j x), ∀ i l, F.curvatureMap i l y = 0 := by
    have h1 := j.continuousAt_symm (j.map_source hx)
    rw [ContinuousAt, j.left_inv hx] at h1
    filter_upwards [h1.eventually hF.eventually_nhds, j.open_target.mem_nhds (j.map_source hx)]
      with y hy hyt
    have h2 := j.continuousAt (j.map_target hyt)
    rw [ContinuousAt, j.right_inv hyt] at h2
    refine curvatureMap_eq_zero_of_frequently (h2.frequently (((mem_closure_iff_frequently.1
      (hd _)).and_eventually (hy.and (j.open_source.mem_nhds (j.map_target hyt)))).mono
        fun z hz i l => ?_))
    exact (h.curvatureMap_eq ⟨hz.2.2, hz.1⟩ i l).symm.trans (hz.2.1 i l)
  obtain ⟨O₁, P, hO₁, hx₁, hP⟩ := exists_parallelFrame hF
  obtain ⟨O₂, Q, hO₂, hx₂, hQ⟩ := exists_parallelFrame hF'
  obtain ⟨O, hO, hxO, hOU, hOc⟩ := hc _ ((hO₁.inter (j.isOpen_inter_preimage hO₂)).mem_nhds
    ⟨hx₁, hx, hx₂⟩)
  obtain ⟨z₀, hz₀, hz₀R⟩ := hd.inter_open_nonempty O hO ⟨x, hxO⟩
  let κ : V ≃ₗᵢ[ℝ] V := (P z₀).trans (Q (j z₀)).symm
  have h1 (v : V) : EqOn (fun z => Q (j z) (κ v)) (fun z => P z v) (O ∩ R) := by
    refine eqOn_of_isParallelAt (hO.inter hR) hOc (fun z hz => ?_)
      (fun z hz => hP v z (hOU hz.1).1) ⟨hz₀, hz₀R⟩ ((Q (j z₀)).apply_symm_apply _)
    have h2 := hQ (κ v) (j z) (hOU hz.1).2.2
    have hz' : z ∈ (j.restrOpen R hR).source := ⟨(hOU hz.1).2.1, hz.2⟩
    exact ⟨(h.isSmoothAt_comp_iff hz').2 h2.1, (h.gradient_comp hz' h2.1.isDiffAt).trans h2.2⟩
  refine ⟨O, hO, hxO, hj.mono inter_subset_left, hj'.mono inter_subset_left,
    (h.restrOpen hO).of_eqOnSource ⟨inter_right_comm _ _ _, fun _ _ => rfl⟩, _,
    isCovered_of_frames (P := P) (K := fun _ => κ) (Q := Q) (hj.mono inter_subset_left)
      (fun q z hz => (hP q z (hOU hz.2).1).1) (fun q z hz => (hQ q (j z) (hOU hz.2).2.2).1)
      fun q z _ => contMDiffAt_const, fun z hz => LinearIsometryEquiv.ext fun v => ?_⟩
  obtain ⟨v, rfl⟩ := (P z).surjective v
  simpa using h1 v ⟨hz.1.2, hz.2⟩

end FurtherProofs.InstantonKnot.MetricBundle
