import Canon.Lemmas.Manifold.ChartPath
import Canon.Manifold.PointsInward

/-!
# Differentials and vectors tangent to the boundary

A smooth map that carries boundary points to boundary points carries the vectors tangent to the
boundary to such vectors.  A map from a manifold without boundary into the boundary has all its
velocities tangent to the boundary.

## Main results

* `FurtherNotions.BoundaryTangent.mfderiv_mem`: maps that respect the boundaries.
* `FurtherNotions.BoundaryTangent.mfderiv_mem_of_boundaryless`: maps into the boundary.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

namespace FurtherNotions.BoundaryTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- The image of the velocity of a path under a map with values on the path in the boundary. -/
theorem mfderiv_velocity_mem {f : M → M'} {p : ℝ → M} {ε : ℝ} (hε : 0 < ε)
    (hp : ContMDiffOn 𝓘(ℝ) I ∞ p (Ioo (-ε) ε)) (hf : MDifferentiableAt I I' f (p 0))
    (hfp : ContMDiffOn 𝓘(ℝ) I' ∞ (f ∘ p) (Ioo (-ε) ε))
    (hb : ∀ t ∈ Ioo (-ε) ε, f (p t) ∈ I'.boundary M') :
    mfderiv I I' f (p 0) (mfderiv 𝓘(ℝ) I p 0 (1 : ℝ)) ∈ boundaryTangentSpace I' (f (p 0)) := by
  have h0 : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hε) hε
  refine Submodule.subset_span ⟨ε, hε, f ∘ p, hfp, hb, rfl, ?_⟩
  rw [mfderiv_comp (0 : ℝ) hf ((hp.contMDiffAt h0).mdifferentiableAt (by simp))]
  rfl

/-- The differential of a smooth map that carries boundary points to boundary points keeps the
vectors tangent to the boundary. -/
theorem mfderiv_mem {f : M → M'} (hf : ContMDiff I I' ∞ f)
    (hb : MapsTo f (I.boundary M) (I'.boundary M')) {x : M} {v : TangentSpace I x}
    (hv : v ∈ boundaryTangentSpace I x) :
    mfderiv I I' f x v ∈ boundaryTangentSpace I' (f x) := by
  refine Submodule.span_induction ?_ ?_ (fun _ _ _ _ h h' => ?_) (fun c _ _ h => ?_) hv
  · rintro _ ⟨ε, hε, p, hp, hpb, rfl, rfl⟩
    exact mfderiv_velocity_mem hε hp (hf.mdifferentiableAt (by simp)) (hf.comp_contMDiffOn hp)
      fun t ht => hb (hpb t ht)
  · rw [map_zero]
    exact zero_mem _
  · rw [map_add]
    exact add_mem h h'
  · rw [map_smul]
    exact Submodule.smul_mem _ c h

/-- The velocities of a smooth map from a manifold without boundary that has its values near a point
in the boundary are tangent to the boundary there. -/
theorem mfderiv_mem_of_boundaryless [I.Boundaryless] [IsManifold I ∞ M] {f : M → M'} {x : M}
    {U : Set M} (hU : U ∈ 𝓝 x) (hf : ContMDiffOn I I' ∞ f U)
    (hb : MapsTo f U (I'.boundary M')) (v : TangentSpace I x) :
    mfderiv I I' f x v ∈ boundaryTangentSpace I' (f x) := by
  obtain ⟨w, rfl⟩ : ∃ w : E, w = v := ⟨v, rfl⟩
  obtain ⟨δ, hδ, hT⟩ := exists_forall_mem_target (I := I) x w (s := univ) fun t _ => by
    rw [I.range_eq_univ]
    trivial
  have hT' : ∀ t ∈ Ioo (-δ) δ, extChartAt I x x + t • w ∈ (extChartAt I x).target :=
    fun t ht => hT t ⟨trivial, ht⟩
  have hp := contMDiffOn_chartPath (I := I) x w hT'
  have h0 : Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 (((hp.contMDiffAt h0).continuousAt.eventually
    (by rwa [chartPath_zero] : U ∈ 𝓝 (chartPath I x w 0))).and h0)
  have hI : ∀ t ∈ Ioo (-ε) ε, chartPath I x w t ∈ U ∧ t ∈ Ioo (-δ) δ := fun t ht =>
    hε' (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 ht)
  have hp' := hp.mono fun t ht => (hI t ht).2
  have h1 := mfderiv_velocity_mem (f := f) hε hp'
    (by rw [chartPath_zero]; exact (hf.contMDiffAt hU).mdifferentiableAt (by simp))
    (hf.comp hp' fun t ht => (hI t ht).1) fun t ht => hb (hI t ht).1
  have h2 := mfderivWithin_chartPath (I := I) x w (mem_of_mem_nhds h0) hT'
    (isOpen_Ioo.uniqueDiffWithinAt (mem_of_mem_nhds h0))
  rw [mfderivWithin_of_mem_nhds h0] at h2
  have key : ∀ y (u : E), y = x → u = w →
      mfderiv I I' f y u ∈ boundaryTangentSpace I' (f y) →
      mfderiv I I' f x w ∈ boundaryTangentSpace I' (f x) := by
    rintro _ _ rfl rfl h
    exact h
  exact key _ _ (chartPath_zero x w) h2 h1

end FurtherNotions.BoundaryTangent
