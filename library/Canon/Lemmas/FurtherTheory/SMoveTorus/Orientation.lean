/-
Homeomorphisms of surfaces whose orientation is tested point by point in maps of the plane.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Lemmas.Topology.LocalSignComp

/-!
# Orientation read in maps of the plane

A homeomorphism of oriented surfaces preserves orientation if near each point it carries some
orientation-preserving injective map of the plane to an orientation-preserving one.  In particular
this holds near the points where it is the identity.

## Main results

* `BordismPresentation.ModularFunctor.exists_preservesOrientationAt`.
* `BordismPresentation.ModularFunctor.homeomorphPreserves_of_forall_chart`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Module Filter Set Metric

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S']

/-- Around each point there is an orientation-preserving map of the plane. -/
theorem exists_preservesOrientationAt (o : Manifold.Orientation (𝓡 2) S) (x : S) :
    ∃ (φ : ℂ → S) (U : Set ℂ) (z : ℂ), IsOpen U ∧ z ∈ U ∧ ContinuousOn φ U ∧ InjOn φ U ∧ φ z = x ∧
      Surface.PreservesOrientationAt o φ z := by
  set c := Manifold.planarChart (𝓡 2) x
  have hx : x ∈ c.source := Manifold.mem_planarChart_source.2
    ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  rcases preservesOrientationAt_or_conj finrank_euclideanSpace_fin o c.open_target
      c.continuousOn_symm c.symm.injOn (c.map_source hx) with h | h
  · exact ⟨c.symm, c.target, c x, c.open_target, c.map_source hx, c.continuousOn_symm,
      c.symm.injOn, c.left_inv hx, h⟩
  · refine ⟨c.symm ∘ conj, conj ⁻¹' c.target, conj (c x),
      c.open_target.preimage Complex.continuous_conj, ?_,
      c.continuousOn_symm.comp Complex.continuous_conj.continuousOn fun _ hv => hv,
      c.symm.injOn.comp (starRingEnd ℂ).injective.injOn fun _ hv => hv, ?_, h⟩
    · rw [mem_preimage, Complex.conj_conj]
      exact c.map_source hx
    · rw [Function.comp_apply, Complex.conj_conj, c.left_inv hx]

/-- **Orientation read point by point.** A homeomorphism which carries, near each point, some
orientation-preserving map of the plane to one preserves orientation. -/
theorem homeomorphPreserves_of_forall_chart {o : Manifold.Orientation (𝓡 2) S}
    {o' : Manifold.Orientation (𝓡 2) S'} {h : S ≃ₜ S'}
    (hh : ∀ x, ∃ (φ : ℂ → S) (U : Set ℂ) (z : ℂ), IsOpen U ∧ z ∈ U ∧ ContinuousOn φ U ∧
      InjOn φ U ∧ φ z = x ∧ Surface.PreservesOrientationAt o φ z ∧
      Surface.PreservesOrientationAt o' (h ∘ φ) z) :
    o.HomeomorphPreserves o' h := by
  refine Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.2 fun x _ => ?_
  obtain ⟨φ, U, z, hU, hz, hc, hi, rfl, ⟨A₁, hA₁, hd₁⟩, A₂, hA₂, hd₂⟩ := hh x
  let A₁' : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A₁
  let A₂' : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A₂
  let P : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := A₁'.toContinuousLinearEquiv
  let Q : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := A₂'.toContinuousLinearEquiv
  set e := extChartAt (𝓡 2) (φ z)
  set e' := extChartAt (𝓡 2) (h (φ z))
  let G₁ : ℂ → ℂ := fun w => P.symm (e (φ w))
  let r : ℂ → ℂ := fun u => Q.symm (e' (h (e.symm (P u))))
  set W : Set ℂ := U ∩ φ ⁻¹' e.source with hWdef
  have hW : IsOpen W := hc.isOpen_inter_preimage hU (isOpen_extChartAt_source _)
  have hzW : z ∈ W := ⟨hz, mem_extChartAt_source _⟩
  have hG₁c : ContinuousOn G₁ W := P.symm.continuous.comp_continuousOn
    ((continuousOn_extChartAt _).comp (hc.mono inter_subset_left) fun w hw => hw.2)
  have hG₁i : InjOn G₁ W := fun a ha b hb hab =>
    hi ha.1 hb.1 (e.injOn ha.2 hb.2 (P.symm.injective hab))
  have hrG : r ∘ G₁ =ᶠ[𝓝 z] fun w => A₂.symm (e' ((h ∘ φ) w)) := by
    filter_upwards [hW.mem_nhds hzW] with w hw
    show Q.symm (e' (h (e.symm (P (P.symm (e (φ w))))))) = _
    rw [P.apply_symm_apply, e.left_inv hw.2]
    rfl
  have hr : IsOrientationPreservingAt r (G₁ z) :=
    Complex.isOrientationPreservingAt_of_comp_right hW hG₁c hG₁i hzW (hd₂.congr hrG.symm) hd₁
  obtain ⟨ε, hε, K, hK, hK01, hK0⟩ := hr.exists_ball_homotopy
  have hrz : r (G₁ z) = Q.symm (e' (h (φ z))) := by
    show Q.symm (e' (h (e.symm (P (P.symm (e (φ z))))))) = _
    rw [P.apply_symm_apply, e.left_inv (mem_extChartAt_source _)]
  refine ⟨A₁.symm.trans A₂, P.symm ⁻¹' Metric.ball (G₁ z) ε,
    fun q => e' (h (φ z)) + Q (K (q.2, P.symm q.1)), ?_,
    P.symm.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε),
    continuousOn_const.add (Q.continuous.comp_continuousOn
      (hK.comp (continuous_snd.prodMk (P.symm.continuous.comp continuous_fst)).continuousOn
        fun q hq => ⟨hq.2, hq.1⟩)), fun v hv => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · let C₁ : ℂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (φ z) := A₁
    let C₂ : ℂ ≃ₗ[ℝ] TangentSpace (𝓡 2) (h (φ z)) := A₂
    have hT : C₁.trans (C₁.symm.trans C₂) = C₂ :=
      LinearEquiv.ext fun v => congrArg C₂ (C₁.symm_apply_apply v)
    rw [← hA₁]
    refine ((Manifold.Orientation.PreservesAt.reindex_map_trans C₁ (C₁.symm.trans C₂)
      (Complex.finrank_real_complex.symm.trans C₁.finrank_eq) (C₁.symm.trans C₂).finrank_eq
      (Complex.finrank_real_complex.symm.trans C₂.finrank_eq) Complex.orientation).symm).trans ?_
    rw [hT]
    exact hA₂
  · show e' (h (φ z)) + Q (K (0, P.symm v)) = e' (h (e.symm v))
    rw [(hK01 _ hv).1, hrz, map_sub, Q.apply_symm_apply]
    simp only [Q.apply_symm_apply, P.apply_symm_apply]
    abel
  · show e' (h (φ z)) + Q (K (1, P.symm v)) - e' (h (φ z)) = Q (P.symm (v - e (φ z)))
    rw [(hK01 _ hv).2, add_sub_cancel_left, map_sub P.symm]
  · show e' (h (φ z)) + Q (K (t, P.symm v)) = e' (h (φ z)) ↔ v = e (φ z)
    rw [add_eq_left, Q.map_eq_zero_iff, hK0 t ht _ hv]
    exact P.symm.injective.eq_iff

end BordismPresentation.ModularFunctor

end
