/-
Orientation-preserving homeomorphisms of surfaces, from parametrisations by the plane.
-/
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Lemmas.Topology.LocalDegreeTransport

/-!
# Orientation-preserving homeomorphisms of surfaces

A homeomorphism of oriented surfaces preserves orientation if around every point it carries some
injective map of the plane which preserves orientation to one which preserves orientation.

## Main results

* `Surface.homeomorphPreserves_of_preservesOrientationAt`
-/

open scoped Manifold ContDiff Topology
open Metric Set Module

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'} {h : S ≃ₜ S'}

/-- A homeomorphism of surfaces preserves orientation if around every point some injective map of
the plane which preserves orientation goes to one which preserves orientation. -/
theorem homeomorphPreserves_of_preservesOrientationAt
    (hh : ∀ x : S, I.IsInteriorPoint x → ∃ (φ : ℂ → S) (U : Set ℂ) (z : ℂ), IsOpen U ∧ z ∈ U ∧
      ContinuousOn φ U ∧ InjOn φ U ∧ φ z = x ∧ PreservesOrientationAt o φ z ∧
        PreservesOrientationAt o' (h ∘ φ) z) :
    o.HomeomorphPreserves o' h := by
  refine Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.2 fun x hx => ?_
  obtain ⟨φ, U, z, hU, hz, hc, hi, rfl, ⟨A, hA, hdA⟩, ⟨B, hB, hdB⟩⟩ := hh x hx
  let A' : ℂ ≃ₗ[ℝ] E := A
  let B' : ℂ ≃ₗ[ℝ] E' := B
  let Ac : ℂ ≃L[ℝ] E := A'.toContinuousLinearEquiv
  let Bc : ℂ ≃L[ℝ] E' := B'.toContinuousLinearEquiv
  set a := extChartAt I (φ z) with ha
  set b := extChartAt I' (h (φ z)) with hb
  -- the homeomorphism read in the two charts
  let K : ℂ → ℂ := fun u => Bc.symm (b (h (a.symm (Ac u))))
  let f : ℂ → ℂ := fun w => Ac.symm (a (φ w))
  let W : Set ℂ := U ∩ φ ⁻¹' a.source
  have hW : IsOpen W := hc.isOpen_inter_preimage hU (isOpen_extChartAt_source (φ z))
  have hzW : z ∈ W := ⟨hz, mem_extChartAt_source (φ z)⟩
  have hfc : ContinuousOn f W := Ac.symm.continuous.comp_continuousOn
    ((continuousOn_extChartAt (φ z)).comp (hc.mono inter_subset_left) fun _ hw => hw.2)
  have hfi : InjOn f W := fun u hu v hv e =>
    hi hu.1 hv.1 (a.injOn hu.2 hv.2 (Ac.symm.injective e))
  have hK : IsOrientationPreservingAt K (f z) := by
    refine IsOrientationPreservingAt.of_comp_right (f := f) (g := K) ?_ hdA hW hfc hfi hzW
    refine IsOrientationPreservingAt.congr hdB ?_
    filter_upwards [hW.mem_nhds hzW] with w hw
    show B.symm (b (h (φ w))) = B'.symm (b (h (a.symm (A' (A'.symm (a (φ w)))))))
    rw [A'.apply_symm_apply, a.left_inv hw.2]
    rfl
  have hKz : K (f z) = Bc.symm (b (h (φ z))) := by
    show Bc.symm (b (h (a.symm (Ac (Ac.symm (a (φ z))))))) = _
    rw [Ac.apply_symm_apply, a.left_inv (mem_extChartAt_source (φ z))]
  obtain ⟨ε, hε, D, hD, hD01, hD0⟩ := hK.exists_ball_homotopy
  refine ⟨A.symm.trans B, Ac.symm ⁻¹' ball (f z) ε,
    fun q => b (h (φ z)) + Bc (D (q.2, Ac.symm q.1)), ?_, ?_, ?_, fun v hv => ?_⟩
  · refine Eq.trans ?_ hB
    rw [← hA]
    have hAB : A.trans (A.symm.trans B) = B := LinearEquiv.ext fun v => by simp
    have key := Manifold.Orientation.PreservesAt.reindex_map_trans A (A.symm.trans B)
      (Complex.finrank_real_complex.symm.trans A.finrank_eq) (A.symm.trans B).finrank_eq
      (Complex.finrank_real_complex.symm.trans (A.trans (A.symm.trans B)).finrank_eq)
      Complex.orientation
    simp only [hAB] at key
    exact key.symm
  · exact Ac.symm.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
  · exact continuousOn_const.add (Bc.continuous.comp_continuousOn (hD.comp
      (continuousOn_snd.prodMk (Ac.symm.continuous.comp continuous_fst).continuousOn)
      fun q hq => ⟨hq.2, hq.1⟩))
  · obtain ⟨h0, h1⟩ := hD01 _ hv
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · show b (h (φ z)) + Bc (D (0, Ac.symm v)) = b (h (a.symm v))
      rw [h0, hKz, map_sub, Bc.apply_symm_apply, Bc.apply_symm_apply, Ac.apply_symm_apply,
        add_sub_cancel]
    · show b (h (φ z)) + Bc (D (1, Ac.symm v)) - b (h (φ z)) = Bc (Ac.symm (v - a (φ z)))
      rw [h1, add_sub_cancel_left, map_sub Ac.symm]
    · show b (h (φ z)) + Bc (D (t, Ac.symm v)) = b (h (φ z)) ↔ v = a (φ z)
      rw [add_eq_left, map_eq_zero_iff Bc Bc.injective, hD0 t ht _ hv]
      exact Ac.symm.injective.eq_iff

end Surface
