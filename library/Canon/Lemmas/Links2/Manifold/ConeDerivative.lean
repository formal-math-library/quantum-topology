/-
The sign of a derivative at the tip of a cone.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Canon.Lemmas.SpineCalculus.IsotopyOrientation

/-!
# The sign of a derivative at the tip of a cone

An injective continuous map of an open set `U` is differentiable, within `U`, at a point `a` which
is the tip of a cone in `U`.  If it has local degree one on the axis of the cone, the derivative at
the tip has positive determinant: enlarged about `a`, the map converges to its derivative.

## Main results

* `Published2.LocalDegree.det_pos_of_cone`: this statement.
-/

open Metric Filter Set
open scoped Topology

namespace Published2.LocalDegree

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Let `F` be continuous and injective on the open set `U`, which contains the points `a + s v`
with `0 < s ≤ δ` and `v` in the unit ball about `e`.  If `F` has, within `U`, the derivative `D` at
`a`, an isomorphism, and has local degree one at `a + δ e`, then `D` has positive determinant. -/
theorem det_pos_of_cone {F : V → V} {a e : V} {U : Set V} (hUo : IsOpen U) {δ : ℝ} (hδ : 0 < δ)
    (hU : ∀ s ∈ Ioc 0 δ, ∀ v ∈ ball e 1, a + s • v ∈ U) (hc : ContinuousOn F U) (hi : InjOn F U)
    {D : V →L[ℝ] V} (hF : HasFDerivWithinAt F D U a) (hD : D.det ≠ 0)
    (h : IsOrientationPreservingAt F (a + δ • e)) : 0 < D.det := by
  have hDinj : Function.Injective D := (D.toContinuousLinearEquivOfDetNeZero hD).injective
  -- the map on the unit ball about `e`
  let g : V → V := F ∘ fun v => a + δ • v
  have hA : HasFDerivAt (fun v : V => a + δ • v) (δ • ContinuousLinearMap.id ℝ V) e :=
    ((hasFDerivAt_id e).const_smul δ).const_add a
  have hδdet : ∀ L : V →L[ℝ] V, (δ • L).det = δ ^ Module.finrank ℝ V * L.det := fun L => by
    simp [ContinuousLinearMap.det, LinearMap.det_smul]
  have hg : IsOrientationPreservingAt g e := by
    refine IsOrientationPreservingAt.comp h (isOrientationPreservingAt_of_hasFDerivAt hA
      (Eventually.of_forall fun v => by fun_prop) ?_)
    rw [hδdet]
    simp [ContinuousLinearMap.det, hδ]
  suffices hs : 0 < (δ • D).det by
    rw [hδdet] at hs
    exact pos_of_mul_pos_right hs (by positivity)
  refine IsOrientationPreservingAt.det_pos (by rw [hδdet]; positivity) (x := e) ?_
  -- the enlargements, with the derivative at scale zero
  let r : V → V := fun x => F (a + x) - F a - D x
  have hr : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ v, t⁻¹ • (r ((t * δ) • v) - r ((t * δ) • e)) =
      t⁻¹ • (F (a + (t * δ) • v) - F (a + (t * δ) • e)) - (δ • D) (v - e) := by
    intro t ht v
    have ht0 : t ≠ 0 := ht.1.ne'
    have : (δ • D) (v - e) = t⁻¹ • (D ((t * δ) • v) - D ((t * δ) • e)) := by
      rw [map_smul, map_smul, ← smul_sub, smul_smul, ← map_sub]
      field_simp
      rfl
    rw [this, ← smul_sub]
    congr 1
    simp only [r]
    abel
  have hmem : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ v ∈ ball e 1, a + (t * δ) • v ∈ U := fun t ht =>
    hU _ ⟨mul_pos ht.1 hδ, mul_le_of_le_one_left hδ.le ht.2⟩
  have he : e ∈ ball e 1 := mem_ball_self one_pos
  refine SpineCalculus.isOrientationPreservingAt_of_family (by fun_prop) hg one_pos
    (fun t v => (δ • D) (v - e) + t⁻¹ • (r ((t * δ) • v) - r ((t * δ) • e))) ?_ ?_ ?_ ?_
  · rintro ⟨t, v⟩ ⟨ht, hv⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · refine (by fun_prop : Continuous fun q : ℝ × V =>
        (δ • D) (q.2 - e)).continuousWithinAt.add ?_
      rw [ContinuousWithinAt, inv_zero, zero_smul, NormedAddGroup.tendsto_nhds_zero]
      intro ε hε
      have hK : 0 < δ * (‖e‖ + 1) := by positivity
      have hball : ∀ w ∈ ball e 1, ‖w‖ ≤ ‖e‖ + 1 := fun w hw => by
        linarith [norm_le_norm_add_norm_sub' w e, (mem_ball_iff_norm.1 hw).le]
      obtain ⟨η, hη, hη'⟩ := Metric.mem_nhdsWithin_iff.1 ((hasFDerivWithinAt_iff_isLittleO.1 hF).def
        (c := ε / (4 * (δ * (‖e‖ + 1)))) (by positivity))
      have hsmall : ∀ t ∈ Ioc (0 : ℝ) 1, t * (δ * (‖e‖ + 1)) < η → ∀ w ∈ ball e 1,
          ‖r ((t * δ) • w)‖ ≤ t * (ε / 4) := by
        intro t ht htη w hw
        have hn : ‖(t * δ) • w‖ ≤ t * (δ * (‖e‖ + 1)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos ht.1 hδ), mul_assoc]
          gcongr
          exacts [ht.1.le, hball w hw]
        have h1 := hη' (a := a + (t * δ) • w) ⟨by
          rw [mem_ball_iff_norm, add_sub_cancel_left]
          exact hn.trans_lt htη, hmem t ht w hw⟩
        simp only [mem_ofPred_eq, add_sub_cancel_left] at h1
        refine h1.trans ((mul_le_mul_of_nonneg_left hn (by positivity)).trans_eq ?_)
        field_simp
      have hev : ∀ᶠ q : ℝ × V in 𝓝 (0, v), q.1 * (δ * (‖e‖ + 1)) < η :=
        (by fun_prop : Continuous fun q : ℝ × V => q.1 * (δ * (‖e‖ + 1))).continuousAt.eventually
          (gt_mem_nhds (by simpa using hη))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with q hq hq'
      rcases hq'.1.1.eq_or_lt with h0 | h0
      · rw [← h0, inv_zero, zero_smul, norm_zero]
        exact hε
      · have ht : q.1 ∈ Ioc (0 : ℝ) 1 := ⟨h0, hq'.1.2⟩
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h0, inv_mul_lt_iff₀ h0]
        have h1 := norm_sub_le (r ((q.1 * δ) • q.2)) (r ((q.1 * δ) • e))
        have h2 := hsmall q.1 ht hq q.2 hq'.2
        have h3 := hsmall q.1 ht hq e he
        nlinarith [mul_pos h0 hε]
    · refine ContinuousAt.continuousWithinAt ?_
      have hq : Continuous fun q : ℝ × V => a + (q.1 * δ) • q.2 := by fun_prop
      have hq' : Continuous fun q : ℝ × V => a + (q.1 * δ) • e := by fun_prop
      have h1 : ContinuousAt (fun q : ℝ × V => F (a + (q.1 * δ) • q.2)) (t, v) :=
        ContinuousAt.comp (g := F) (f := fun q : ℝ × V => a + (q.1 * δ) • q.2)
          (hc.continuousAt (hUo.mem_nhds (hmem t ⟨ht0, ht.2⟩ v hv))) hq.continuousAt
      have h2 : ContinuousAt (fun q : ℝ × V => F (a + (q.1 * δ) • e)) (t, v) :=
        ContinuousAt.comp (g := F) (f := fun q : ℝ × V => a + (q.1 * δ) • e)
          (hc.continuousAt (hUo.mem_nhds (hmem t ⟨ht0, ht.2⟩ e he))) hq'.continuousAt
      have h3 : ContinuousAt (fun q : ℝ × V => q.1⁻¹) (t, v) := continuousAt_fst.inv₀ ht0.ne'
      have h4 : Continuous fun q : ℝ × V => D ((q.1 * δ) • q.2) := by fun_prop
      have h5 : Continuous fun q : ℝ × V => D ((q.1 * δ) • e) := by fun_prop
      exact (by fun_prop : Continuous fun q : ℝ × V => (δ • D) (q.2 - e)).continuousAt.add
        (h3.smul (((h1.sub continuousAt_const).sub h4.continuousAt).sub
          ((h2.sub continuousAt_const).sub h5.continuousAt)))
  · intro v _
    simp [smul_sub]
  · intro v hv
    rw [hr 1 (by simp) v]
    simp [g]
  · rintro t ht v ⟨hv, hve⟩ h0
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [inv_zero, zero_smul, add_zero] at h0
      refine hve (sub_eq_zero.1 (hDinj ?_))
      rw [map_zero]
      exact (smul_eq_zero.1 h0).resolve_left hδ.ne'
    · rw [hr t ⟨ht0, ht.2⟩, add_sub_cancel, smul_eq_zero, sub_eq_zero] at h0
      have h1 := hi (hmem t ⟨ht0, ht.2⟩ v hv) (hmem t ⟨ht0, ht.2⟩ e he)
        (h0.resolve_left (inv_ne_zero ht0.ne'))
      exact hve (smul_right_injective V (mul_pos ht0 hδ).ne' (add_left_cancel h1))

end Published2.LocalDegree
