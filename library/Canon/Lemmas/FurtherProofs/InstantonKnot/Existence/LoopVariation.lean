/-
Derivatives of functions of transports along paths of connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.TimeSeparation

/-!
# Derivatives of functions of transports

The derivative of a function of the transports round finitely many loops is linear in the form,
bounded by a multiple of its size and, along smooth paths of connections and forms, smooth in the
time.  Real parts of transports do not depend on the base point.

## Main results

* `FurtherProofs.InstantonKnot.hasDerivAt_loop_time`: the derivative along a path.
* `FurtherProofs.InstantonKnot.hasDerivAt_loop_line`: the derivative along a line.
* `FurtherProofs.InstantonKnot.contDiff_loopVariation_time`: smoothness in the time.
* `FurtherProofs.InstantonKnot.exists_abs_loopVariation_le`: the bound.
* `FurtherProofs.InstantonKnot.exists_loop_re_eq`: change of the base point.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Conjugation by a unit quaternion keeps the real part. -/
theorem re_conj_unit {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (v : ℍ[ℝ]) : (q * v * star q).re = v.re := by
  have hn : Quaternion.normSq q = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hq, one_mul]
  rw [Quaternion.normSq_def'] at hn
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  linear_combination v.re * hn

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {l : ℕ}
  {c : Fin l → ℝ → M} (hc : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c j)) {h : (Fin l → ℍ[ℝ]) → ℝ}
  (hh : ContDiff ℝ ∞ h)

include hc hh

/-- The derivative of a function of transports along a path of connections. -/
theorem hasDerivAt_loop_time {A : ℝ → Form M} (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t))
    (t : ℝ) : HasDerivAt (fun r => h fun j => curveTransport e (A r) (c j) 1)
      (loopVariation e h c (A t) (formVelocity A t)) t :=
  (hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun j => hasDerivAt_curveTransport_time e (hc j) hA' hA t)

/-- The derivative of a function of transports along a line of connections. -/
theorem hasDerivAt_loop_line {B b : Form M} (hB : IsConnection B) (hb : IsConnection b) :
    HasDerivAt (fun s : ℝ => h fun j => curveTransport e (B + s • b) (c j) 1)
      (loopVariation e h c B b) 0 := by
  have hs : IsSmoothPath fun s : ℝ => B + s • b := fun a =>
    ((hB a).1.comp contMDiff_snd).add ((contDiff_fst.smul contDiff_snd).comp_contMDiff
      (contMDiff_fst.prodMk_space ((hb a).1.comp contMDiff_snd)))
  have hv : formVelocity (fun s : ℝ => B + s • b) 0 = b := funext fun a => funext fun x =>
    (((hasDerivAt_id (0 : ℝ)).smul_const (b a x)).const_add (B a x)).deriv.trans (one_smul _ _)
  have h1 := hasDerivAt_loop_time e hc hh hs (fun s => hB.add (hb.smul s)) 0
  rw [hv] at h1
  simpa using h1

/-- Along smooth paths the derivatives are smooth in the time. -/
theorem contDiff_loopVariation_time {A w : ℝ → Form M} (hA : IsSmoothPath A)
    (hA' : ∀ t, IsConnection (A t)) (hw : IsSmoothPath w) :
    ContDiff ℝ ∞ fun t => loopVariation e h c (A t) (w t) := by
  have hT : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => curveTransport e (A p.1) (c j) p.2 := fun j =>
    (contDiff_curveTransport_time e (hc j) hA' hA).comp (f := fun p : ℝ × ℝ => (p.2, p.1))
      (by fun_prop)
  have hT1 : ∀ j, ContDiff ℝ ∞ fun t => curveTransport e (A t) (c j) 1 := fun j =>
    (hT j).comp (f := fun t : ℝ => (t, (1 : ℝ))) (by fun_prop)
  have hV : ∀ j, ContDiff ℝ ∞ fun t => curveVariation e (A t) (w t) (c j) 1 := fun j =>
    SmoothDivision.contDiff_intervalIntegral (φ := fun t σ => star (curveTransport e (A t) (c j) σ)
      * alongCurve e (w t) (c j) σ * curveTransport e (A t) (c j) σ)
      (((LinearTransport.contDiff_quaternion_star.comp (hT j)).mul
        ((contDiff_alongCurve_time e (hc j) hw).comp (f := fun p : ℝ × ℝ => (p.2, p.1))
          (by fun_prop))).mul (hT j)) 0 1
  exact ((hh.fderiv_right (m := ∞) (by simp)).comp (contDiff_pi.2 hT1)).clm_apply
    (contDiff_pi.2 fun j => ((hT1 j).mul (hV j)).neg)

/-- The derivatives are bounded by a multiple of the size of the form. -/
theorem exists_abs_loopVariation_le : ∃ K, 0 ≤ K ∧ ∀ (B b : Form M) (R : ℝ), IsConnection B →
    0 ≤ R → (∀ a x, ‖b a x‖ ≤ R) → |loopVariation e h c B b| ≤ K * R := by
  obtain ⟨H, hH⟩ := (isCompact_closedBall (0 : Fin l → ℍ[ℝ]) 1).exists_bound_of_continuousOn
    (hh.continuous_fderiv (by simp)).continuousOn
  choose K hK0 hK using fun j => exists_norm_curveVariation_le e (hc j)
  refine ⟨|H| * ∑ j, K j, mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => hK0 j),
    fun B b R hB hR hb => ?_⟩
  rw [mul_assoc]
  refine ((fderiv ℝ h _).le_opNorm _).trans (mul_le_mul ((hH _ ?_).trans (le_abs_self H)) ?_
    (norm_nonneg _) (abs_nonneg _))
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun j => (norm_curveTransport e (hc j) hB 1).le
  · have hs : 0 ≤ (∑ j, K j) * R := mul_nonneg (Finset.sum_nonneg fun j _ => hK0 j) hR
    rw [pi_norm_le_iff_of_nonneg hs]
    intro j
    rw [norm_neg, norm_mul, norm_curveTransport e (hc j) hB, one_mul]
    exact (hK j B b R hB hb).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => hK0 j) (Finset.mem_univ j)) hR)

omit hh in
/-- The derivatives are linear in the form. -/
theorem loopVariation_smul_sub_smul {B u v : Form M} (hB : IsConnection B) (hu : IsConnection u)
    (hv : IsConnection v) (r s : ℝ) : loopVariation e h c B (r • u - s • v) =
      r * loopVariation e h c B u - s * loopVariation e h c B v := by
  have h0 : ∀ j, curveVariation e B (0 : Form M) (c j) 1 = 0 := fun j => by
    simp [curveVariation, alongCurve]
  have hzero : IsConnection (0 : Form M) := fun a => ⟨contMDiff_const, fun _ => rfl⟩
  have h1 : ∀ j, curveVariation e B (r • u - s • v) (c j) 1 =
      r • curveVariation e B u (c j) 1 - s • curveVariation e B v (c j) 1 := fun j => by
    have h2 := curveVariation_sub_smul e (hc j) hB hzero hu (-r) 1
    rw [h0, zero_sub, zero_sub, neg_smul, neg_smul, neg_neg, neg_neg] at h2
    rw [curveVariation_sub_smul e (hc j) hB (hu.smul r) hv, h2]
  have h3 : (fun j => -(curveTransport e B (c j) 1 * curveVariation e B (r • u - s • v) (c j) 1)) =
      r • (fun j => -(curveTransport e B (c j) 1 * curveVariation e B u (c j) 1)) -
        s • fun j => -(curveTransport e B (c j) 1 * curveVariation e B v (c j) 1) :=
    funext fun j => by
      rw [h1, mul_sub, mul_smul_comm, mul_smul_comm]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_neg]
      abel
  rw [loopVariation, h3, map_sub, map_smul, map_smul]
  rfl

omit hc hh in
/-- The real parts of the transports round loops at one point are those of loops at any other. -/
theorem exists_loop_re_eq [PreconnectedSpace M] {y : M} {c : ℝ → M} (hc : IsFlatPath y y c)
    (x₀ : M) : ∃ c', IsFlatPath x₀ x₀ c' ∧ ∀ B : Form M, IsConnection B →
      (curveTransport e B c' 1).re = (curveTransport e B c 1).re := by
  obtain ⟨p, hp⟩ := exists_isFlatPath e x₀ y
  obtain ⟨u, hu, huT⟩ := IsFlatPath.exists_trans e hp hc
  obtain ⟨v, hv, hvT⟩ := IsFlatPath.exists_trans e hu hp.symm
  refine ⟨v, hv, fun B hB => ?_⟩
  have h1 := re_conj_unit ((norm_star _).trans (norm_curveTransport e hp.1 hB 1))
    (curveTransport e B c 1)
  rwa [star_star, mul_assoc, ← (huT B B hB hB).1, ← (IsFlatPath.symm_transport e hp hB hB).1,
    ← (hvT B B hB hB).1] at h1

end FurtherProofs.InstantonKnot

end
