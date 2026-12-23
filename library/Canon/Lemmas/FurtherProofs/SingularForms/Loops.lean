/-
Closed curves in the complement of a link as loops in a manifold over it.
-/
import Canon.Lemmas.InstantonFloer.Gauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.CurveDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.SmoothTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle
import Canon.Lemmas.FurtherProofs.SingularForms.Descent

/-!
# Loops in the complement of a link

Families of closed curves in an open part of the three-sphere lift to a manifold which lies once
over it, and a one-form along them is the given one.  With the solutions of the equation of
transport the trivial gauge becomes parallel along the curves.

## Main definition

* `FurtherProofs.InstantonKnot.IsReading.loopGauge`: the gauge along the curves.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.value_readForm`: one-forms along curves.
* `FurtherProofs.InstantonKnot.IsReading.exists_lift`: lifts of smooth maps.
* `FurtherProofs.InstantonKnot.exists_extension_solidTorus`: closed curves over the unit disc
  extend to the plane.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Manifold Filter Set Metric
open FurtherProofs.InstantonKnot.Official (conjugation hasDerivAt_comp_velocity)
open FarTopology.Excision.ParallelFrame (unit_mul_star)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A family of closed curves in an open part of the sphere over the unit disc extends to the
plane. -/
theorem exists_extension_solidTorus {V : Set ℍ[ℝ]} (hO : IsOpen {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V})
    (h1 : ∀ x ∈ V, ‖x‖ = 1) {q : ℝ × Plane → ℍ[ℝ]} (hq : ContDiff ℝ ∞ q)
    (hp : ∀ t y, q (t + 2 * Real.pi, y) = q (t, y)) (hV : ∀ z : ℝ × Plane, ‖z.2‖ ≤ 1 → q z ∈ V) :
    ∃ Q : ℝ × Plane → ℍ[ℝ], ContDiff ℝ ∞ Q ∧ (∀ z, Q z ∈ V) ∧
      (∀ t y, Q (t + 2 * Real.pi, y) = Q (t, y)) ∧
        ∀ z : ℝ × Plane, ‖z.2‖ ≤ 1 → Q z = q z ∧ fderiv ℝ Q z = fderiv ℝ q z := by
  have h2 : ∀ y ∈ closedBall (0 : Plane) 1, ∀ᶠ w in 𝓝 y, ∀ t ∈ Icc 0 (2 * Real.pi),
      q (t, w) ∈ {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V} := fun y hy =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => by
      have h3 : q (t, y) ∈ {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V} := by
        have h4 := hV (t, y) (mem_closedBall_zero_iff.1 hy)
        simpa [h1 _ h4] using h4
      exact (hq.continuous.comp continuous_swap).continuousAt.eventually (hO.mem_nhds h3)
  obtain ⟨δ, hδ, h3⟩ := (isCompact_closedBall (0 : Plane) 1).exists_thickening_subset_open
    isOpen_interior fun y hy => mem_interior_iff_mem_nhds.2 (h2 y hy)
  rw [thickening_closedBall hδ zero_le_one] at h3
  let χ : ContDiffBump (0 : Plane) := ⟨1 + δ / 2, 1 + δ, by positivity, by linarith⟩
  have h4 (y : Plane) : χ y • y ∈ ball (0 : Plane) (δ + 1) := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg χ.nonneg]
    by_cases hy : ‖y‖ < 1 + δ
    · exact (mul_le_of_le_one_left (norm_nonneg y) χ.le_one).trans_lt (by rwa [add_comm])
    · rw [χ.zero_of_le_dist (by simpa using hy), zero_mul]
      positivity
  set g : ℝ × Plane → ℍ[ℝ] := fun z => q (z.1, χ z.2 • z.2) with hg
  have h5 (z : ℝ × Plane) : ‖g z‖⁻¹ • g z ∈ V := by
    obtain ⟨t, ht, h⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => q (t, χ z.2 • z.2))
      (fun t => hp t _) Real.two_pi_pos z.1
    have h6 := interior_subset (h3 (h4 z.2)) t (Ico_subset_Icc_self ht)
    rw [← h] at h6
    exact h6
  have h6 (z : ℝ × Plane) : g z ≠ 0 := fun h => by
    have h7 := h1 _ (h5 z)
    simp [h] at h7
  have h7 {z : ℝ × Plane} (hz : ‖z.2‖ ≤ 1) : g =ᶠ[𝓝 z] q := by
    have h8 : z.2 ∈ ball (0 : Plane) χ.rIn := mem_ball_zero_iff.2 (hz.trans_lt (by
      show 1 < 1 + δ / 2
      linarith))
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_ball.mem_nhds h8)] with w hw
    rw [hg]
    dsimp only
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hw), one_smul]
  have h8 : ContDiff ℝ ∞ fun z => ‖g z‖⁻¹ • g z := contDiff_iff_contDiffAt.2 fun z => by
    have h9 : ContDiffAt ℝ ∞ g z := (hq.comp (f := fun z : ℝ × Plane => (z.1, χ z.2 • z.2))
      (contDiff_fst.prodMk ((χ.contDiff.comp contDiff_snd).smul contDiff_snd))).contDiffAt
    exact ((h9.norm ℝ (h6 z)).inv (norm_ne_zero_iff.2 (h6 z))).smul h9
  have h9 {z : ℝ × Plane} (hz : ‖z.2‖ ≤ 1) : ‖g z‖⁻¹ • g z = q z := by
    rw [(h7 hz).eq_of_nhds, h1 _ (hV z hz), inv_one, one_smul]
  refine ⟨_, h8, h5, fun t y => by rw [hg]; simp only [hp], fun z hz => ⟨h9 hz, ?_⟩⟩
  have h10 : univ ×ˢ closedBall (0 : Plane) 1 ⊆ {z : ℝ × Plane |
      fderiv ℝ (fun z => ‖g z‖⁻¹ • g z) z = fderiv ℝ q z} := by
    rw [← closure_ball (0 : Plane) one_ne_zero, ← closure_univ, ← closure_prod_eq]
    refine closure_minimal (fun w hw => Filter.EventuallyEq.fderiv_eq ?_) (isClosed_eq
      (h8.continuous_fderiv (by simp)) (hq.continuous_fderiv (by simp)))
    filter_upwards [(isOpen_univ.prod isOpen_ball).mem_nhds hw] with v hv
    exact h9 (mem_ball_zero_iff.1 hv.2).le
  exact h10 ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩

namespace IsReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ b : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {c : ℝ × Y → N} {z : ℝ × Y}

/-- The components of an imaginary quaternion. -/
private theorem im_sum_smul_imUnit (w : Fin 3 → ℝ) : (∑ a, w a • imUnit a).imI = w 0 ∧
    (∑ a, w a • imUnit a).imJ = w 1 ∧ (∑ a, w a • imUnit a).imK = w 2 := by
  rw [Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩
  · show w 0 * 1 + w 1 * 0 + w 2 * 0 = w 0
    ring
  · show w 0 * 0 + w 1 * 1 + w 2 * 0 = w 1
    ring
  · show w 0 * 0 + w 1 * 0 + w 2 * 1 = w 2
    ring

/-- **The value of a one-form on the velocity** of a curve. -/
theorem value_readForm (h : IsReading V G A₀ R F p) (hc : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ c)
    (hz : p (c z) ∈ V) (b : Form) : T.value (readForm R p b (c z)) (c z) (velocity I c z) =
      alongCurve b (fun t => p (c (t, z.2))) z.1 := by
  set v : Fin 3 → ℝ := fun i => T.coeff i (c z) (velocity I c z)
  set w : Fin 3 → ℝ := fun a => ∑ i, v i * R (p (c z)) i a with hw
  have h1 : mfderiv I 𝓘(ℝ, ℍ[ℝ]) p (c z) (velocity I c z) =
      (∑ i, v i • ∑ a, R (p (c z)) i a • (p (c z) * imUnit a) : ℍ[ℝ]) := by
    conv_lhs => rw [← T.sum_coeff_smul (c z) (velocity I c z)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans
      (congrArg (v i • ·) (h.mfderiv_frame i hz))
  have h2 : (∑ i, v i • ∑ a, R (p (c z)) i a • (p (c z) * imUnit a) : ℍ[ℝ]) =
      p (c z) * ∑ a, w a • imUnit a := by
    simp only [hw, Finset.smul_sum, smul_smul, Finset.mul_sum, mul_smul_comm, Finset.sum_smul]
    exact Finset.sum_comm
  have h3 : star (p (c z)) * deriv (fun t => p (c (t, z.2))) z.1 = ∑ a, w a • imUnit a := by
    rw [(hasDerivAt_comp_velocity hc (h.contMDiff.mdifferentiableAt (by simp))).deriv, h1, h2,
      ← mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h.norm_eq_one]
    simp
  have h4 := im_sum_smul_imUnit w
  rw [← h3] at h4
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (· • b 0 (p (c z))) h4.1)
    (congrArg (· • b 1 (p (c z))) h4.2.1)) (congrArg (· • b 2 (p (c z))) h4.2.2)).symm
  rw [T.value_apply, ← Fin.sum_univ_three fun a => w a • b a (p (c z))]
  simp only [hw, readForm, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

/-- The gauge over the sphere, carried back along curves by solutions of the equation of
transport. -/
def loopGauge (h : IsReading V G A₀ R F p) (hc : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ c)
    (hV : ∀ z, p (c z) ∈ V) (h0 : ∀ z : ℝ × Y, (alongCurve A₀ (fun t => p (c (t, z.2))) z.1).re = 0)
    {u : ℝ × Y → ℍ[ℝ]} (hu : ContDiff ℝ ∞ u) (hn : ∀ z, ‖u z‖ = 1)
    (hd : ∀ z : ℝ × Y, HasDerivAt (fun t => u (t, z.2))
      (-(alongCurve A₀ (fun t => p (c (t, z.2))) z.1 * u z)) z.1) : LoopGauge F c univ where
  turn z := conjugation (star (u z)) ((norm_star _).trans (hn z))
  turn_mul z v w := by
    have h1 := (unit_mul_star (hn z)).1
    show star (u z) * (v * w) * star (star (u z)) =
      star (u z) * v * star (star (u z)) * (star (u z) * w * star (star (u z)))
    simp only [star_star, mul_assoc]
    rw [← mul_assoc (u z), h1, one_mul]
  contDiffOn_turn k v := by
    rintro z ⟨-, hk⟩
    obtain ⟨l, hl, h1⟩ := h.exists_gauge (hV z)
    have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => (F.turn k x).symm v) (c z) := by
      refine ((F.contMDiffOn_turn l k v).contMDiffAt (((T.isOpen_source l).inter
        (T.isOpen_source k)).mem_nhds ⟨hl, hk⟩)).congr_of_eventuallyEq ?_
      filter_upwards [(T.isOpen_source l).mem_nhds hl] with x hx using ((h1 x hx).2.2.1 _).symm
    have h3 := PropertyP.conjugation.contDiff.contDiffAt.comp z hu.contDiffAt
    exact ((h3.mul (h2.comp z hc.contMDiffAt).contDiffAt).mul hu.contDiffAt).contDiffWithinAt.congr
      (fun w _ => congrArg (star (u w) * (F.turn k (c w)).symm v * ·) (star_star (u w)))
      (congrArg (star (u z) * (F.turn k (c z)).symm v * ·) (star_star (u z)))
  hasDerivAt_turn {f z} hf _ := by
    obtain ⟨l, hl, h1⟩ := h.exists_gauge (hV z)
    have h2 : F.read l f =ᶠ[𝓝 (c z)] f := by
      filter_upwards [(T.isOpen_source l).mem_nhds hl] with x hx using (h1 x hx).2.2.1 _
    have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f (c z) :=
      (MDifferentiableAt.congr_of_eventuallyEq ((MetricBundle.isSmoothAt_iff hl).1
        (hf.isSmoothAt _) |>.mdifferentiableAt (by simp)) h2.symm)
    have h4 (i : Fin 3) : F.deriv i f (c z) = frameDeriv T.frame i f (c z) +
        ⁅readForm R p A₀ (c z) i, f (c z)⁆ := by
      have h := MetricBundle.turn_deriv hl (hf.isDiffAt (c z)) i
      rw [(h1 _ hl).2.2.1, F.form_apply, (h1 _ hl).2.2.2, h2.eq_of_nhds] at h
      exact h.trans (congrArg (· + _) (congrArg (fun L : TangentSpace I (c z) →L[ℝ] ℍ[ℝ] =>
        L (T.frame i (c z))) h2.mfderiv_eq))
    set v := velocity I c z
    set φ : ℍ[ℝ] := mfderiv I 𝓘(ℝ, ℍ[ℝ]) f (c z) v with hφ
    set a := alongCurve A₀ (fun t => p (c (t, z.2))) z.1 with ha
    have h5 : φ = ∑ i, T.coeff i (c z) v • frameDeriv T.frame i f (c z) := by
      rw [hφ]
      conv_lhs => rw [← T.sum_coeff_smul (c z) v]
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
    have h6 : T.value (F.gradient f (c z)) (c z) v = φ + ⁅a, f (c z)⁆ := by
      rw [T.value_apply, h5, ha, ← h.value_readForm hc (hV z), T.value_apply, Ring.lie_def,
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => (congrArg _ (h4 i)).trans ?_
      rw [Ring.lie_def, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm]
    have h7 := hasDerivAt_comp_velocity hc h3
    have h8 : star a = -a := Quaternion.star_eq_neg.2 (h0 z)
    have h9 : HasDerivAt (fun t => star (u (t, z.2))) (star (u z) * a) z.1 := by
      refine (PropertyP.conjugation.hasFDerivAt.comp_hasDerivAt z.1 (hd z)).congr_deriv ?_
      show star (-(a * u z)) = _
      rw [star_neg, star_mul, h8, mul_neg, neg_neg]
    refine (((h9.mul h7).mul (hd z)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t =>
      congrArg (star (u (t, z.2)) * f (c (t, z.2)) * ·) (star_star (u (t, z.2))))
    refine Eq.trans ?_ (congrArg₂ (fun x y => star (u z) * x * y) h6 (star_star (u z))).symm
    show (star (u z) * a * f (c z) + star (u z) * φ) * u z + star (u z) * f (c z) * -(a * u z) =
      star (u z) * (φ + (a * f (c z) - f (c z) * a)) * u z
    noncomm_ring

/-- **Smooth maps to the sphere lift** to a manifold which lies once over their images. -/
theorem exists_lift [I.Boundaryless] (h : IsReading V G A₀ R F p) (hi : InjOn p (p ⁻¹' V))
    (hV : V ⊆ range p) {q : Y → ℍ[ℝ]} (hq : ContDiff ℝ ∞ q) (hqV : ∀ y, q y ∈ V) :
    ∃ c : Y → N, ContMDiff 𝓘(ℝ, Y) I ∞ c ∧ ∀ y, p (c y) = q y := by
  choose c hc using fun y => hV (hqV y)
  refine ⟨c, fun y => ?_, hc⟩
  have h1 (y : Y) : p (c y) ∈ V := hc y ▸ hqV y
  obtain ⟨Ψ, hΨ, hΨ', hΨ1⟩ := h.exists_section (h1 y)
  have hΨ0 := hΨ'.self_of_nhds
  rw [hc y] at hΨ hΨ0 hΨ1
  have h2 : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I (c y)).symm (Ψ (q y)) :=
    hΨ0 ▸ (contMDiffOn_extChartAt_symm (c y)).contMDiffAt (extChartAt_target_mem_nhds (c y))
  refine (h2.comp y (hΨ.comp y hq.contDiffAt).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hq.continuous.continuousAt.eventually hΨ1] with z hz
  have h3 : ‖q z‖ = 1 := hc z ▸ h.norm_eq_one _
  rw [h3, inv_one, one_smul] at hz
  exact (hi (hz.symm ▸ hqV z : p _ ∈ V) (h1 z) (hz.trans (hc z).symm)).symm

/-- One-forms along smooth families of curves are smooth. -/
theorem contDiff_alongCurve (h : IsReading V G A₀ R F p) (hb : ∀ a, SmoothOn (b a) V)
    {q : ℝ × Y → ℍ[ℝ]} (hq : ContDiff ℝ ∞ q) (hqp : ∀ z, q z ∈ V ∩ range p) :
    ContDiff ℝ ∞ fun z : ℝ × Y => alongCurve b (fun t => q (t, z.2)) z.1 := by
  have h1 (a : Fin 3) : ContDiff ℝ ∞ fun z => b a (q z) := contDiff_iff_contDiffAt.2 fun z => by
    obtain ⟨x, hx⟩ := (hqp z).2
    have h2 := h.contDiffAt_radial (hb a) (hx ▸ (hqp z).1 : p x ∈ V)
    rw [hx] at h2
    refine (h2.comp z hq.contDiffAt).congr_of_eventuallyEq (.of_forall fun w => ?_)
    obtain ⟨y, hy⟩ := (hqp w).2
    simp [← hy, h.norm_eq_one y]
  have h2 (z : ℝ × Y) : deriv (fun t => q (t, z.2)) z.1 = fderiv ℝ q z (1, 0) :=
    ((hq.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv
  have h3 : ContDiff ℝ ∞ fun z : ℝ × Y => star (q z) * deriv (fun t => q (t, z.2)) z.1 := by
    simp only [h2]
    exact (PropertyP.conjugation.contDiff.comp hq).mul
      ((hq.fderiv_right (by simp)).clm_apply contDiff_const)
  have h4 (w : ℍ[ℝ]) : w.imI = inner ℝ (imUnit 0) w ∧ w.imJ = inner ℝ (imUnit 1) w ∧
      w.imK = inner ℝ (imUnit 2) w := by
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    refine ⟨?_, ?_, ?_⟩
    · show w.imI = 0 * w.re - 1 * -w.imI - 0 * -w.imJ - 0 * -w.imK
      ring
    · show w.imJ = 0 * w.re - 0 * -w.imI - 1 * -w.imJ - 0 * -w.imK
      ring
    · show w.imK = 0 * w.re - 0 * -w.imI - 0 * -w.imJ - 1 * -w.imK
      ring
  simp only [alongCurve, fun w => (h4 w).1, fun w => (h4 w).2.1, fun w => (h4 w).2.2]
  exact (((contDiff_const.inner ℝ h3).smul (h1 0)).add ((contDiff_const.inner ℝ h3).smul
    (h1 1))).add ((contDiff_const.inner ℝ h3).smul (h1 2))

end IsReading

end FurtherProofs.InstantonKnot
