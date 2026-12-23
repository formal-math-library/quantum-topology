/-
An arc around a boundary puncture through the faces of an ideal triangulation.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.CornerStrip
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.FaceChain
import Canon.Lemmas.QuantumTrace.BadArc.CornerCusp
import Canon.Lemmas.QuantumTrace.BadArc.FanArc
import Canon.Lemmas.QuantumTrace.BadArc.FanTransverse
import Canon.Lemmas.Skein.VerticalArcLift

/-!
# Arcs around the boundary punctures of a triangulated surface

Near a boundary puncture a smooth ideal triangulation is a fan of corners of its triangles.  A small
half-circle around the puncture cuts off the corners one after another.

## Main results

* `FurtherTheorems.SLnInjective.exists_halfCircle`: the half-circle in the space glued from triangles.
-/

open scoped Manifold ContDiff Topology
open Set Function Surface

universe u v

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein RiseArcs

/-- A point of the right half-plane lies on the half-circle of its radius. -/
theorem exists_eq_halfCircle {w : EuclideanSpace ℝ (Fin 2)} (h0 : 0 ≤ w 0) (hw : w ≠ 0) :
    ∃ t ∈ Icc (0 : ℝ) 1,
      !₂[‖w‖ * Real.sin (Real.pi * t), -(‖w‖ * Real.cos (Real.pi * t))] = w := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hsq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have habs := abs_le.1 (PiLp.norm_apply_le w 1)
  have hpi := Real.pi_pos
  refine ⟨Real.arccos (-w 1 / ‖w‖) / Real.pi, ⟨div_nonneg (Real.arccos_nonneg _) hpi.le,
    (div_le_one hpi).2 (Real.arccos_le_pi _)⟩, ?_⟩
  rw [mul_div_cancel₀ _ hpi.ne', Real.sin_arccos, Real.cos_arccos
    ((le_div_iff₀ hn).2 (by linarith)) ((div_le_one hn).2 (by linarith))]
  ext i
  fin_cases i
  · show ‖w‖ * √(1 - (-w 1 / ‖w‖) ^ 2) = w 0
    rw [← Real.sqrt_sq h0, ← Real.sqrt_sq hn.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    rw [Real.sqrt_sq hn.le]
    field_simp
    linarith
  · show -(‖w‖ * (-w 1 / ‖w‖)) = w 1
    field_simp

section Realization

open IdealRealization

variable {ι : Type u} [Finite ι] [Nonempty ι] {E : Type v} {side : ι → Fin 3 → E}
  [hs : Fact (SideLeTwo side)] {ψ : EuclideanHalfSpace 2 → IdealRealization side}

/-- **A small half-circle around a boundary puncture** of the space glued from triangles, from the
edge which leaves the puncture to the edge which arrives there. -/
theorem exists_halfCircle (hψ : IsOrientedCorner (IdealRealization.orientation (side := side)) ψ) :
    ∃ (f : ι) (i : Fin 3) (ρ : ℝ) (γ : ℝ → IdealRealization side) (b : ℝ → puncturedHalfPlane),
      CuspCycle.IsMixed (doublePerm hs.out) mirrorCorner (leftCorners ι) (Sum.inl f, i) ∧
      0 < ρ ∧ ρ < 1 / 4 ∧ IsArcs (𝓡∂ 2) (fun _ : Fin 1 => γ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧ bCuspMapC hs.out (γ t) =
        bCuspCentre hs.out (Sum.inl f, i) +
          ρ * Complex.exp ((Real.pi * t - Real.pi / 2 : ℝ) * Complex.I)) ∧
      ContinuousOn b (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ψ (shrink (b t)) = γ t) ∧
      (b 0).1.1 1 < 0 ∧ 0 < (b 1).1.1 1 := by
  obtain ⟨f, i, hm, hdeep⟩ := exists_cusp_of_isOrientedCorner hψ
  obtain ⟨V, par, pl, hV, hpc, hΦ⟩ := exists_isPlaneCoordinates_cusp hm
  set C := bCuspCentre hs.out (Sum.inl f, i) with hC
  obtain ⟨δ₀, hδ₀, hnear⟩ := hdeep (1 / 4) (by norm_num)
  -- a half-disc of the chart and the distance from the puncture there
  set r : ℝ := min δ₀ 1 with hr_def
  have hr : 0 < r := lt_min hδ₀ one_pos
  have hr3 : r ≤ 3 := (min_le_right _ _).trans (by norm_num)
  set N : EuclideanHalfSpace 2 → ℝ := fun x => ‖bCuspMapC hs.out (ψ x) - C‖ with hN
  have hmem : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → ‖x.1‖ ≤ r → ψ x ∈ cuspDomain side ∧ N x < 1 / 4 :=
    fun x hx hxr => ⟨(hnear x hx (hxr.trans (min_le_left _ _))).1,
      (hnear x hx (hxr.trans (min_le_left _ _))).2.1⟩
  have hNpl : ∀ z (hz : z ∈ V), bCuspMapC hs.out z - C = ⟨pl ⟨z, hz⟩ 0, pl ⟨z, hz⟩ 1⟩ :=
    fun z hz => by rw [hΦ ⟨z, hz⟩, add_sub_cancel_left]
  have hNpos : ∀ x : EuclideanHalfSpace 2, x ≠ 0 → ‖x.1‖ ≤ r → 0 < N x := fun x hx hxr => by
    have hz := (hV (ψ x)).2 (hmem x hx hxr)
    refine norm_pos_iff.2 fun h0 => (hpc.pl_mem ⟨ψ x, hz⟩).2.1 ?_
    rw [hNpl _ hz] at h0
    ext j
    fin_cases j
    exacts [congrArg Complex.re h0, congrArg Complex.im h0]
  have hne : ∀ x : EuclideanHalfSpace 2, 0 < ‖x.1‖ → x ≠ 0 := fun x hx h0 => by
    rw [h0] at hx
    exact norm_pos_iff.1 hx rfl
  -- the distance has a minimum on the half-circle of the chart
  have hK : IsCompact {x : EuclideanHalfSpace 2 | ‖x.1‖ = r} := by
    have h1 : IsClosed {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0} :=
      isClosed_le continuous_const (by fun_prop)
    have h2 : {x : EuclideanHalfSpace 2 | ‖x.1‖ = r} = Subtype.val ⁻¹' Metric.sphere 0 r :=
      Set.ext fun x => mem_sphere_zero_iff_norm.symm
    rw [h2]
    exact h1.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_sphere _ r)
  have hnorm : ∀ a : ℝ, 0 ≤ a → ‖(halfPlanePt a 0).1‖ = a := fun a ha => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change √(‖max a 0‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = a
    rw [max_eq_left ha, norm_zero, Real.norm_of_nonneg ha]
    simpa using Real.sqrt_sq ha
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn ⟨halfPlanePt r 0, hnorm r hr.le⟩
    (f := N) fun x hx => by
      have h1 : x ≠ 0 := hne x (hx.symm ▸ hr)
      exact ((continuousAt_bCuspMapC (hmem x h1 hx.le).1).comp ((hψ.1 x h1).contMDiffAt
        (isOpen_compl_zero.mem_nhds h1)).continuousAt).sub continuousAt_const |>.norm
          |>.continuousWithinAt
  have hx₀0 : x₀ ≠ 0 := hne x₀ (hx₀.symm ▸ hr)
  obtain ⟨δ₁, hδ₁, hnear₁⟩ := hdeep (N x₀) (hNpos x₀ hx₀0 hx₀.le)
  -- a point of the chart nearer to the puncture, and the half-circle through it
  set a : ℝ := min δ₁ r / 2 with ha_def
  have ha : 0 < a := half_pos (lt_min hδ₁ hr)
  have har : a < r := (half_lt_self (lt_min hδ₁ hr)).trans_le (min_le_right _ _)
  have haδ : a ≤ δ₁ := (half_lt_self (lt_min hδ₁ hr)).le.trans (min_le_left _ _)
  set x₁ : EuclideanHalfSpace 2 := halfPlanePt a 0 with hx₁_def
  have hx₁ : ‖x₁.1‖ = a := hnorm a ha.le
  have hx₁0 : x₁ ≠ 0 := hne x₁ (hx₁.symm ▸ ha)
  have hz₁ : ψ x₁ ∈ V := (hV _).2 (hmem x₁ hx₁0 (hx₁.trans_le har.le))
  set w := pl ⟨ψ x₁, hz₁⟩ with hw_def
  obtain ⟨hw0, hwne, hw4⟩ := hpc.pl_mem ⟨ψ x₁, hz₁⟩
  have hNw : N x₁ = ‖w‖ := by
    rw [hN]
    simp only
    rw [hNpl _ hz₁, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
    simp [Real.norm_eq_abs, sq_abs, hw_def]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hwne
  obtain ⟨t₁, ht₁, hwt⟩ := exists_eq_halfCircle hw0 hwne
  set γ : ℝ → IdealRealization side := fun t => (par !₂[‖w‖ * Real.sin (Real.pi * t),
    -(‖w‖ * Real.cos (Real.pi * t))] : V) with hγ_def
  have hγΦ := bCuspMapC_par_halfCircle hV hpc hΦ hwpos hw4
  have hT := isTangleParam_verticalBand_par_halfCircle hpc hwpos hw4 (w := 1 / 4) (by norm_num)
    (by norm_num)
  have hγ : IsArcs (𝓡∂ 2) (fun _ : Fin 1 => γ) :=
    ⟨fun _ => VerticalArcTangle.contMDiffOn_curve hT,
      fun _ _ => VerticalArcTangle.mfderivWithin_curve_ne_zero hT, fun _ t ht t' ht' e =>
        (DiscArc.isArc_halfCircle hwpos hw4).injOn ht ht' (by
          have h1 := congrArg pl (Subtype.ext e)
          rwa [hpc.pl_par _ (DiscArc.halfCircle_mem_halfDisc hwpos hw4 ht),
            hpc.pl_par _ (DiscArc.halfCircle_mem_halfDisc hwpos hw4 ht')] at h1),
      fun _ _ => VerticalArcTangle.curve_mem_boundary_iff hT⟩
  have hγx : γ t₁ = ψ x₁ := by
    rw [hγ_def]
    simp only
    rw [hwt, hpc.par_pl]
  have him : ∀ t ∈ Icc (0 : ℝ) 1, (bCuspMapC hs.out (γ t)).im - C.im =
      -(‖w‖ * Real.cos (Real.pi * t)) := fun t ht => by
    rw [(hγΦ t ht).2, Complex.add_im, add_sub_cancel_left, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi_div_two, mul_neg]
  -- the half-circle lies in the half-disc of the chart
  have hsub : γ '' Icc 0 1 ⊆ ψ '' {x | x ≠ 0 ∧ ‖x.1‖ < r} := by
    refine subset_image_of_isPreconnected hψ hr3 (isPreconnected_Icc.image _
      (hγ.contMDiffOn 0).continuousOn) ⟨ψ x₁, ⟨t₁, ht₁, hγx⟩, x₁, ⟨hx₁0, hx₁.trans_lt har⟩, rfl⟩
      fun x hx => ?_
    rintro ⟨t, ht, hxt⟩
    have h1 : N x = ‖w‖ := by
      rw [hN]
      simp only
      rw [← hxt, (hγΦ t ht).2, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
        mul_one, Complex.norm_real, norm_norm]
    have h2 : N x₀ ≤ N x := hmin hx
    have h3 : N x₁ < N x₀ := (hnear₁ x₁ hx₁0 (hx₁.trans_le haδ)).2.1
    linarith
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : puncturedHalfPlane,
      ψ (shrink z) = γ t ∧ ‖(shrink z).1‖ < r := fun t ht => by
    obtain ⟨x, ⟨h0, hx⟩, hxt⟩ := hsub (mem_image_of_mem γ ht)
    obtain ⟨z, rfl⟩ := exists_shrink_eq h0 (hx.trans_le hr3)
    exact ⟨z, hxt, hx⟩
  have : Nonempty puncturedHalfPlane := ⟨⟨x₁, hx₁0⟩⟩
  choose! b hb hbr using hex
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 → (b t).1.1 1 ≠ 0 ∧
      ((b t).1.1 1 < 0 → (bCuspMapC hs.out (γ t)).im < C.im) ∧
      (0 < (b t).1.1 1 → C.im < (bCuspMapC hs.out (γ t)).im) := fun t ht h01 => by
    have h1 := (hγ.mem_boundary_iff 0 t ht).2 h01
    rw [← hb t ht, hψ.2.2.2.1 _ (shrink_ne_zero _)] at h1
    obtain ⟨q, hq, hqs⟩ := exists_shrink_apply (b t)
    have h2 := hnear _ (shrink_ne_zero (b t)) ((hbr t ht).le.trans (min_le_left _ _))
    rw [hb t ht] at h2
    refine ⟨fun h3 => ?_, fun h3 => h2.2.2.1 h1 ?_, fun h3 => h2.2.2.2 h1 ?_⟩
    · refine shrink_ne_zero (b t) (PuncturedHalfPlane.ext_val h1 ?_)
      exact (hqs 1).trans (by rw [h3, mul_zero]; rfl)
    · rw [hqs 1]
      exact mul_neg_of_pos_of_neg hq h3
    · rw [hqs 1]
      exact mul_pos hq h3
  have h0 := him 0 (by simp)
  have h1 := him 1 (by simp)
  rw [mul_zero, Real.cos_zero] at h0
  rw [mul_one, Real.cos_pi] at h1
  refine ⟨f, i, ‖w‖, γ, b, hm, hwpos, hw4, hγ, hγΦ, (isOpenEmbedding_comp_shrink hψ).isInducing
    |>.continuousOn_iff.2 ((hγ.contMDiffOn 0).continuousOn.congr hb), hb, ?_, ?_⟩
  · obtain ⟨e1, -, e2⟩ := hend 0 (by simp) (.inl rfl)
    exact e1.lt_or_gt.resolve_right fun e3 => by linarith [e2 e3]
  · obtain ⟨e1, e2, -⟩ := hend 1 (by simp) (.inr rfl)
    exact e1.lt_or_gt.resolve_left fun e3 => by linarith [e2 e3]

end Realization

end FurtherTheorems.SLnInjective
