/-
Spanning discs of a closed curve in general position to another closed curve.
-/
import Canon.Lemmas.FurtherNotions.LinkingNumber.ImmersedDisc
import Canon.Lemmas.FurtherNotions.LinkingNumber.SpanningDisc
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The classical definition of the linking number

The classical definition of the linking number of two disjoint closed curves `A` and `B` in `ℝ³`
rests on a disc spanned by `A` that meets `B` transversally in finitely many points. This file
proves that such discs exist and concludes that the classical definition is `Knot.lk`.

## Main results

* `FurtherNotions.LinkingNumber.nonempty_spanningDisc`: an immersed closed curve spans an immersed disc.
* `FurtherNotions.LinkingNumber.SpanningDisc.exists_isTransverse`: a spanning disc can be moved a little
  to become transverse to `B`.
* `FurtherNotions.LinkingNumber.lk_eq_iff_exists_spanningDisc`: the linking number `Knot.lk A B` is the
  intersection number with `B` of a transverse disc spanned by `A`.
-/

open Complex Metric Set Knot MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.LinkingNumber

variable {A B : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The closed unit disc has unique derivatives. -/
theorem uniqueDiffOn_disc : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]
    exact nonempty_ball.2 one_pos)

/-- Every smooth immersed closed curve in `ℝ³` spans an immersed disc. -/
theorem nonempty_spanningDisc (hA : ContDiff ℝ ∞ A) (hpA : Function.Periodic A (2 * Real.pi))
    (himm : ∀ s, deriv A s ≠ 0) : Nonempty (SpanningDisc A) := by
  obtain ⟨F, hF, hinj, hbd⟩ := exists_immersion hA hpA himm
  exact ⟨{
    toFun := F
    contDiffOn := hF.contDiffOn
    injective_fderivWithin := fun z hz => by
      rw [((hF.differentiable (by simp)) z).fderivWithin (uniqueDiffOn_disc z hz)]
      exact hinj z (mem_closedBall_zero_iff.1 hz)
    angle := id
    contDiff_angle := contDiff_id
    deriv_angle_pos := fun s => by simp
    angle_add_two_pi := fun s => rfl
    apply_exp_angle := hbd }⟩

namespace SpanningDisc

variable (D : SpanningDisc A)

/-- The differential of a spanning disc is bounded below. -/
theorem exists_pos_le_norm_differential :
    ∃ c > 0, ∀ z, ‖z‖ ≤ 1 → ∀ w, c * ‖w‖ ≤ ‖D.differential z w‖ := by
  have hc : ContinuousOn D.differential (closedBall (0 : ℂ) 1) :=
    D.contDiffOn.continuousOn_fderivWithin uniqueDiffOn_disc (by simp)
  have hc' : ContinuousOn (fun p : ℂ × ℂ => ‖D.differential p.1 p.2‖)
      (closedBall 0 1 ×ˢ sphere 0 1) :=
    ((hc.comp continuousOn_fst fun p hp => hp.1).clm_apply continuousOn_snd).norm
  obtain ⟨p, hp, hmin⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_sphere (0 : ℂ) 1)).exists_isMinOn ⟨(0, 1), by simp⟩ hc'
  have hp2 : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.1 hp.2
  refine ⟨‖D.differential p.1 p.2‖, norm_pos_iff.2 fun h => ?_, fun z hz w => ?_⟩
  · have h1 := (map_eq_zero_iff _ (D.injective_fderivWithin p.1 hp.1)).1 h
    rw [h1, norm_zero] at hp2
    exact zero_ne_one hp2
  · rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    have h1 := hmin (a := (z, (‖w‖⁻¹ : ℝ) • w)) ⟨mem_closedBall_zero_iff.2 hz, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw']⟩
    have h2 : ‖D.differential p.1 p.2‖ ≤ ‖D.differential z ((‖w‖⁻¹ : ℝ) • w)‖ := h1
    rwa [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul,
      le_div_iff₀ (norm_pos_iff.2 hw)] at h2

/-- The function that vanishes on the boundary of the disc and pushes the interior. -/
def bump (z : ℂ) : ℝ := 1 - normSq z

/-- The bump is smooth. -/
theorem contDiff_bump {n : WithTop ℕ∞} : ContDiff ℝ n bump := by
  have h : bump = fun z => 1 - (z.re * z.re + z.im * z.im) := funext fun z => by
    rw [bump, normSq_apply]
  rw [h]
  exact contDiff_const.sub ((reCLM.contDiff.mul reCLM.contDiff).add
    (imCLM.contDiff.mul imCLM.contDiff))

/-- The bump is not negative on the disc. -/
theorem bump_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ bump z := by
  rw [bump, normSq_eq_norm_sq, sub_nonneg]
  exact pow_le_one₀ (norm_nonneg z) hz

/-- The bump is positive in the interior of the disc. -/
theorem bump_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < bump z := by
  rw [bump, normSq_eq_norm_sq, sub_pos]
  exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero

/-- The derivative of the bump is at most `2` in the unit disc. -/
theorem norm_fderiv_bump_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖fderiv ℝ bump z‖ ≤ 2 := by
  have h1 : bump = fun z => 1 - ‖z‖ ^ 2 := funext fun z => by rw [bump, normSq_eq_norm_sq]
  have h2 : HasFDerivAt bump (-(2 • innerSL ℝ z)) z := by
    rw [h1]
    exact (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1
  rw [h2.fderiv, norm_neg, two_smul]
  refine (norm_add_le _ _).trans ?_
  rw [innerSL_apply_norm]
  linarith

/-- The disc pushed by the vector `v` in its interior. -/
def push (v : EuclideanSpace ℝ (Fin 3)) (z : ℂ) : EuclideanSpace ℝ (Fin 3) := D z + bump z • v

/-- The differential of the pushed disc. -/
theorem hasFDerivWithinAt_push (v : EuclideanSpace ℝ (Fin 3)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasFDerivWithinAt (D.push v) (D.differential z + (fderiv ℝ bump z).smulRight v)
      (closedBall 0 1) z :=
  (D.contDiffOn.differentiableOn (by simp) z (mem_closedBall_zero_iff.2 hz)).hasFDerivWithinAt.add
    (((contDiff_bump (n := 1)).differentiable one_ne_zero
      z).hasFDerivAt.hasFDerivWithinAt.smul_const v)

/-- The disc pushed by a small vector is still a spanning disc. -/
theorem exists_forall_push : ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ < c →
    ∃ D' : SpanningDisc A, D'.toFun = D.push v := by
  obtain ⟨c, hc, hD⟩ := D.exists_pos_le_norm_differential
  refine ⟨c / 2, half_pos hc, fun v hv => ⟨{
    toFun := D.push v
    contDiffOn := D.contDiffOn.add (contDiff_bump.contDiffOn.smul contDiffOn_const)
    injective_fderivWithin := fun z hz => ?_
    angle := D.angle
    contDiff_angle := D.contDiff_angle
    deriv_angle_pos := D.deriv_angle_pos
    angle_add_two_pi := D.angle_add_two_pi
    apply_exp_angle := fun s => ?_ }, rfl⟩⟩
  · have hz' := mem_closedBall_zero_iff.1 hz
    rw [(D.hasFDerivWithinAt_push v hz').fderivWithin (uniqueDiffOn_disc z hz),
      injective_iff_map_eq_zero]
    intro w hw
    by_contra hw0
    have h1 : D.differential z w = -(fderiv ℝ bump z w • v) := eq_neg_of_add_eq_zero_left hw
    have h2 := hD z hz' w
    rw [h1, norm_neg, norm_smul] at h2
    have h3 : ‖fderiv ℝ bump z w‖ ≤ 2 * ‖w‖ :=
      ((fderiv ℝ bump z).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_bump_le hz') (norm_nonneg w))
    have h4 : 0 < ‖w‖ := norm_pos_iff.2 hw0
    nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg v), mul_pos h4 (sub_pos.2 hv)]
  · have h1 : bump (exp (D.angle s * I)) = 0 := by
      rw [bump, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
      norm_num
    rw [push, h1, zero_smul, add_zero]
    exact D.apply_exp_angle s

/-- The vector by which the disc must be pushed to make its point `p.1` meet the point of `B` with
the parameter `p.2`. -/
def meet (B : ℝ → EuclideanSpace ℝ (Fin 3)) (p : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (bump p.1)⁻¹ • (B p.2 - D p.1)

/-- Where the disc pushed by `v` meets `B`, the vector of the push is `v`. -/
theorem meet_eq {v : EuclideanSpace ℝ (Fin 3)} {p : ℂ × ℝ} (hp : ‖p.1‖ < 1)
    (h : D.push v p.1 = B p.2) : D.meet B p = v := by
  rw [meet, ← h, push, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (bump_pos hp).ne', one_smul]

/-- The vector of the push depends differentiably on the two points. -/
theorem differentiableAt_meet (hB : ContDiff ℝ ∞ B) {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) :
    DifferentiableAt ℝ (D.meet B) p := by
  have h1 : DifferentiableAt ℝ (fun p : ℂ × ℝ => bump p.1) p :=
    ((contDiff_bump (n := 1)).differentiable one_ne_zero).comp differentiable_fst p
  have h2 : DifferentiableAt ℝ (fun p : ℂ × ℝ => B p.2) p :=
    (hB.differentiable (by simp)).comp differentiable_snd p
  have h3 : DifferentiableAt ℝ (fun p : ℂ × ℝ => D p.1) p :=
    (D.hasFDerivAt hp).differentiableAt.comp p differentiableAt_fst
  exact (h1.inv (bump_pos hp).ne').smul (h2.sub h3)

/-- The differential of `meet` at a crossing of the pushed disc with `B`. -/
theorem bump_smul_fderiv_meet (hB : ContDiff ℝ ∞ B) {v : EuclideanSpace ℝ (Fin 3)} {p : ℂ × ℝ}
    (hp : ‖p.1‖ < 1) (h : D.push v p.1 = B p.2) (w : ℂ) (t : ℝ) :
    bump p.1 • fderiv ℝ (D.meet B) p (w, t) =
      t • deriv B p.2 - (D.differential p.1 w + fderiv ℝ bump p.1 w • v) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℝ => bump p.1)
      ((fderiv ℝ bump p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (((contDiff_bump (n := 1)).differentiable one_ne_zero) p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℂ × ℝ => B p.2)
      ((fderiv ℝ B p.2).comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) p :=
    ((hB.differentiable (by simp)) p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : ℂ × ℝ => D p.1)
      ((D.differential p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (D.hasFDerivAt hp).comp p hasFDerivAt_fst
  have h4 := h1.smul (D.differentiableAt_meet hB hp).hasFDerivAt
  have h5 : (fun p : ℂ × ℝ => bump p.1 • D.meet B p) =ᶠ[𝓝 p] fun p => B p.2 - D p.1 := by
    have h6 : ∀ᶠ q : ℂ × ℝ in 𝓝 p, ‖q.1‖ < 1 :=
      (continuous_fst.norm).continuousAt.eventually_lt continuousAt_const hp
    filter_upwards [h6] with q hq
    rw [meet, smul_smul, mul_inv_cancel₀ (bump_pos hq).ne', one_smul]
  have h7 := congrArg (fun L => L (w, t)) (h4.unique ((h2.sub h3).congr_of_eventuallyEq h5))
  simp only [D.meet_eq hp h, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h7
  have h8 : fderiv ℝ B p.2 t = t • deriv B p.2 := by
    rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
  rw [h8] at h7
  rw [eq_sub_of_add_eq h7]
  abel

/-- A disc meets `B` transversally at a crossing if no tangent vector of the disc is tangent to
`B`. -/
theorem frameDet_ne_zero {p : ℂ × ℝ} (h : ∀ (w : ℂ) (t : ℝ),
    D.differential p.1 w = t • deriv B p.2 → w = 0 ∧ t = 0) : D.frameDet B p ≠ 0 := by
  intro h0
  rw [frameDet, tripleProduct] at h0
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have h1 : D.differential p.1 (v 0 + v 1 * I) = (-v 2) • deriv B p.2 := by
    have h2 : ((v 0 : ℂ) + v 1 * I) = v 0 • (1 : ℂ) + v 1 • I := by
      rw [real_smul, real_smul, mul_one]
    rw [h2, map_add, map_smul, map_smul]
    ext i
    have h3 := congrFun hv0 i
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h3
    fin_cases i <;> simp at h3 ⊢ <;> linarith
  obtain ⟨h2, h3⟩ := h _ _ h1
  have h4 := congrArg re h2
  have h5 := congrArg im h2
  simp at h3 h4 h5
  refine hv (funext fun i => ?_)
  fin_cases i
  · exact h4
  · exact h5
  · exact h3

/-- A disc that meets `B` only in its interior, and there transversally, meets it in finitely many
points. -/
theorem isTransverse_of_forall (hB : ContDiff ℝ ∞ B) (hne : ∀ s t, A s ≠ B t)
    (h : ∀ p : ℂ × ℝ, ‖p.1‖ < 1 → D p.1 = B p.2 → ∀ (w : ℂ) (t : ℝ),
      D.differential p.1 w = t • deriv B p.2 → w = 0 ∧ t = 0) : D.IsTransverse B := by
  have hlt : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → D p.1 = B p.2 → ‖p.1‖ < 1 := fun p hp hpB =>
    lt_of_le_of_ne hp fun h1 => D.ne_of_norm_eq_one hne h1 _ hpB
  refine ⟨?_, fun p hp => D.frameDet_ne_zero (h p (hlt p hp.1 hp.2.2) hp.2.2)⟩
  set C : Set (ℂ × ℝ) := closedBall 0 1 ×ˢ Icc 0 (2 * Real.pi)
  have hC : IsCompact C := (isCompact_closedBall _ _).prod isCompact_Icc
  have hcont : ContinuousOn (fun p : ℂ × ℝ => D p.1 - B p.2) C :=
    (D.contDiffOn.continuousOn.comp continuousOn_fst fun p hp => hp.1).sub
      (hB.continuous.comp continuous_snd).continuousOn
  have hK : IsCompact (C ∩ (fun p : ℂ × ℝ => D p.1 - B p.2) ⁻¹' {0}) :=
    hC.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hC.isClosed isClosed_singleton)
      inter_subset_left
  refine (hK.finite (isDiscrete_iff_nhdsNE.2 fun p hp => ?_)).subset fun p hp =>
    ⟨⟨mem_closedBall_zero_iff.2 hp.1, Ico_subset_Icc_self hp.2.1⟩, sub_eq_zero.2 hp.2.2⟩
  have hpB : D p.1 = B p.2 := sub_eq_zero.1 hp.2
  have hp1 := hlt p (mem_closedBall_zero_iff.1 hp.1.1) hpB
  have h2 : HasFDerivAt (fun p : ℂ × ℝ => B p.2)
      ((fderiv ℝ B p.2).comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) p :=
    ((hB.differentiable (by simp)) p.2).hasFDerivAt.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : ℂ × ℝ => D p.1)
      ((D.differential p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (D.hasFDerivAt hp1).comp p hasFDerivAt_fst
  have h4 := (h3.sub h2).eventually_ne (c := 0) (by
    obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith
      (((D.differential p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ) -
        (fderiv ℝ B p.2).comp (ContinuousLinearMap.snd ℝ ℂ ℝ) :
          ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) : ℂ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (by
        rw [LinearMap.ker_eq_bot']
        rintro ⟨w, t⟩ hwt
        have h5 : D.differential p.1 w - fderiv ℝ B p.2 t = 0 := hwt
        have h8 : fderiv ℝ B p.2 t = t • deriv B p.2 := by
          rw [← fderiv_apply_one_eq_deriv, ← map_smul, smul_eq_mul, mul_one]
        rw [h8] at h5
        obtain ⟨rfl, rfl⟩ := h p hp1 hpB w t (sub_eq_zero.1 h5)
        rfl)
    exact ⟨K, hK⟩)
  rw [← disjoint_iff, Filter.disjoint_principal_right]
  filter_upwards [h4] with q hq hq'
  exact hq hq'.2

/-- **General position.** A spanning disc can be moved by as little as one likes, with its boundary
fixed, to meet a closed curve `B` disjoint from its boundary transversally in finitely many
points. -/
theorem exists_isTransverse (hB : ContDiff ℝ ∞ B) (hne : ∀ s t, A s ≠ B t) {ε : ℝ} (hε : 0 < ε) :
    ∃ D' : SpanningDisc A, D'.IsTransverse B ∧ ∀ z, ‖z‖ ≤ 1 → ‖D' z - D z‖ < ε := by
  obtain ⟨c, hc, hpush⟩ := D.exists_forall_push
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun y => D.meet B (e y)
  have hG : ∀ y, ‖(e y).1‖ < 1 →
      HasFDerivAt G ((fderiv ℝ (D.meet B) (e y)).comp
        (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ)) y :=
    fun y hy => (D.differentiableAt_meet hB hy).hasFDerivAt.comp y e.hasFDerivAt
  -- the vectors that do not give a transverse disc form a null set
  have hnull := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) (f := G)
    (s := {y | ‖(e y).1‖ < 1 ∧ ((fderiv ℝ (D.meet B) (e y)).comp
      (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ)).det = 0})
    (fun y hy => (hG y hy.1).hasFDerivWithinAt) fun y hy => hy.2
  obtain ⟨v, hv, hvG⟩ : (ball (0 : EuclideanSpace ℝ (Fin 3)) (min c ε) \ G '' _).Nonempty :=
    nonempty_of_measure_ne_zero (μ := volume) (by
      rw [measure_sdiff_null hnull]
      exact (measure_ball_pos _ _ (lt_min hc hε)).ne')
  rw [mem_ball_zero_iff] at hv
  obtain ⟨D', hD'⟩ := hpush v (hv.trans_le (min_le_left _ _))
  refine ⟨D', D'.isTransverse_of_forall hB hne fun p hp hpB w t hwt => ?_, fun z hz => ?_⟩
  · rw [hD'] at hpB
    have h1 : D'.differential p.1 = D.differential p.1 + (fderiv ℝ bump p.1).smulRight v := by
      rw [differential, hD']
      exact (D.hasFDerivWithinAt_push v hp.le).fderivWithin
        (uniqueDiffOn_disc _ (mem_closedBall_zero_iff.2 hp.le))
    have h2 := D.bump_smul_fderiv_meet hB hp hpB w t
    rw [h1] at hwt
    have h3 : D.differential p.1 w + fderiv ℝ bump p.1 w • v = t • deriv B p.2 := hwt
    rw [h3, sub_self] at h2
    have h4 := (smul_eq_zero.1 h2).resolve_left (bump_pos hp).ne'
    -- the differential is invertible at the crossing
    have h5 : ((fderiv ℝ (D.meet B) p).comp
        (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℝ)).det ≠ 0 := fun h0 => by
      refine hvG ⟨e.symm p, ⟨?_, ?_⟩, ?_⟩
      · rwa [e.apply_symm_apply]
      · rwa [e.apply_symm_apply]
      · show D.meet B (e (e.symm p)) = v
        rw [e.apply_symm_apply]
        exact D.meet_eq hp hpB
    have h6 := (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _ h5).injective
      (a₁ := e.symm (w, t)) (a₂ := 0) (by
        rw [map_zero]
        show fderiv ℝ (D.meet B) p (e (e.symm (w, t))) = 0
        rw [e.apply_symm_apply, h4])
    have h7 := congrArg e h6
    rw [e.apply_symm_apply, map_zero] at h7
    exact Prod.mk.inj h7
  · rw [hD', push, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (bump_nonneg hz)]
    have h1 : bump z ≤ 1 := by
      rw [bump]
      linarith [normSq_nonneg z]
    exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans_lt (hv.trans_le (min_le_right _ _))

end SpanningDisc

/-- **The classical definition of the linking number.** Let `A` and `B` be disjoint smooth closed
curves in `ℝ³`, and let `A` be immersed. Then `lk(A, B)` is the integer `n` for which some immersed
disc spanned by `A` and transverse to `B` meets `B` in `n` points, counted with signs. Such discs
exist, and by `SpanningDisc.intersectionNumber_eq_lk` they all give the same integer. -/
theorem lk_eq_iff_exists_spanningDisc (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hpA : Function.Periodic A (2 * Real.pi)) (hpB : Function.Periodic B (2 * Real.pi))
    (himm : ∀ s, deriv A s ≠ 0) (hne : ∀ s t, A s ≠ B t) (n : ℤ) :
    lk A B = n ↔ ∃ D : SpanningDisc A, D.IsTransverse B ∧ D.intersectionNumber B = n := by
  constructor
  · rintro rfl
    obtain ⟨D⟩ := nonempty_spanningDisc hA hpA himm
    obtain ⟨D', hD', -⟩ := D.exists_isTransverse hB hne one_pos
    exact ⟨D', hD', D'.intersectionNumber_eq_lk hB hpB hne hD'⟩
  · rintro ⟨D, hD, rfl⟩
    exact (D.intersectionNumber_eq_lk hB hpB hne hD).symm

end FurtherNotions.LinkingNumber
