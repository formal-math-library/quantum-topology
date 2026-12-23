/-
Odd tori next to the ends which a plug makes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.OddGraphs
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.PlugTube
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Trade

/-!
# Odd tori next to the ends

The covering of the product of the plane and a banded surface with a plug has an end at the time
`1`.  Next to this end the angle of the covering has an odd torus as a fibre.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.exists_isPart_endTorus`
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Complex Filter Set Metric Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open Canon.Band (phase contDiff_phase phase_eq_exp_pi_iff)

/-- The product of the phase across a band and a plug is a coordinate near the zero with positive
imaginary part. -/
theorem IsPlug.exists_chart {U : ℂ → ℂ} (hU : IsPlug U) : ∃ (G : ℂ → ℂ) (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧
    (∀ w ∈ ball (0 : ℂ) ε, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G w ∧ ‖G w - I‖ < 1 / 4 ∧
      phase (G w).re * U (G w) = w) ∧
    ∀ z : ℂ, -(1 / 2) ≤ z.im → ‖U z‖ < ε → G (phase z.re * U z) = z := by
  let W : ℂ → ℂ := fun z => phase z.re * U z
  have hW : ContDiff ℝ ∞ W := (contDiff_phase.comp reCLM.contDiff).mul hU.contDiff
  have h0 : U I = 0 := (hU.eq_zero_iff I).2 (.inl rfl)
  have hW0 : W I = 0 := by simp [W, h0]
  have h1 : HasFDerivAt W (-((2 * I) • conjCLE.toContinuousLinearMap)) I := by
    have h2 : HasFDerivAt U ((2 * I) • conjCLE.toContinuousLinearMap) I := by
      have h3 : HasFDerivAt (fun z => 2 * I * conj (z - I))
          ((2 * I) • conjCLE.toContinuousLinearMap) I :=
        (conjCLE.toContinuousLinearMap.hasFDerivAt.comp I
          ((hasFDerivAt_id I).sub_const I)).const_mul (2 * I)
      exact h3.congr_of_eventuallyEq hU.eventually_pos
    have h3 : DifferentiableAt ℝ (fun z : ℂ => (phase z.re : ℂ)) I :=
      ((contDiff_phase.comp reCLM.contDiff).differentiable (by simp)) I
    refine (h3.hasFDerivAt.mul h2).congr_fderiv ?_
    simp [h0, phase_eq_exp_pi_iff.2 (rfl : (0 : ℝ) = 0)]
  obtain ⟨Φ, hΦ, hΦW⟩ := isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun _ => hW.contDiffAt) h1 (by
      have h2 : 2 * I ≠ 0 := by simp
      refine ⟨fun v w h => conjCLE.injective (mul_left_cancel₀ h2 (neg_injective h)), fun w => ?_⟩
      exact ⟨conj (-w / (2 * I)), by
        show -(2 * I * conj (conj (-w / (2 * I)))) = w
        rw [conj_conj, mul_div_cancel₀ _ h2, neg_neg]⟩)
  have hΦ0 : Φ I = 0 := (hΦW hΦ).symm.trans hW0
  have hN : IsOpen (Φ.source ∩ ball I (1 / 4)) := Φ.open_source.inter isOpen_ball
  obtain ⟨ε, hε, h2⟩ : ∃ ε > 0, ball 0 ε ⊆ Φ.target ∩ Φ.symm ⁻¹' ball I (1 / 4) := by
    refine Metric.isOpen_iff.1 (Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
      Φ.open_target isOpen_ball) 0 ⟨hΦ0 ▸ Φ.map_source' hΦ, ?_⟩
    have h3 : Φ.symm 0 = I := by
      rw [← hΦ0]
      exact Φ.left_inv' hΦ
    exact (congrArg (· ∈ ball I (1 / 4)) h3).mpr (mem_ball_self (by norm_num))
  let C : Set ℂ := {z | ‖z‖ ≤ 3 ∧ -(1 / 2) ≤ z.im} \ (Φ.source ∩ ball I (1 / 4))
  have hC : IsCompact C := by
    refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset (((isClosed_le continuous_norm
      continuous_const).inter (isClosed_le continuous_const continuous_im)).sdiff hN) fun z hz => ?_
    simpa using hz.1.1
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn (hU.contDiff.continuous.continuousOn.inv₀
    fun z hz h3 => by
      rcases (hU.eq_zero_iff z).1 h3 with rfl | rfl
      · exact hz.2 ⟨hΦ, by simp⟩
      · have := hz.1.2
        simp at this
        norm_num at this)
  refine ⟨Φ.symm, min ε (max M 1)⁻¹, by positivity, (min_le_right _ _).trans
    (inv_le_one_of_one_le₀ (le_max_right _ _)), fun w hw => ?_, fun z hz hUz => ?_⟩
  · obtain ⟨h3, h4⟩ := h2 (ball_subset_ball (min_le_left _ _) hw)
    refine ⟨⟨Φ.symm, h3, fun _ _ => rfl⟩, mem_ball_iff_norm.1 h4, ?_⟩
    exact (hΦW (Φ.map_target' h3)).trans (Φ.right_inv' h3)
  · have h3 : z ∈ Φ.source := by
      by_contra h3
      have h4 : ‖z‖ ≤ 3 := by
        by_contra! h4
        rw [hU.eq_one z h4.le, norm_one] at hUz
        exact hUz.not_ge ((min_le_right _ _).trans (inv_le_one_of_one_le₀ (le_max_right _ _)))
      have h5 := (hM z ⟨⟨h4, hz⟩, fun h => h3 h.1⟩).trans (le_max_left M 1)
      have h6 : U z ≠ 0 := fun h6 => by
        rcases (hU.eq_zero_iff z).1 h6 with rfl | rfl
        · exact h3 hΦ
        · simp at hz
          norm_num at hz
      rw [Pi.inv_apply, norm_inv, inv_le_comm₀ (norm_pos_iff.2 h6) (by positivity)] at h5
      exact (hUz.trans_le (min_le_right _ _)).not_ge h5
    rw [show (phase z.re : ℂ) * U z = Φ z from hΦW h3]
    exact Φ.left_inv' h3

/-- The disc around `-1`. -/
theorem exists_discPoint_eq {w : ℂ} (h : ‖w + 1‖ < 1 / 2) : ∃ z, discPoint z = w := by
  have h1 : w ∈ (OpenPartialHomeomorph.univBall (-1 : ℂ) (1 / 2)).target := by
    rw [OpenPartialHomeomorph.univBall_target _ (by norm_num), mem_ball_iff_norm, sub_neg_eq_add]
    exact h
  exact ⟨_, (OpenPartialHomeomorph.univBall (-1 : ℂ) (1 / 2)).right_inv h1⟩

namespace BandedSurface

variable (B : BandedSurface) {U : ℂ → ℂ} (hU : IsPlug U) (k : ℕ) [NeZero k]

/-- **The odd torus next to the end** which a plug makes at the time `1`. -/
theorem exists_isPart_endTorus : ∃ (j : torusPiece 0 isLocalFrameOn_planeFrame →
      B.piece hU.isPlaneFun k) (δ : ℝ), 0 < δ ∧ δ < 1 / 2 ∧ Piece.IsPart j ∧
    (∀ x ∈ range j, 1 / 2 < B.time hU.isPlaneFun k x ∧ B.time hU.isPlaneFun k x < 4) ∧
    ∀ x, -(1 / 2) ≤ B.time hU.isPlaneFun k x → ‖(B.base hU.isPlaneFun k x).root‖ < 2 * δ →
      (1 / 2 < B.time hU.isPlaneFun k x ∧ B.time hU.isPlaneFun k x < 4) ∧
      ∀ r ∈ Ioo (1 / 2 * δ) (3 / 2 * δ), (B.base hU.isPlaneFun k x).root *
        ‖(B.base hU.isPlaneFun k x).proj.1‖ = -r * (B.base hU.isPlaneFun k x).proj.1 →
          x ∈ range j := by
  obtain ⟨T, hT, -⟩ := B.neck.exists_tube B.isAnnularBand (a := 0) (m := 1)
    ⟨0, continuous_const, by simp, fun t => by simp [neck]⟩ odd_one B.hasDegree
  obtain ⟨G, ε, hε, hε1, hG, hG'⟩ := hU.exists_chart
  -- the direction of the point of the plane
  let P : EuclideanSpace ℝ (Fin 2) → ℂ := fun s =>
    exp ((2 * Real.pi * ((T.sign : ℤ) * s 0 + T.slope * s 1) : ℝ) * I)
  have hP (s : EuclideanSpace ℝ (Fin 2)) (z : ℂ) :
      (T.point (s.ofLp, z)).1 = Real.exp (logRadius z.im) * P s := by
    rw [ofReal_exp, ← exp_add]
    refine congrArg exp (Complex.ext ?_ ?_) <;> simp
  have hP1 (s) : ‖P s‖ = 1 := norm_exp_ofReal_mul_I _
  have hP0 (s) : P s ≠ 0 := exp_ne_zero _
  have hPc : ContDiff ℝ ∞ P := by
    have h1 : ContDiff ℝ ∞ fun s : EuclideanSpace ℝ (Fin 2) =>
        2 * Real.pi * ((T.sign : ℤ) * s 0 + T.slope * s 1) := by fun_prop
    exact ((ofRealCLM.contDiff.comp h1).mul contDiff_const).cexp
  set δ := ε / 4 with hδ
  have hδ0 : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  let r : ℂ × EuclideanSpace ℝ (Fin 2) → ℂ := fun p => δ * (discPoint p.1 * P p.2)
  have hr (p) : ‖r p‖ = δ * ‖discPoint p.1‖ := by
    rw [norm_mul, norm_mul, hP1, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
  have hr0 (p) : r p ≠ 0 := by
    have := (norm_discPoint_mem p.1).1.1
    refine norm_pos_iff.1 ?_
    rw [hr]
    positivity
  have hrε (p) : r p ^ k ∈ ball (0 : ℂ) ε := by
    have h1 := (norm_discPoint_mem p.1).1.2
    have h2 : ‖r p‖ < ε := by
      rw [hr]
      nlinarith
    rw [mem_ball_zero_iff, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) (h2.le.trans hε1) (NeZero.ne k)).trans_lt h2
  have hrc : Continuous r := continuous_const.mul
    ((isLocalDiffeomorph_discPoint.contMDiff.continuous.comp continuous_fst).mul
      (hPc.continuous.comp continuous_snd))
  let g : ℂ × EuclideanSpace ℝ (Fin 2) → RootSpace k (B.hole hU.isPlaneFun) := fun p =>
    .mk (T.point (p.2.ofLp, G (r p ^ k))) (r p) (hr0 p)
      ((hole_point T hT _).trans (hG _ (hrε p)).2.2)
  let S : (ℂ × EuclideanSpace ℝ (Fin 2)) ≃ₘ⟮𝓘(ℝ, ℂ).prod (𝓡 2), 𝓘(ℝ, ℂ).prod (𝓡 2)⟯
      (ℂ × EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun p => (δ * (p.1 * P p.2), p.2)
      invFun := fun p => (p.1 / P p.2 * (δ : ℂ)⁻¹, p.2)
      left_inv := fun p => Prod.ext (by
        show δ * (p.1 * P p.2) / P p.2 * (δ : ℂ)⁻¹ = p.1
        field_simp [hP0 p.2]) rfl
      right_inv := fun p => Prod.ext (by
        show δ * (p.1 / P p.2 * (δ : ℂ)⁻¹ * P p.2) = p.1
        field_simp [hP0 p.2]) rfl
      contMDiff_toFun := by
        have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => δ * (q.1 * q.2) :=
          contDiff_const.mul (contDiff_fst.mul contDiff_snd)
        exact (h1.contMDiff.comp (contMDiff_fst.prodMk_space
          (hPc.contMDiff.comp contMDiff_snd))).prodMk contMDiff_snd
      contMDiff_invFun := (contMDiff_complex_div_mul contMDiff_fst
        (hPc.contMDiff.comp contMDiff_snd) (fun _ => hP0 _) contMDiff_const).prodMk contMDiff_snd }
  let L : (ℂ × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Fin 2 → ℝ) × ℂ :=
    (ContinuousLinearEquiv.prodComm ℝ ℂ (EuclideanSpace ℝ (Fin 2))).trans
      ((EuclideanSpace.equiv (Fin 2) ℝ).prodCongr (.refl ℝ ℂ))
  have hg : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ g := fun p => by
    have h1 : IsLocalDiffeomorph 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
        (T.point ∘ L) := fun p =>
      (L.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (T.isLocalDiffeomorph_point (L p))
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w => G (w ^ k)) (r p) := by
      refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) ℂ ?_ (hG _ (hrε p)).1
      refine isLocalDiffeomorphAt_of_analyticAt (analyticAt_id.pow k) ?_
      rw [deriv_pow_field]
      exact mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne k)) (pow_ne_zero _ (hr0 p))
    have h3 : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞
        (RootSpace.proj ∘ g) p :=
      ((((isLocalDiffeomorph_discPoint p.1).prodMap
        ((Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞).isLocalDiffeomorph p.2)).comp _ _
          (S.isLocalDiffeomorph _)).comp _ _ (h2.prodMap
            ((Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞).isLocalDiffeomorph p.2))).comp
              _ _ (h1 _)
    refine IsLocalDiffeomorphAt.of_comp_left (q := RootSpace.proj) ?_
      (RootSpace.isLocalDiffeomorph_proj _ ∞ _) h3
    refine RootSpace.isInducing_val.continuousAt_iff.2 (h3.contMDiffAt.continuousAt.prodMk ?_)
    exact hrc.continuousAt
  have hGc : Continuous fun p => G (r p ^ k) := continuous_iff_continuousAt.2 fun p =>
    (hG _ (hrε p)).1.contMDiffAt.continuousAt.comp (f := fun p => r p ^ k)
      (hrc.pow k).continuousAt
  have hPs (s s' : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ) (h : ∀ i, (s' i : ℝ) = s i + m i) :
      P s' = P s := by
    refine exp_eq_exp_iff_exists_int.2 ⟨T.sign * m 0 + T.slope * m 1, ?_⟩
    rw [h, h]
    push_cast
    ring
  have : Nonempty ((B.isLabelling hU.isPlaneFun k).piece SurfaceNeck.finrank_neck
      (B.isLocalFrameOn hU.isPlaneFun k)) := inferInstanceAs (Nonempty (B.piece hU.isPlaneFun k))
  obtain ⟨j, hj, hj1⟩ := exists_isPart_tube (hA := B.isLabelling hU.isPlaneFun k)
    (hE := SurfaceNeck.finrank_neck) (he := B.isLocalFrameOn hU.isPlaneFun k) hg
    (fun p => T.point_mem _) (ρ := fun i p => T.root i (p.2.ofLp, G (r p ^ k)))
    (fun i => (T.continuous_root i).comp (((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp
      continuous_snd).prodMk hGc)) (fun i p => by
        refine (T.root_sq i _).trans ?_
        fin_cases i
        · exact one_mul _
        · rfl) (fun z s s' m h => by
          have h1 : r (z, s') = r (z, s) := by simp only [r, hPs s s' m h]
          refine ⟨RootSpace.ext (T.point_eq_iff.2 ⟨by rw [h1], fun i => ⟨m i, h i⟩⟩) h1,
            fun i => ?_⟩
          simp only [h1]
          exact T.root_add_int i _ _ _ m h) fun p p' h => by
          obtain ⟨h1, h2⟩ := T.point_eq_iff.1 (congrArg RootSpace.proj h)
          choose m hm using h2
          have h3 : r p = r p' := congrArg RootSpace.root h
          simp only [r, hPs p'.2 p.2 m hm] at h3
          exact ⟨injective_discPoint (mul_right_cancel₀ (hP0 _) (mul_left_cancel₀ hδ0 h3)),
            fun i => ⟨m i, hm i⟩⟩
  have key {z : ℂ} (hz : ‖z - I‖ < 1 / 4) : 3 / 4 < z.im ∧ z.im < 5 / 4 := by
    have h1 := (abs_im_le_norm (z - I)).trans_lt hz
    rw [sub_im, I_im, abs_lt] at h1
    constructor <;> linarith
  refine ⟨j, δ, by positivity, by linarith, hj, fun x hx => ?_, fun x hx hxδ => ?_⟩
  · obtain ⟨p, hp⟩ := (hj1 x).2 hx
    obtain ⟨h1, h2⟩ := key (hG _ (hrε p)).2.1
    have h3 : B.time hU.isPlaneFun k x = tubeTime (G (r p ^ k)).im := by
      rw [← T.planeTime_point (p.2.ofLp, G (r p ^ k))]
      exact congrArg (fun q : RootSpace k (B.hole hU.isPlaneFun) => planeTime q.proj.1) hp.symm
    rw [h3, tubeTime_eq_self (abs_le.2 ⟨by linarith, by linarith⟩)]
    constructor <;> linarith
  · set b := B.base hU.isPlaneFun k x with hb
    have hbε : ‖b.root ^ k‖ < ε ∧ ‖b.root ^ k‖ < 1 := by
      have h1 : ‖b.root‖ < ε := by linarith
      have h2 := pow_le_of_le_one (norm_nonneg _) (h1.le.trans hε1) (NeZero.ne k)
      rw [norm_pow]
      exact ⟨h2.trans_lt h1, h2.trans_lt (h1.trans_le hε1)⟩
    have hbs : b.proj.2 ∈ range B.band := by
      by_contra h1
      have h2 : b.root ^ k = 1 := b.root_pow.trans (bandExtend_of_notMem
        (fun p : ℂ × ℝ => phase p.2 * U (p.2 + planeTime p.1 * I)) b.proj.1 h1)
      rw [h2, norm_one] at hbε
      exact hbε.2.false
    obtain ⟨q, hq⟩ := hbs
    set z : ℂ := q.2 + planeTime b.proj.1 * I
    have hz : z.im = B.time hU.isPlaneFun k x := by simp [z, time, hb]
    have hzr : z.re = q.2 := by simp [z]
    have h1 : b.root ^ k = phase z.re * U z := by
      rw [hzr, b.root_pow, ← hole_band b.proj.1 q (hV := hU.isPlaneFun), hq]
    have h2 : G (b.root ^ k) = z := by
      rw [h1]
      refine hG' z (hz.symm ▸ hx) ?_
      rw [h1, norm_mul, Circle.norm_coe, one_mul] at hbε
      exact hbε.1
    obtain ⟨h3, h4⟩ := key (h2 ▸ (hG _ (mem_ball_zero_iff.2 hbε.1)).2.1)
    rw [hz] at h3 h4
    refine ⟨⟨by linarith, by linarith⟩, fun ρ hρ hρb => (hj1 x).1 ?_⟩
    have h5 : 0 < ‖b.proj.1‖ := (Real.exp_pos _).trans (IsLabelling.base_mem x).1
    have h6 : (‖b.proj.1‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 h5.ne'
    -- the point of the torus
    set θ := b.proj.1.arg
    let s : EuclideanSpace ℝ (Fin 2) :=
      !₂[(T.sign : ℤ) * (θ / (2 * Real.pi) - T.slope * q.1), q.1]
    have h7 : ‖b.proj.1‖ * P s = b.proj.1 := by
      refine Eq.trans (congrArg (fun t : ℝ => ‖b.proj.1‖ * exp (t * I)) ?_)
        (norm_mul_exp_arg_mul_I b.proj.1)
      have h8 : ((T.sign : ℤ) : ℝ) * (T.sign : ℤ) = 1 := by
        rcases Int.units_eq_one_or T.sign with h | h <;> simp [h]
      show 2 * Real.pi * ((T.sign : ℤ) * ((T.sign : ℤ) * (θ / (2 * Real.pi) - T.slope * q.1)) +
        T.slope * q.1) = θ
      rw [← mul_assoc, h8, one_mul, sub_add_cancel, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    obtain ⟨w, hw⟩ := exists_discPoint_eq (w := (-(ρ / δ) : ℝ)) (by
      have h8 : ((-(ρ / δ) : ℝ) : ℂ) + 1 = (1 - ρ / δ : ℝ) := by
        push_cast
        ring
      rw [h8, norm_real, Real.norm_eq_abs, abs_lt, lt_sub_comm, sub_lt_comm,
        lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
      constructor <;> linarith [hρ.1, hρ.2])
    have h8 : r (w, s) = b.root := by
      have h8 : b.root = -ρ * P s := by
        refine mul_right_cancel₀ h6 (hρb.trans ?_)
        linear_combination ρ * h7
      rw [h8]
      simp only [r, hw]
      push_cast
      field_simp
    refine ⟨(w, s), RootSpace.ext ?_ h8⟩
    show T.point (s.ofLp, G (r (w, s) ^ k)) = b.proj
    rw [h8, h2]
    have h9 : Real.exp (logRadius z.im) = ‖b.proj.1‖ := by
      rw [logRadius, tubeTime_eq_self (by rw [hz, abs_le]; constructor <;> linarith), hz,
        show 1 + B.time hU.isPlaneFun k x / 8 = ‖b.proj.1‖ ^ 2 by
          show 1 + 8 * (‖b.proj.1‖ ^ 2 - 1) / 8 = _
          ring, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log h5]
    refine Prod.ext (by rw [hP, h9, h7]) (Eq.trans ?_ hq)
    rw [← hT]
    exact congrArg T.band (Prod.ext rfl hzr)

end BandedSurface

end FurtherProofs.PropertyP
