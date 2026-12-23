/-
The derivative of the blend as a field on the plane times the torus, and the energy of its
conjugate of `i`.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ConjugateI
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathBase

/-!
# The twist of a long neck

The derivative of the blend of the pairs less the identity is a field of endomorphisms of the
plane times the plane on the plane times the torus.  Deep in the neck it is smooth and of the
order of `l / ‖ζ‖ ^ 2`, and where the cut-off is constant it commutes with `i`.  The conjugate of
`i` by a small field takes vectors to vectors whose squares are at most four times the area they
span.

## Main definitions

* `FloerAnalysis.Stab.blendTwist`: the field.

## Main results

* `FloerAnalysis.Stab.exists_blendTwist_bound`: its properties.
* `FloerAnalysis.Stab.notMem_closedBall_of_torusBlend`: where the sum is off a disc, so is the
  point, off a slightly smaller one.
* `FloerAnalysis.Stab.conjI_energy_le`: the energy.
-/

open Set Metric Topology Filter HeegaardFloer
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open PairBlend

/-- The derivative of the blend less the identity, at the centred lift. -/
def blendTwist (l : ℝ) (β : ℂ → ℝ) (q : ℂ × AngleTorus) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  fderiv ℝ (blend torusPeriods l β) (q.1, centredLift q.2) - ContinuousLinearMap.id ℝ (ℂ × ℂ)

/-- The derivative of the blend does not depend on the lift. -/
theorem fderiv_blend_add_coe (l : ℝ) (β : ℂ → ℝ) (ζ : ℂ) {a b : ℂ}
    (h : a - b ∈ torusPeriods.lattice) :
    fderiv ℝ (blend torusPeriods l β) (ζ, a) = fderiv ℝ (blend torusPeriods l β) (ζ, b) := by
  set m : torusPeriods.lattice := ⟨_, h⟩ with hm
  have hfun : (fun p : ℂ × ℂ => blend torusPeriods l β (p + ((0 : ℂ), (m : ℂ)))) =
      fun p => blend torusPeriods l β p + ((0 : ℂ), (m : ℂ)) := by
    funext p
    rw [show p + ((0 : ℂ), (m : ℂ)) = (p.1, p.2 + m) from Prod.ext (add_zero _) rfl,
      blend_add_coe]
    exact Prod.ext (add_zero _).symm rfl
  have h1 := congrArg (fun f => fderiv ℝ f (ζ, b)) hfun
  simp only [fderiv_comp_add_right, fderiv_add_const] at h1
  rw [← h1]
  congr 1
  simp [hm]

/-- The sum of the blend is the lift moved by the pinch. -/
theorem torusBlend_snd (l : ℝ) (β : ℂ → ℝ) (q : ℂ × AngleTorus) :
    (torusBlend l β q).2 = centredProj (centredLift q.2 + β q.1 * (l / q.1)) :=
  rfl

/-- Where the sum is off a disc at the puncture, the point is off a smaller one. -/
theorem notMem_closedBall_of_torusBlend {l r a : ℝ} {β : ℂ → ℝ} {q : ℂ × AngleTorus}
    (ha : ‖(β q.1 : ℂ) * ((l : ℂ) / q.1)‖ ≤ a)
    (h : (torusBlend l β q).2 ∉ (torusCoordinates.coord 0).symm '' closedBall 0 r) :
    q.2 ∉ (torusCoordinates.coord 0).symm '' closedBall 0 (r - 4 * a) := by
  rintro ⟨w, hw, hwq⟩
  set u := (β q.1 : ℂ) * ((l : ℂ) / q.1) with hu
  refine h ⟨w + 4 * u, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff] at hw ⊢
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  · rw [torusBlend_snd, ← hu, torusCoord_symm_eq]
    refine (centredProj_eq_iff _ _).2 ?_
    rw [torusCoord_symm_eq, ← centredProj_centredLift q.2] at hwq
    have h2 := (centredProj_eq_iff _ _).1 hwq
    rw [show centredLift q.2 + u - (w + 4 * u) / 4 = centredLift q.2 - w / 4 by ring]
    exact h2

/-- **The twist deep in the neck.** -/
theorem exists_blendTwist_bound {δ : ℝ} (hδ : 0 < δ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ ε > 0, ∃ K ≥ 0, ∀ (l r : ℝ) (β : ℂ → ℝ), 0 < l → IsNeckCutoff β B r →
      ∀ q : ℂ × AngleTorus, q.1 ≠ 0 → l ≤ ε * ‖q.1‖ → ‖q.1‖ ≤ 1 →
        centredLift q.2 ∈ offLattice torusPeriods δ →
        HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (torusBlend l β) q
            (show ℂ × ℂ →L[ℝ] ℂ × ℂ from 1 + blendTwist l β q) ∧
          ‖blendTwist l β q‖ ≤ K * (l / ‖q.1‖ ^ 2) ∧
          ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞ (blendTwist l β) q ∧
          ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (torusBlend l β) q ∧
          ∀ c : ℝ, (∀ᶠ z in 𝓝 q.1, β z = c) →
            Scaling.mulI (ℂ × ℂ) * blendTwist l β q = blendTwist l β q * Scaling.mulI (ℂ × ℂ) := by
  obtain ⟨ε₀, hε₀, K, hK, hclose⟩ := exists_torusBlend_close hδ hB
  obtain ⟨ρ, hρ, -, -, C, -, hR⟩ := exists_bound_remainder (L := torusPeriods) (half_pos hδ)
  refine ⟨min ε₀ (min ρ (δ / 2)), lt_min hε₀ (lt_min hρ (half_pos hδ)), K, hK,
    fun l r β hl hβ q hq hlq hq1 he => ?_⟩
  set e := centredLift q.2 with hedef
  have hqe : q = (q.1, centredProj e) := Prod.ext rfl (centredProj_centredLift q.2).symm
  have hrpos : 0 < ‖q.1‖ := norm_pos_iff.2 hq
  have hlq₀ : l ≤ ε₀ * ‖q.1‖ :=
    hlq.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hrpos.le)
  have hβd : DifferentiableAt ℝ β q.1 := hβ.contDiff.differentiable (by simp) q.1
  obtain ⟨D, hDm, hDf, hDle⟩ := hclose l β q.1 e hl hq hlq₀ he (hβ.mem_Icc _) hβd
    (hβ.norm_fderiv_le _)
  have htw : blendTwist l β q = D := by
    rw [blendTwist, ← hedef, hDf.fderiv]
    exact add_sub_cancel_left _ _
  -- where the remainder is analytic
  have hη : ‖(l : ℂ) / q.1‖ ≤ min ρ (δ / 2) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le, div_le_iff₀ hrpos]
    exact hlq.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hrpos.le)
  have han : ∀ c ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => PairFunction.remainder torusPeriods p.1 p.2)
        (e + c * (l / q.1), l / q.1) := by
    intro c hc
    refine (hR _ ?_ _ (hη.trans (min_le_left _ _))).1
    have h := mem_offLattice_of_norm_sub_le he (t := e + c * (l / q.1)) (ε := δ / 2) (by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans (hη.trans (min_le_right _ _)))
    rwa [sub_half] at h
  refine ⟨?_, ?_, ?_, ?_, fun c hc => ?_⟩
  · rw [htw, hqe]
    exact hDm
  · rw [htw]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hN : scaledNorm ‖q.1‖ v ≤ ‖v‖ / ‖q.1‖ := max_le
      (div_le_div_of_nonneg_right (norm_fst_le v) hrpos.le)
      ((norm_snd_le v).trans ((le_div_iff₀ hrpos).2 (mul_le_of_le_one_right (norm_nonneg v) hq1)))
    have hle : scaledNorm ‖q.1‖ (D v) ≤ K * (l / ‖q.1‖ ^ 2) * ‖v‖ :=
      (hDle v).trans <| (mul_le_mul_of_nonneg_left hN (by positivity)).trans_eq (by
        field_simp)
    obtain ⟨h1, h2⟩ := max_le_iff.1 hle
    rw [Prod.norm_def]
    refine max_le ?_ h2
    exact ((le_div_iff₀ hrpos).2 (mul_le_of_le_one_right (norm_nonneg _) hq1)).trans h1
  · obtain ⟨s, hse, hs, -, hsc⟩ := exists_localLift (e := e)
    have hF : ContDiffAt ℝ ∞ (fderiv ℝ (blend torusPeriods l β)) (q.1, e) :=
      (contDiffAt_blend (n := ⊤) hβ.contDiff.contDiffAt hq (han _ (hβ.mem_Icc _))).fderiv_right
        le_rfl
    have hin : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        (fun p : ℂ × AngleTorus => (p.1, s p.2)) (q.1, centredProj e) :=
      contMDiffAt_fst.prodMk_space (hsc.comp (q.1, centredProj e) contMDiffAt_snd)
    have hmain : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞
        (fun p : ℂ × AngleTorus => fderiv ℝ (blend torusPeriods l β) (p.1, s p.2) -
          ContinuousLinearMap.id ℝ (ℂ × ℂ)) (q.1, centredProj e) := by
      refine ((show ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞
        (fun p => fderiv ℝ (blend torusPeriods l β) p - ContinuousLinearMap.id ℝ (ℂ × ℂ))
        (q.1, s (centredProj e)) from ?_).comp (q.1, centredProj e) hin)
      rw [hse]
      exact (hF.sub contDiffAt_const).contMDiffAt
    rw [hqe]
    refine hmain.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hs] with p hp
    rw [blendTwist, fderiv_blend_add_coe]
    exact (centredProj_eq_iff _ _).1 (hp.trans (centredProj_centredLift p.2).symm)
  · rw [hqe]
    exact contMDiffAt_torusBlend hβ.contDiff.contDiffAt hq (han _ (hβ.mem_Icc _))
  · have hc01 : c ∈ Icc (0 : ℝ) 1 := hc.self_of_nhds ▸ hβ.mem_Icc _
    have hd := differentiableAt_blend (L := torusPeriods) (p := (q.1, e)) hc hq (han c hc01)
    rw [blendTwist, ← hedef, hd.fderiv_restrictScalars ℝ]
    refine ContinuousLinearMap.ext fun v => ?_
    show Complex.I • (fderiv ℂ (blend torusPeriods l β) (q.1, e) v - v) =
      fderiv ℂ (blend torusPeriods l β) (q.1, e) (Complex.I • v) - Complex.I • v
    rw [smul_sub, map_smul]

/-- **The energy of the conjugate of `i`** by a small map, for two invariant forms with sizes in
`[m, M]`: the squares are at most four times the area. -/
theorem conjI_energy_le {B₁ B₂ : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hs₁ : ∀ v w, B₁ v w = B₁ w v)
    (hs₂ : ∀ v w, B₂ v w = B₂ w v)
    (hI₁ : ∀ v w : ℂ, B₁ (Complex.I * v) (Complex.I * w) = B₁ v w)
    (hI₂ : ∀ v w : ℂ, B₂ (Complex.I * v) (Complex.I * w) = B₂ v w) {m M : ℝ}
    (h₁ : B₁ 1 1 ∈ Icc m M) (h₂ : B₂ 1 1 ∈ Icc m M) (hm : 0 < m) {N : ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hN : ‖N‖ ≤ 1 / 2) (hMN : 32 * M * ‖N‖ ≤ m) (v : ℂ × ℂ) :
    B₁ v.1 v.1 + B₁ (conjI N v).1 (conjI N v).1 +
        (B₂ v.2 v.2 + B₂ (conjI N v).2 (conjI N v).2) ≤
      4 * (B₁ (Complex.I * v.1) (conjI N v).1 + B₂ (Complex.I * v.2) (conjI N v).2) := by
  set e := (conjI N - Scaling.mulI (ℂ × ℂ)) v with he
  have hnum : conjI N v = (Complex.I * v.1, Complex.I * v.2) + e := by
    rw [he, sub_apply]
    exact (add_sub_cancel (Scaling.mulI (ℂ × ℂ) v) _).symm
  have heb : ‖e‖ ≤ 4 * ‖N‖ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (norm_conjI_sub_le hN) (norm_nonneg v))
  have hM : m ≤ M := h₁.1.trans h₁.2
  have hterm : ∀ {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ}, (∀ a b, B a b = B b a) →
      (∀ a b : ℂ, B (Complex.I * a) (Complex.I * b) = B a b) → B 1 1 ∈ Icc m M →
      ∀ a ε : ℂ, ‖a‖ ≤ ‖v‖ → ‖ε‖ ≤ ‖e‖ →
        2 * m * ‖a‖ ^ 2 - M * (2 * ‖v‖ * ‖e‖ + ‖e‖ ^ 2) ≤
          4 * B (Complex.I * a) (Complex.I * a + ε) -
            (B a a + B (Complex.I * a + ε) (Complex.I * a + ε)) := by
    intro B hs hI hB a ε ha hε
    rw [invariantForm_apply hs hI, invariantForm_apply hs hI a a,
      invariantForm_apply hs hI (Complex.I * a + ε), inner_add_right, inner_add_add_self,
      real_inner_comm (Complex.I * a) ε, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_mul, Complex.norm_I, one_mul]
    have hc := abs_le.1 (abs_real_inner_le_norm (Complex.I * a) ε)
    rw [norm_mul, Complex.norm_I, one_mul] at hc
    have h4 : ‖a‖ * ‖ε‖ ≤ ‖v‖ * ‖e‖ := mul_le_mul ha hε (norm_nonneg _) (norm_nonneg _)
    have h5 : ‖ε‖ ^ 2 ≤ ‖e‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hε 2
    have h6 : 0 ≤ 2 * ‖v‖ * ‖e‖ + ‖e‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hB.1 (sq_nonneg ‖a‖),
      mul_le_mul_of_nonneg_right hB.2 h6, hm.trans_le hB.1, hc.1, h4, h5]
  have ha₁ := hterm hs₁ hI₁ h₁ v.1 e.1 (norm_fst_le v) (norm_fst_le e)
  have ha₂ := hterm hs₂ hI₂ h₂ v.2 e.2 (norm_snd_le v) (norm_snd_le e)
  have hmax : ‖v‖ ^ 2 ≤ ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
    rw [Prod.norm_def]
    rcases max_cases ‖v.1‖ ‖v.2‖ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      nlinarith [sq_nonneg ‖v.1‖, sq_nonneg ‖v.2‖]
  have hN0 : 0 ≤ ‖N‖ := norm_nonneg N
  have hsmall : M * (2 * ‖v‖ * ‖e‖ + ‖e‖ ^ 2) ≤ m * ‖v‖ ^ 2 := by
    have h1 : ‖e‖ ^ 2 ≤ 2 * ‖v‖ * (4 * ‖N‖ * ‖v‖) := by
      nlinarith [norm_nonneg e, norm_nonneg v, mul_le_mul_of_nonneg_right hN (norm_nonneg v)]
    have h2 : 2 * ‖v‖ * ‖e‖ + ‖e‖ ^ 2 ≤ 16 * ‖N‖ * ‖v‖ ^ 2 := by
      nlinarith [norm_nonneg v, heb]
    nlinarith [hm.trans_le hM, mul_le_mul_of_nonneg_left h2 (hm.le.trans hM),
      mul_le_mul_of_nonneg_right hMN (sq_nonneg ‖v‖)]
  rw [hnum]
  simp only [Prod.fst_add, Prod.snd_add] at *
  nlinarith

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
