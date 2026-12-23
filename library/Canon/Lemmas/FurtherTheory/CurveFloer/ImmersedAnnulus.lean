/-
Two disjoint lifted lines with a common period bound an immersed annulus.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LiftedPair.AxisModel
import Canon.Lemmas.FurtherTheory.CurveFloer.DiscMotion

/-!
# Lifts with a common period meet

A periodic embedded line above the axis becomes in the cylinder a loop around the puncture inside
the unit circle; a diffeomorphism of the plane that fixes the puncture and the unit circle carries a
round circle to it, and its lift carries a straight strip to one between the axis and the line.  So
if the lifts of two curves with a common period miss each other, the curves bound an immersed
annulus.

## Main results

* `FurtherTheory.CurveFloer.exists_strip`: the strip.
* `FurtherTheory.CurveFloer.LiftedPair.nonempty_liftCrossings_of_fixer`: lifts with a common
  period of curves that bound no immersed annulus meet.
-/

open Complex Filter Set Metric
open BorderedFloer BorderedFloer.CurveFloer BorderedFloer.CurveFloer.LiftedPair
open scoped ContDiff

noncomputable section

namespace FurtherTheory.CurveFloer

open Cylinder

/-- A periodic embedded line above the axis winds in the cylinder round the puncture: it is a
smooth Jordan curve with the origin inside. -/
theorem exists_jordanCurve {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hd : ∀ t, deriv c t ≠ 0)
    (hinj : Function.Injective c) (hper : ∀ t, c (t + 1) = c t + 1) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      (∀ p ∈ range γ, PlaneCurve.IsCurveAt (range γ) p) ∧ range γ = (range fun t => cyl (c t)) ∧
      0 ∈ Jordan.inside (range γ) := by
  obtain ⟨H, hH0, hHS, hHd, hHs⟩ := exists_homeomorph hc hd hinj hper
  have hrange : (range fun p : Circle => H p) = H '' sphere 0 1 := by
    ext z
    exact ⟨fun ⟨p, e⟩ => ⟨p, mem_sphere_zero_iff_norm.2 p.norm_coe, e⟩,
      fun ⟨q, hq, e⟩ => ⟨⟨q, hq⟩, e⟩⟩
  have hne : ∀ q ∈ sphere (0 : ℂ) 1, q ≠ 0 := fun q hq =>
    norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hq]; exact one_ne_zero)
  refine ⟨fun p => H p, H.continuous.comp continuous_subtype_val,
    H.injective.comp Subtype.val_injective, fun p hp => ?_, hrange.trans hHS, ?_⟩
  · rw [hrange] at hp ⊢
    obtain ⟨q, hq, rfl⟩ := hp
    have hHq : H q ≠ 0 := fun e => hne q hq (H.injective (e.trans hH0.symm))
    have hs : ∀ z ≠ 0, ContDiffAt ℝ ∞ (fun z => ‖H.symm z‖ ^ 2 - 1) z := fun z hz =>
      ((hHs z hz).norm_sq ℝ).sub contDiffAt_const
    refine ⟨{0}ᶜ, fun z => ‖H.symm z‖ ^ 2 - 1, isOpen_compl_singleton, hHq,
      fun z hz => (hs z hz).contDiffWithinAt, fun h => ?_, ?_⟩
    · have h1 := ((hs _ hHq).differentiableAt (by simp)).hasFDerivAt.comp q
        ((hHd q (hne q hq)).differentiableAt (by simp)).hasFDerivAt
      rw [h, ContinuousLinearMap.zero_comp,
        show (fun z => ‖H.symm z‖ ^ 2 - 1) ∘ H = fun z => ‖z‖ ^ 2 - 1 from
          funext fun z => by simp] at h1
      have h2 := DFunLike.congr_fun (((hasFDerivAt_id (𝕜 := ℝ) q).norm_sq.sub_const 1).unique h1) q
      simp [hne q hq] at h2
    · ext z
      refine and_congr_left fun _ => ⟨?_, fun h => ⟨H.symm z, ?_, H.apply_symm_apply z⟩⟩
      · rintro ⟨w, hw, rfl⟩
        simp [mem_sphere_zero_iff_norm.1 hw]
      · have h1 : ‖H.symm z‖ ^ 2 = 1 := sub_eq_zero.1 h
        exact mem_sphere_zero_iff_norm.2
          ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1)
  · have h1 := (Jordan.image_cell_eq (Jordan.isJordanCurve_sphere one_pos)
      H.continuous.continuousOn H.injective.injOn).2
    rw [hrange]
    refine (h1 ▸ ⟨0, ?_, hH0⟩ : (0 : ℂ) ∈ Jordan.cell (H '' sphere 0 1)).resolve_right ?_
    · rw [Jordan.cell_sphere one_pos]
      exact mem_closedBall_self zero_le_one
    · rintro ⟨q, hq, e⟩
      exact hne q hq (H.injective (e.trans hH0.symm))

/-- Between the axis and a periodic embedded line above it there is an immersed periodic strip. -/
theorem exists_strip {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hd : ∀ t, deriv c t ≠ 0)
    (hinj : Function.Injective c) (hper : ∀ t, c (t + 1) = c t + 1) (hpos : ∀ t, 0 < (c t).im) :
    ∃ (S S' : ℂ → ℂ) (h : ℝ) (σ : ℝ → ℝ), ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ S' ∧ (∀ z, S' (S z) = z) ∧
      (∀ z, S (z + 1) = S z + 1) ∧ h ≠ 0 ∧ (∀ x : ℝ, S x = x) ∧ ContDiff ℝ ∞ σ ∧
      (∀ x, σ (x + 1) = σ x + 1) ∧ ∀ x : ℝ, S (x + h * I) = c (σ x) := by
  have hC1 : ∀ t, ‖cyl (c t)‖ < 1 := fun t => by
    simp only [cyl, norm_exp]
    refine Real.exp_lt_one_iff.2 ?_
    simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re, I_im]
    nlinarith [mul_pos Real.pi_pos (hpos t)]
  obtain ⟨γ, hγ, hγi, hγs, hγc, hγ0⟩ := exists_jordanCurve hc hd hinj hper
  obtain ⟨r, D, D', ⟨hr0, hr1⟩, hD, hD', hDD, hDD', hD0, hDfix, hDr⟩ :=
    exists_discMotion hγ hγi hγs (by
      rw [hγc]
      rintro _ ⟨t, rfl⟩
      exact mem_ball_zero_iff.2 (hC1 t)) hγ0
  have hne : ∀ z, D (cyl z) ≠ 0 := fun z e => cyl_ne_zero z (by
    rw [← hDD (cyl z), e]
    conv_lhs => rw [← hD0]
    rw [hDD])
  have hne' : ∀ z, D' (cyl z) ≠ 0 := fun z e => cyl_ne_zero z (by
    rw [← hDD' (cyl z), e, hD0])
  obtain ⟨f₀, hf₀, hf₀D⟩ := exists_lift (hD.continuous.comp continuous_cyl) hne
  obtain ⟨g₀, hg₀, hg₀D⟩ := exists_lift (hD'.continuous.comp continuous_cyl) hne'
  simp only [Function.comp_apply] at hf₀D hg₀D
  have hreal : ∀ x : ℝ, D (cyl x) = cyl x := fun x =>
    hDfix _ (norm_cyl_eq_one_iff.2 (ofReal_im x)).ge
  obtain ⟨n₀, hn₀⟩ := exists_eq_add_int (f := fun x : ℝ => f₀ x) (g := fun x : ℝ => (x : ℂ))
    (hf₀.comp continuous_ofReal) continuous_ofReal fun x => by rw [hf₀D, hreal]
  set S : ℂ → ℂ := fun z => f₀ z - n₀
  have hSc : Continuous S := hf₀.sub continuous_const
  have hSD : ∀ z, cyl (S z) = D (cyl z) := fun z => by
    rw [← hf₀D]
    exact (cyl_add_int (S z) n₀).symm.trans (by simp [S])
  have hSx : ∀ x : ℝ, S x = x := fun x => by simp [S, hn₀ x]
  obtain ⟨m, hm⟩ := exists_eq_add_int (hg₀.comp hSc) continuous_id fun z => by
    simp [hg₀D, hSD, hDD]
  have hSd : ContDiff ℝ ∞ S := contDiff_iff_contDiffAt.2 fun z =>
    contDiffAt_of_cyl_comp hSc.continuousAt hSD (hD.contDiffAt.comp z contDiff_cyl.contDiffAt)
  have hgd : ContDiff ℝ ∞ g₀ := contDiff_iff_contDiffAt.2 fun z =>
    contDiffAt_of_cyl_comp hg₀.continuousAt hg₀D (hD'.contDiffAt.comp z contDiff_cyl.contDiffAt)
  obtain ⟨k, hk⟩ := exists_eq_add_int (f := fun z => S (z + 1)) (g := S)
    (hSc.comp (continuous_id.add continuous_const)) hSc fun z => by rw [hSD, hSD, cyl_add_one]
  have hk1 : (k : ℂ) = 1 := by
    have h0 := hk 0
    rw [zero_add, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, hSx,
      show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hSx] at h0
    simpa using h0.symm
  -- the round circle of radius `r` lifts to a straight line
  set h : ℝ := -Real.log r / (2 * Real.pi)
  have hh : h ≠ 0 := div_ne_zero (neg_ne_zero.2 (Real.log_neg hr0 hr1).ne) (by positivity)
  have hline : ∀ x : ℝ, ∃ s, S (x + h * I) = c s := fun x => by
    have h1 : cyl (x + h * I) ∈ sphere (0 : ℂ) r := by
      rw [mem_sphere_zero_iff_norm, cyl, norm_exp]
      conv_rhs => rw [← Real.exp_log hr0]
      congr 1
      simp [mul_re, mul_im]
      simp only [h]
      field_simp
    obtain ⟨s, hs⟩ := (hDr.trans hγc).subset (mem_image_of_mem D h1)
    obtain ⟨j, hj⟩ := cyl_eq_iff.1 ((hSD (x + h * I)).trans hs.symm)
    refine ⟨s + j, hj.trans ?_⟩
    have := (Function.Periodic.int_mul (f := fun x => c x - x) (c := 1)
      (fun x => by simp [hper]) j) s
    simp only [mul_one, ofReal_add, ofReal_intCast] at this
    linear_combination -this
  obtain ⟨f, -, hfd, -, -, -, hf1, hfc⟩ := Cylinder.exists_straightening hc hd hinj hper
  refine ⟨S, fun z => g₀ z - m, h, fun x => (f (S (x + h * I))).re, hSd, hgd.sub contDiff_const,
    fun z => ?_, fun z => ?_, hh, hSx, ?_, fun x => ?_, fun x => ?_⟩
  · have := hm z
    simp only [Function.comp_apply, id_eq] at this
    linear_combination this
  · simpa [hk1] using hk z
  · exact reCLM.contDiff.comp (hfd.comp (hSd.comp (ofRealCLM.contDiff.add contDiff_const)))
  · simp only
    rw [show ((x + 1 : ℝ) : ℂ) + h * I = (x + h * I) + 1 by push_cast; ring, hk, hk1, hf1]
    simp
  · obtain ⟨s, hs⟩ := hline x
    simp only [hs, hfc, ofReal_re]

namespace LiftedPair

open CurvePosition

variable {γ γ' : ℝ → ℝ × ℝ} (L : LiftedPair γ γ')

/-- **Lifts with a common period meet**, if the curves bound no immersed annulus. -/
theorem nonempty_liftCrossings_of_fixer (h : ContDiff ℝ ∞ γ) (h' : ContDiff ℝ ∞ γ')
    (hd : ∀ t, deriv γ t ≠ 0) (hd' : ∀ t, deriv γ' t ≠ 0)
    (hinj : Function.Injective L.lift₁) (hinj' : Function.Injective L.lift₂)
    (h₁ : L.period₁ ≠ 1) (h₂ : L.period₂ ≠ 1) (hann : ¬ BoundsImmersedAnnulus γ γ')
    {g : FreeGroup (Fin 2)} {n : ℤ × ℤ} (hn : n ∈ L.fixer g) (hn0 : n ≠ 0) :
    (L.liftCrossings g).Nonempty := by
  obtain ⟨Φ, hΦ⟩ := L.exists_axisChart h hd h₁ hinj
  by_contra hempty
  have hn1 : n.1 ≠ 0 ∧ n.2 ≠ 0 := by
    refine ⟨fun e => hn0 (L.eq_zero_of_mem_fixer h₁ h₂ hn (Or.inl e)),
      fun e => hn0 (L.eq_zero_of_mem_fixer h₁ h₂ hn (Or.inr e))⟩
  set l := L.otherLine Φ g
  have hl : ContDiff ℝ ∞ l := L.contDiff_otherLine Φ g h'
  have hl0 : ∀ t, (l t).2 ≠ 0 := fun t e => hempty
    ⟨((l t).1, t), (L.mem_liftCrossings_iff_otherLine hΦ).2 (Prod.ext rfl e)⟩
  -- choose the reflection that puts the line above the axis
  obtain ⟨ε, hεε, hε⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ t, 0 < ε / n.1 * (l t).2 := by
    have hne : ∀ t, (1 : ℝ) / n.1 * (l t).2 ≠ 0 := fun t =>
      mul_ne_zero (div_ne_zero one_ne_zero (Int.cast_ne_zero.2 hn1.1)) (hl0 t)
    have hcont : Continuous fun t => (1 : ℝ) / n.1 * (l t).2 :=
      continuous_const.mul hl.continuous.snd
    rcases lt_or_gt_of_ne (hne 0) with h0 | h0
    · refine ⟨-1, by norm_num, fun t => ?_⟩
      rcases lt_or_gt_of_ne (hne t) with h1 | h1
      · rw [neg_div, neg_mul]; linarith
      · obtain ⟨u, hu⟩ := intermediate_value_univ 0 t hcont ⟨h0.le, h1.le⟩
        exact absurd hu (hne u)
    · refine ⟨1, by norm_num, fun t => ?_⟩
      rcases lt_or_gt_of_ne (hne t) with h1 | h1
      · obtain ⟨u, hu⟩ := intermediate_value_univ t 0 hcont ⟨h1.le, h0.le⟩
        exact absurd hu (hne u)
      · exact h1
  set a : ℝ := (n.1 : ℝ)
  set b : ℝ := (n.2 : ℝ)
  have ha : a ≠ 0 := Int.cast_ne_zero.2 hn1.1
  have hb : b ≠ 0 := Int.cast_ne_zero.2 hn1.2
  have hεne : ε ≠ 0 := fun e => by simp [e] at hεε
  set Q : ℝ × ℝ →L[ℝ] ℂ := (ofRealCLM.comp (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ)) +
    I • (ofRealCLM.comp ((ε / a) • ContinuousLinearMap.snd ℝ ℝ ℝ))
  set Q' : ℂ →L[ℝ] ℝ × ℝ := (a • reCLM).prod ((a * ε) • imCLM)
  have hQQ : ∀ p, Q' (Q p) = p := fun p => by
    ext <;> simp [Q, Q']
    · field_simp
    · field_simp
      linear_combination p.2 * hεε
  set c : ℝ → ℂ := fun τ => Q (l (b * τ))
  have hcQ : ∀ τ, Q' (c τ) = l (b * τ) := fun τ => hQQ _
  have hlb : ContDiff ℝ ∞ fun τ => l (b * τ) := hl.comp (contDiff_const.mul contDiff_id)
  obtain ⟨S, S', t₀, σ, hS, hS', hSS, hS1, ht₀, hSx, hσ, hσ1, hSσ⟩ := exists_strip
    (c := c) (Q.contDiff.comp hlb) (fun τ e => by
      have h1 := (hl.differentiable (by simp) (b * τ)).hasDerivAt.scomp τ
        ((hasDerivAt_id τ).const_mul b)
      have h2 : HasDerivAt c (Q _) τ := Q.hasFDerivAt.comp_hasDerivAt τ h1
      have h3 := congrArg Q' (h2.deriv.symm.trans e)
      rw [hQQ, map_zero, smul_eq_zero] at h3
      rcases h3 with h3 | h3
      · exact hb (by simpa using h3)
      · exact L.deriv_otherLine_ne Φ g h' (hd' _) h3)
    (fun s t e => mul_left_cancel₀ hb (L.injective_otherLine Φ g hinj' (by
      simpa only [hcQ] using congrArg Q' e)))
    (fun τ => by
      simp only [c, mul_add, mul_one, b, L.otherLine_add hn, l, map_add]
      congr 1
      simp [Q, a]
      exact inv_mul_cancel₀ (Int.cast_ne_zero.2 hn1.1))
    (fun τ => by
      simp [c, Q]
      exact hε _)
  obtain ⟨c₁, hc₁⟩ := L.exists_proj_lift₁
  obtain ⟨c₂, hc₂⟩ := L.exists_proj_lift₂
  set P : ℝ × ℝ → ℝ × ℝ := fun z => Q' (S ((z.1 : ℂ) + (z.2 * t₀ : ℝ) * I))
  have hP : ContDiff ℝ ∞ P := Q'.contDiff.comp (hS.comp
    ((ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp (contDiff_snd.mul contDiff_const)).mul contDiff_const)))
  have hP1 : ∀ x u, P (x + 1, u) = P (x, u) + ((n.1 : ℝ), 0) := fun x u => by
    simp only [P]
    rw [show ((x + 1 : ℝ) : ℂ) + (u * t₀ : ℝ) * I = ((x : ℂ) + (u * t₀ : ℝ) * I) + 1 by
      push_cast; ring, hS1, map_add]
    simp [Q', a]
  set R : ℝ × ℝ → ℝ × ℝ := fun p => ((S' (Q p)).re, (S' (Q p)).im / t₀)
  have hR : ContDiff ℝ ∞ R := (reCLM.contDiff.comp (hS'.comp Q.contDiff)).prodMk
    ((imCLM.contDiff.comp (hS'.comp Q.contDiff)).div_const _)
  have hQ'Q : ∀ w, Q (Q' w) = w := fun w => by
    apply Complex.ext <;> simp [Q, Q']
    · field_simp
    · field_simp
      linear_combination w.im * hεε
  have hRP : ∀ z, R (P z) = z := fun z => by
    simp [R, P, hQ'Q, hSS, ht₀]
  refine hann ⟨fun z => proj (Φ.invFun (P z)) + latticePoint (-c₁), fun x => a * x,
    fun x => b * σ x, c₂ + ab g - c₁, ab (L.period₁ ^ n.1), n.1, n.2, ?_,
    contDiff_const.mul contDiff_id, contDiff_const.mul hσ, hn1.1, hn1.2,
    fun x u => ⟨?_, ?_, ?_⟩, fun x u _ => ⟨?_, fun q hq => ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · exact (contDiff_iff_contDiffAt.2 fun z => ContDiffAt.comp (g := proj)
      (f := fun z => Φ.invFun (P z)) z (exists_hasFDerivAt_proj (Φ.invFun_mem _)).1
      (Φ.contDiff_invFun.comp hP).contDiffAt).add contDiff_const
  · have e : Φ.invFun (P (x + 1, u)) = act (L.period₁ ^ n.1) (Φ.invFun (P (x, u))) := by
      rw [← Φ.left_inv _ (act_mem_disc _ (Φ.invFun_mem (P (x, u)))),
        Φ.shift_zpow _ (Φ.invFun_mem _), Φ.right_inv, hP1]
    simp only [e, proj_act _ (Φ.invFun_mem _)]
    abel
  · simp only [a]; ring
  · simp only [b, hσ1]; ring
  · have hPd := hP.differentiable (by simp) (x, u)
    have h1 := cross_fderiv_mul_of_inverse (f := P) (g := R) (hR.differentiable (by simp) _) hPd
      (Eventually.of_forall hRP)
    obtain ⟨-, B, hB, hBpos⟩ := exists_hasFDerivAt_proj (Φ.invFun_mem (P (x, u)))
    rw [fderiv_add_const,
      show (fun z => proj (Φ.invFun (P z))) = proj ∘ (Φ.invFun ∘ P) from rfl,
      cross_fderiv_comp (f := Φ.invFun ∘ P) (g := proj) hB.differentiableAt
        ((Φ.contDiff_invFun.comp hP).differentiable (by simp) _),
      cross_fderiv_comp (Φ.contDiff_invFun.differentiable (by simp) _) hPd, Function.comp_apply,
      hB.fderiv]
    exact mul_ne_zero hBpos.ne' (mul_ne_zero (Φ.cross_pos _).ne'
      fun e => by rw [e, mul_zero] at h1; exact zero_ne_one h1)
  · refine off_proj (Φ.invFun_mem (P (x, u))) (q + c₁) ?_
    simp only [PuncturedTorus.latticePoint_neg] at hq
    rw [PuncturedTorus.latticePoint_add, ← hq]
    abel
  · have e : P (x, 0) = (a * x, 0) := by simp [P, hSx, Q']
    simp only [e]
    simp only [← hΦ, Φ.left_inv _ (L.isEquivariantCurve_lift₁.2.1 _), hc₁,
      PuncturedTorus.latticePoint_neg]
    abel
  · have e : P (x, 1) = l (b * σ x) := by simp [P, hSσ, hcQ]
    simp only [e, l, otherLine, Φ.left_inv _ (L.act_lift₂_mem g _),
      proj_act g (L.isEquivariantCurve_lift₂.2.1 _), hc₂, sub_eq_add_neg,
      PuncturedTorus.latticePoint_add, PuncturedTorus.latticePoint_neg]
    abel

end LiftedPair

end FurtherTheory.CurveFloer
