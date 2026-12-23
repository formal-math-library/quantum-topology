/-
The term of order zero of an operator turned about, near infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedTurn
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.InvertedEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedOperator

/-!
# Operators turned about, near infinity

An operator turned about is smooth over the closed disc.  So near infinity, in the frame of a
boundary point, its term of order zero tends exponentially to that of the boundary point.

## Main results

* `KnotContact.EndOperator.IsFarFrame.contDiffOn_potential`: the term of order zero is smooth.
* `KnotContact.EndOperator.IsFarFrame.isExpDecaying_potential`: its limit.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The inverse of the square root of the distance decays in the coordinate of the strip. -/
theorem isExpDecaying_exp_re : IsExpDecaying 1 fun w : ℂ => Real.exp (-(w.re / 2)) := fun n => by
  set P : ℂ →L[ℝ] ℝ := (-(1 / 2) : ℝ) • Complex.reCLM
  have e : (fun w : ℂ => Real.exp (-(w.re / 2))) = Real.exp ∘ P := funext fun w => by
    simp [P]
    ring
  refine ⟨1 / 2, by norm_num, ‖P‖ ^ n, 0, fun w hw _ => ?_⟩
  rw [e, iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_endStrip
    (Real.contDiff_exp.comp P.contDiff).contDiffAt hw,
    P.iteratedFDeriv_comp_right (Real.contDiff_exp (n := ∞)) w (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity)
  simp [P]

namespace EndOperator

variable {C : EndOperator} {r : Vec} {R ρ : ℝ} {Θ : ℂ → Vec →L[ℂ] Vec}

/-- The frame of a boundary point, far out. -/
private theorem pointFrame_exp (hρ : 0 < ρ) {w : ℂ} (h : 4 * ρ < 1 * w.re) (v : Vec) :
    pointFrame (2 * ρ) (Complex.exp w) v =
      headProj v + Real.exp (w.re / 2) • (v - headProj v) := by
  have h1 : 4 * ρ < Real.exp w.re := by linarith [Real.add_one_le_exp w.re]
  have h2 : pointExponent (2 * ρ) (‖Complex.exp w‖ ^ 2) = w.re / 2 := by
    rw [Complex.norm_exp, pointExponent_of_ge (by positivity) (by nlinarith), Real.log_pow,
      Real.log_exp]
    push_cast
    ring
  rw [pointFrame, h2]
  rfl

/-- The inverse of the frame of a boundary point, far out. -/
theorem inverse_pointFrame_exp (hρ : 0 < ρ) {w : ℂ} (h : 4 * ρ < 1 * w.re) (v : Vec) :
    (pointFrame (2 * ρ) (Complex.exp w)).inverse v =
      headProj v + Real.exp (-(w.re / 2)) • (v - headProj v) := by
  refine (isInvertible_of_bijective (bijective_pointFrame _)).inverse_apply_eq.2 ?_
  have h1 (c : ℝ) : headProj (c • (v - headProj v)) = 0 := by simp [headProj]
  rw [pointFrame_exp hρ h, map_add, h1, add_zero, show headProj (headProj v) = headProj v by
    simp [headProj], add_sub_cancel_left, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_smul, add_sub_cancel]

private theorem gaugePotential_sub (Φ : ℂ → Vec →L[ℂ] Vec) (B : ℂ → Vec →L[ℝ] Vec) (z : ℂ)
    (v : Vec) : (gaugePotential Φ B z - gaugePotential Φ 0 z) v = (Φ z).inverse (B z (Φ z v)) := by
  simp [gaugePotential]

/-- Terms of order zero stay smooth in another frame. -/
private theorem contDiffOn_gaugePotential_sdiff {Φ : ℂ → Vec →L[ℂ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    (hΦ : ContDiffOn ℝ ∞ Φ upperHalf) (hb : ∀ z ∈ upperHalf, Function.Bijective (Φ z))
    (hB : ContDiffOn ℝ ∞ B (upperHalf \ {0})) :
    ContDiffOn ℝ ∞ (gaugePotential Φ B) (upperHalf \ {0}) := by
  have hr {Φ : ℂ → Vec →L[ℂ] Vec} (hΦ : ContDiffOn ℝ ∞ Φ upperHalf) :
      ContDiffOn ℝ ∞ (fun z => (Φ z).restrictScalars ℝ) (upperHalf \ {0}) :=
    (ContinuousLinearMap.restrictScalarsL ℂ Vec Vec ℝ ℝ).contDiff.comp_contDiffOn
      (hΦ.mono sdiff_subset)
  refine (((contDiffOn_gauged hΦ hb (B := 0) contDiffOn_const).mono sdiff_subset).add
    ((hr (contDiffOn_frame_inverse hΦ hb)).clm_comp (hB.clm_comp (hr hΦ)))).congr fun z _ => ?_
  exact (sub_eq_iff_eq_add'.1 (ContinuousLinearMap.ext (gaugePotential_sub Φ B z)))

/-- The term of order zero of an operator turned about is smooth away from the origin. -/
theorem IsFarFrame.contDiffOn_potential (hΘ : C.IsFarFrame ρ Θ)
    (hC : ContDiffOn ℝ ∞ C.potential upperHalf) (hρ : 0 < ρ) :
    ContDiffOn ℝ ∞ (C.turned r R ρ Θ).potential (upperHalf \ {0}) :=
  contDiffOn_gaugePotential_sdiff (contDiff_pointFrame (by positivity)).contDiffOn
    (fun z _ => bijective_pointFrame z) (contDiffOn_gaugePotential_sdiff hΘ.contDiffOn hΘ.bijective
      fun _ hz => (contDiffWithinAt_invertForm hC hz.1 hz.2).mono sdiff_subset)

/-- **The term of order zero** of an operator turned about tends to that of a boundary point. -/
theorem IsFarFrame.isExpDecaying_potential (hΘ : C.IsFarFrame ρ Θ)
    (hC : ContDiffOn ℝ ∞ C.potential upperHalf) (hρ : 0 < ρ) :
    IsExpDecaying 1 fun w => (starRingEnd ℂ) (Complex.exp w) •
      ((C.turned r R ρ Θ).potential (Complex.exp w) -
        (pointOperator (2 * ρ)).potential (Complex.exp w)) := by
  obtain ⟨Ψ, hΨ, hΨb, hΨΘ⟩ := hΘ.exists_extension
  have hT := isEndBounded_comp_invert (contDiffOn_gauged hΨ hΨb hC)
  let S (A B : Vec →L[ℝ] Vec) : (Vec →L[ℝ] Vec) →L[ℝ] Vec →L[ℝ] Vec :=
    (ContinuousLinearMap.compL ℝ Vec Vec Vec A).comp
      ((ContinuousLinearMap.compL ℝ Vec Vec Vec).flip B)
  let P₀ : Vec →L[ℝ] Vec := headProj.restrictScalars ℝ
  let P₁ : Vec →L[ℝ] Vec := .id ℝ Vec - P₀
  have hps : ContDiff ℝ ∞ fun w : ℂ => Real.exp (-(w.re / 2)) :=
    Real.contDiff_exp.comp (Complex.reCLM.contDiff.div_const 2).neg
  have hp := isExpDecaying_exp_re.isEndBounded (.inl rfl) (R := 0) hps.contDiffOn
  have hu : IsEndBounded 1 fun w : ℂ => Complex.exp (w.im * Complex.I) :=
    isEndBounded_im (.inl rfl) (T := fun θ => Complex.exp (θ * Complex.I))
      (Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffOn
  have hK := hu.bilinear (((hT.clm_comp (S P₀ P₁)).add (hp.bilinear (hT.clm_comp
    (S P₀ P₀ + S P₁ P₁)) (.lsmul ℝ ℝ))).add (hp.bilinear (hp.bilinear (hT.clm_comp
      (S P₁ P₀)) (.lsmul ℝ ℝ)) (.lsmul ℝ ℝ))) (.lsmul ℝ ℂ)
  refine ((hK.clm_comp (ContinuousLinearMap.lsmul ℝ ℝ).flip).clm_apply (.inl rfl)
    isExpDecaying_exp_re (R := 0) hps.contDiffOn).congr (R := 4 * ρ) fun w hw h => ?_
  have hz : Complex.exp w ∈ upperHalf := by simpa using add_exp_mem hw 0
  have h0 := Complex.exp_ne_zero w
  have h1 := gaugePotential_invert (B' := invertForm C.potential) hΨ (fun z hz h0 => by
    rw [hΨΘ _ (invert_mem_upperHalf hz) (invert_ne_zero h0), invert_invert h0])
    (fun _ _ _ => rfl) hz h0
  refine ContinuousLinearMap.ext fun v => ?_
  set T := gaugePotential Ψ C.potential (invert (Complex.exp w))
  have h2 : (Real.exp (-(w.re / 2)) : ℂ) * Real.exp (w.re / 2) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have h3 : (starRingEnd ℂ) (Complex.exp w) * ((starRingEnd ℂ) (Complex.exp w) ^ 2)⁻¹ =
      Real.exp (-(w.re / 2)) ^ 2 * Complex.exp (w.im * Complex.I) := by
    rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add,
      Complex.ofReal_exp, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp <;> ring
  have h4 : ((C.turned r R ρ Θ).potential (Complex.exp w) -
      (pointOperator (2 * ρ)).potential (Complex.exp w)) v =
        ((starRingEnd ℂ) (Complex.exp w) ^ 2)⁻¹ • (pointFrame (2 * ρ) (Complex.exp w)).inverse (
          T (pointFrame (2 * ρ) (Complex.exp w) v)) := by
    refine (gaugePotential_sub _ _ _ _).trans ?_
    rw [h1, ← map_smul]
    rfl
  have h5 (c : ℝ) (a b : Vec) : headProj (a + c • b) = headProj a + c • headProj b := by
    rw [map_add, ContinuousLinearMap.map_smul_of_tower]
  rw [smul_apply, h4, smul_smul, h3, inverse_pointFrame_exp hρ h, pointFrame_exp hρ h, map_add,
    map_smul, h5]
  generalize Real.exp (-(w.re / 2)) = p at h2 ⊢
  generalize Real.exp (w.re / 2) = E at h2 ⊢
  generalize Complex.exp (w.im * Complex.I) = u
  change _ = p • (u • (headProj (T (v - headProj v)) +
    p • (headProj (T (headProj v)) + (T (v - headProj v) - headProj (T (v - headProj v)))) +
      p • p • (T (headProj v) - headProj (T (headProj v)))))
  funext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
  linear_combination (u * p * headProj (T (v - headProj v)) i - u * p ^ 2 *
    headProj (T (v - headProj v)) i + u * p ^ 2 * T (v - headProj v) i) * h2

end EndOperator

end KnotContact

end
