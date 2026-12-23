/-
Maps that are glued from framed pieces are framed.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Admissible
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Necks

/-!
# Glued maps are framed

A map of the half plane that is glued at small scales from pieces with invertible linearised
equations is such a piece itself, with the motions and the added equations of all of them.  The
bounds, that of the inverse included, do not depend on the scales.

## Main result

* `KnotContact.Gluing.exists_isFramed_glue`
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}

/-- **Glued maps are framed.**  A map that is glued from framed pieces at small scales is a framed
piece, with all their motions and equations; its bounds do not depend on the scales. -/
theorem exists_isFramed_glue (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hN : IsRetraction L N)
    {ι U Q : Type} [Fintype ι] [DecidableEq ι] [Fintype U] [DecidableEq U] [Fintype Q]
    {U' Q' : ι → Type} [∀ i, Fintype (U' i)] [∀ i, DecidableEq (U' i)] [∀ i, Fintype (Q' i)]
    (n : ℕ) (C M : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (δ' : ℝ) :
    ∃ Λ η lam₀ : ℝ, 0 < η ∧ 0 < lam₀ ∧ ∃ (n' : ℕ) (C' M' : ℝ),
      ∀ (P₀ : Piece U Q) (P : ∀ i, Piece (U' i) (Q' i)) (x lam c : ι → ℝ) (T : Target)
        (u : ℂ → Phase),
        P₀.IsFramed 𝒯 L N n C M (endWeight P₀.marks δ δ') →
        (∀ i, (P i).IsFramed 𝒯 L N n C M (endWeight (P i).marks δ 0)) →
        IsNest P₀ P x r C → (∀ i, 0 < lam i ∧ lam i < lam₀ ∧ 0 < c i) → T ∈ 𝒯 →
        IsGluedMap L P₀ P x lam c r C Λ η δ T u →
        (P₀.glue P x lam δ T u).IsFramed 𝒯 L N n' C' M'
          (endWeight (P₀.glue P x lam δ T u).marks δ δ') := by
  obtain ⟨ρ, hρ, M₁, κ, hκ, hnear⟩ := exists_isNear_glue (ι := ι) (U := U) (Q := Q) (U' := U')
    (Q' := Q') h𝒯 hL hN n C M hr hδ δ'
  set C₁ := κ ^ 3 * (|C| + 1) + (|C| + (δ + |δ'| * (2 + 2 * |C|)))
  obtain ⟨Λ₀, η₀, M', hη₀, hnecks⟩ := ScaledHalfPlane.BorderedOperator.exists_isInvertible_of_necks
    (ι := ι) (U₀ := U) (Q₀ := Q) (U := U') (Q := Q') 3 (n + Fintype.card ι * n) C₁ κ M
  set Λ := max Λ₀ 1
  obtain ⟨lam₀, hlam₀, hsmall⟩ := exists_isSmallScale C Λ hr
  have hΛ : 0 < Λ := zero_lt_one.trans_le (le_max_right _ _)
  set η := min (min ρ (1 / 2)) (min 1 η₀ / (|M₁| + 1))
  have hη0 : 0 < η := by positivity
  set C₂ := κ * (2 * (|C| + 1))
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hM₁ : M₁ * η ≤ min 1 η₀ := by
    have h₁ : η * (|M₁| + 1) ≤ min 1 η₀ :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [le_abs_self M₁]
  have hC₃ : 0 ≤ |C| + Fintype.card ι * |C| := by positivity
  have hκC : κ ^ 3 * C ≤ C₁ := by
    have : κ ^ 3 * C ≤ κ ^ 3 * (|C| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self C]) (by positivity)
    exact this.trans (le_add_of_nonneg_right (by positivity))
  have hCC₁ : C ≤ C₁ := (le_abs_self C).trans ((le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_left (by positivity)))
  refine ⟨Λ, η, lam₀, hη0, hlam₀, n + Fintype.card ι * n,
    C₁ + C₂ + (|C| + Fintype.card ι * |C|), M', fun P₀ P x lam c T u h₀ h hnest hl hT hu => ?_⟩
  have hl' (i : ι) : IsSmallScale C r Λ (lam i) ∧ 0 < c i :=
    ⟨hsmall _ (hl i).1 (hl i).2.1, (hl i).2.2⟩
  have hlδ (i : ι) := Real.rpow_pos_of_pos (hl i).1 δ
  obtain ⟨hn₀, hn⟩ := hnear P₀ P x lam c T u Λ η hΛ.le h₀ h hnest hl' hT hu
    ((min_le_left _ _).trans (min_le_left _ _))
  have hbd := hu.isBoundedMap h₀.isBoundedMap (fun i => (h i).isBoundedMap)
    h₀.isAdmissible.isMarking.1 (fun i => (h i).isAdmissible.isMarking.1) (fun i =>
      ⟨(hl i).1, (hl i).2.2⟩) hΛ ((min_le_left _ _).trans (min_le_right _ _)) hκ hn₀ hn
  have hm := hnest.isMotion_glue (T := T) (u := u) (δ := δ) hr h₀.isMotion (fun i => (h i).isMotion)
    fun i => ⟨(hl i).1, (hl' i).1.two_mul_le hΛ.le hr.le⟩
  have had := hu.isAdmissible h𝒯 hN hr hδ hΛ h₀ h hnest hl' hT hbd hm.continuous_part hκ
    (hM₁.trans (min_le_left _ _)) hn₀ hn
  refine ⟨hT, had.mono le_rfl (by linarith), ?_, ⟨hbd.contDiffOn, hbd.fibre_ne_zero,
    fun z hz => (hbd.norm_le z hz).trans (by linarith), fun z hz => (hbd.gradient_le z hz).trans
      (by linarith), hbd.boundary⟩, hm, fun z => ?_, fun j => ?_⟩
  · have hexp : Real.exp Λ₀ ≤ Real.exp Λ := Real.exp_le_exp.2 (le_max_left _ _)
    have hin (i : ι) : Real.exp Λ₀ * √(lam i) ≤ r / 2 :=
      (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)).trans (hl' i).1.inner_le
    have hout (i : ι) : Real.exp (-Λ) * √(lam i) ≤ Real.exp (-Λ₀) * √(lam i) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg (le_max_left _ _)))
        (Real.sqrt_nonneg _)
    refine hnecks (P₀.operator N (endWeight P₀.marks δ δ')) (fun i =>
      ((P i).operator N (endWeight (P i).marks δ 0)).placed (x i) (lam i) (lam i ^ δ)) _ x
        (fun i => √(lam i)) (h₀.isAdmissible.mono (Nat.le_add_right _ _) hCC₁)
          (fun i => ((h i).isAdmissible.placed (x i) (hl i).1 (hlδ i)).mono
            (Nat.le_add_right _ _) hCC₁) had h₀.isInvertible
              (fun i => (h i).isInvertible.placed (h i).isAdmissible (x i) (hl i).1 (hlδ i))
                (fun i => ⟨hnest.mem i, Real.sqrt_pos.2 (hl i).1⟩) (fun i j hij => ?_)
                  (hn₀.mono (fun z hz i => (hout i).trans_lt (hz i)) (hM₁.trans (min_le_right _ _)))
                    (fun i => (hn i).mono (fun z hz => lt_of_lt_of_le hz
                      (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _)))
                        (hM₁.trans (min_le_right _ _))) (fun i j z _ hz => ?_)
                          (fun i j z _ hz => ?_) (fun i j z hz => ?_) (fun i j z hz => ?_)
                            (fun j => ?_) rfl
    · have h₁ := hnest.apart j (x i) (hnest.mem i) fun h₁ =>
        hij (hnest.injective (Complex.ofReal_injective h₁))
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h₁
      linarith [hin i, hin j]
    · exact Piece.vector_eq_zero (hnest.part_eq_zero i z (by linarith [hin i])) j
    · change _ • ((P i).operator N _).vector j _ = _
      rw [Piece.vector_eq_zero (hnest.part_eq_zero_top i _ ((hl' i).1.le_norm_div
        ((hout i).trans hz.le))), smul_zero]
    · linarith [hin i, hnest.le_form i j z hz]
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1
        (Finsupp.mapDomain_support (Finsupp.support_smul hz))
      rw [add_sub_cancel_right, norm_mul, Complex.norm_of_nonneg (hl i).1.le]
      have h₁ := mul_le_mul_of_nonneg_left (hnest.form_le i j b hb) (hl i).1.le
      have h₂ := mul_nonneg (hl i).1.le (norm_nonneg b)
      linarith [(hl' i).1.le_outer, hout i]
    · refine (eLpNorm_congr_ae (g := 0) ?_).trans_le (by simp)
      filter_upwards [ScaledHalfPlane.ae_mem_area _ _] with z hz
      obtain j | ⟨i, j⟩ := j
      · rw [hu.vector_inl (w' := endWeight P₀.marks δ δ') hnest hr.le
          (fun i => (hl' i).1.outer_le hΛ.le hr.le) hz]
        exact (congrArg _ (sub_self _)).trans (smul_zero _)
      · rw [hu.vector_inr (w' := endWeight (P i).marks δ 0) hnest (hl i).1 (hl i).2.2
          ((hl' i).1.sqrt_mul_lt hΛ.le).le hz]
        exact (congrArg _ (sub_self _)).trans (smul_zero _)
  · refine (Motion.norm_glue_part_le h₀.norm_part_le (fun i => (h i).norm_part_le) (fun i => ?_)
      z).trans ?_
    · rw [abs_of_pos (hlδ i)]
      exact Real.rpow_le_one (hl i).1.le (hl' i).1.le_one hδ.le
    · have := mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      linarith [le_abs_self C]
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hκC.trans (by linarith)))
    rw [ENNReal.ofReal_mul (by positivity)]
    obtain j | ⟨i, j⟩ := j
    · have hf : Continuous fun z => P₀.motion.part z (Pi.single j 1) :=
        h₀.isMotion.continuous_part.clm_apply continuous_const
      refine (congrArg (fun f => eLpNorm f 4 _) (funext fun z =>
        Motion.glue_part_inl z j)).trans_le ((hn₀.eLpNorm_le h₀.isAdmissible had.isMarking
          had.isWeight hκ hf.aestronglyMeasurable hf.aestronglyMeasurable fun z hz => ?_).trans
            (mul_le_mul_right (h₀.eLpNorm_part_le j) _))
      by_cases hzx : ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖
      · exact .inr ⟨hzx, le_mul_of_one_le_left (norm_nonneg _) hκ⟩
      · push Not at hzx
        obtain ⟨i, hi⟩ := hzx
        rw [hnest.part_eq_zero i z (hi.trans ((hl' i).1.outer_le hΛ.le hr.le))]
        exact .inl rfl
    · have h₁ : Continuous fun z : ℂ => (P i).motion.part ((z - x i) / lam i) :=
        (h i).isMotion.continuous_part.comp (by fun_prop)
      have hf : Continuous fun z : ℂ => lam i ^ δ •
          (P i).motion.part ((z - x i) / lam i) (Pi.single j 1) :=
        (h₁.clm_apply continuous_const).const_smul (lam i ^ δ)
      refine (congrArg (fun f => eLpNorm f 4 _) (funext fun z =>
        Motion.glue_part_inr z i j)).trans_le (((hn i).eLpNorm_le ((h i).isAdmissible.placed (x i)
          (hl i).1 (hlδ i)) had.isMarking had.isWeight hκ hf.aestronglyMeasurable
            hf.aestronglyMeasurable fun z hz => ?_).trans (mul_le_mul_right
              ((ScaledHalfPlane.eLpNorm_comp_affine (hl i).1 (hlδ i) (x i) (P i).marks
                (endWeight (P i).marks δ 0) fun z =>
                  (P i).motion.part z (Pi.single j 1)).trans_le ((h i).eLpNorm_part_le j)) _))
      by_cases hzx : ‖z - x i‖ < Real.exp Λ * √(lam i)
      · exact .inr ⟨hzx, le_mul_of_one_le_left (norm_nonneg _) hκ⟩
      · rw [hnest.part_eq_zero_top i _ ((hl' i).1.le_norm_div
          ((exp_neg_mul_sqrt_le hΛ.le _).trans (not_lt.1 hzx)))]
        exact .inl (smul_zero _)

end KnotContact.Gluing

end
