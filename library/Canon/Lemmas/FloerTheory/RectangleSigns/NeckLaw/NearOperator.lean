/-
Framed strips with fields near those of two pieces have operators patched from theirs.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationEquation
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.NearPatching
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GluedStrip

/-!
# Operators of fields near those of two pieces

The term of a framed strip is bounded against the scale.  So framed strips with two punctures,
whose structures tend to those of two pieces uniformly where a piece is seen and whose terms do so
against the scale, have operators along the scaling that are patched from those of the pieces as
finely as wished, uniformly in the parameter.

## Main results

* `FloerTheory.RectangleSigns.exists_scale_term_le`: the bound of a term.
* `FloerTheory.RectangleSigns.scale_norm_scaledTerm_sub_le`: the change of the scaled term.
* `FloerTheory.RectangleSigns.exists_isPatched_of_fields_near`: the patched operators.
-/

open Complex (equivRealProdCLM)
open Set Filter Topology MeasureTheory HeegaardFloer FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Gauge
open FarFloer.Signs (IsLeadMap)
open scoped Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {C : Finset ℝ} {K K' : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φp φm : Fin d → ℝ} {ψ : C → Fin d → ℝ}

/-- The factors at a puncture of two structures differ by at most the structures. -/
theorem norm_cornerFactor_sub_le (a a' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (κ : ℂ) :
    ‖cornerFactor a κ - cornerFactor a' κ‖ ≤ ‖κ‖ * ‖a - a'‖ := by
  have e : cornerFactor a κ - cornerFactor a' κ = (-κ.im) • (a - a') := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [sub_apply, smul_apply, cornerFactor_apply]
    module
  rw [e, norm_smul, norm_neg, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm κ) (norm_nonneg _)

/-- The change of the term at a puncture is bounded by bounds of the structures. -/
theorem norm_cornerShift_le {c τ M : ℝ} {x : ℝ × ℝ} (hτ : ‖K (τ, x)‖ ≤ M) (h1 : ‖K (1, x)‖ ≤ M)
    (hk : cornerDeriv c (equivRealProdCLM.symm x) ≠ 0) :
    ‖cornerShift c K τ x‖ ≤ (1 + M) ^ 2 := by
  set k := cornerDeriv c (equivRealProdCLM.symm x)
  have hk0 : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 hk
  have hM : 0 ≤ M := (norm_nonneg _).trans hτ
  calc ‖cornerShift c K τ x‖
      ≤ ‖cornerFactor (K (τ, x)) k‖ * ‖cornerFactor (K (1, x)) k⁻¹‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖k‖ * (1 + M)) * (‖k⁻¹‖ * (1 + M)) :=
        mul_le_mul ((norm_cornerFactor_le _ _).trans (by gcongr))
          ((norm_cornerFactor_le _ _).trans (by gcongr)) (norm_nonneg _) (by positivity)
    _ = (1 + M) ^ 2 := by rw [norm_inv]; field_simp

/-- Nearby structures change the term at a puncture nearly alike. -/
theorem norm_cornerShift_sub_le {c τ M ε : ℝ} {x : ℝ × ℝ} (hτ : ‖K' (τ, x)‖ ≤ M)
    (h1 : ‖K (1, x)‖ ≤ M) (hk : cornerDeriv c (equivRealProdCLM.symm x) ≠ 0)
    (hdτ : ‖K' (τ, x) - K (τ, x)‖ ≤ ε) (hd1 : ‖K' (1, x) - K (1, x)‖ ≤ ε) :
    ‖cornerShift c K' τ x - cornerShift c K τ x‖ ≤ 2 * (1 + M) * ε := by
  set k := cornerDeriv c (equivRealProdCLM.symm x)
  have hk0 : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 hk
  have hM : 0 ≤ M := (norm_nonneg _).trans hτ
  have hε : 0 ≤ ε := (norm_nonneg _).trans hdτ
  have e : cornerShift c K' τ x - cornerShift c K τ x =
      (cornerFactor (K' (τ, x)) k).comp (cornerFactor (K' (1, x)) k⁻¹ -
          cornerFactor (K (1, x)) k⁻¹) +
        (cornerFactor (K' (τ, x)) k - cornerFactor (K (τ, x)) k).comp
          (cornerFactor (K (1, x)) k⁻¹) := by
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
    simp only [cornerShift, k]
    abel
  rw [e]
  calc ‖_‖ ≤ (‖k‖ * (1 + M)) * (‖k⁻¹‖ * ε) + (‖k‖ * ε) * (‖k⁻¹‖ * (1 + M)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
        exacts [(norm_cornerFactor_le _ _).trans (by gcongr),
          (norm_cornerFactor_sub_le _ _ _).trans (by gcongr),
          (norm_cornerFactor_sub_le _ _ _).trans (by gcongr),
          (norm_cornerFactor_le _ _).trans (by gcongr)]
    _ = 2 * (1 + M) * ε := by rw [norm_inv]; field_simp; ring

/-- **The term of a framed strip is bounded against the scale.** -/
theorem exists_scale_term_le (hK : IsFramedStrip C K B φp φm ψ) (hC : IsSpaced C) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ interior strip, scale C x * ‖B x‖ ≤ M := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  choose M hM using fun c : C => (hK.cornerTerm_props hC c fun _ => 0).exists_bound
  obtain ⟨M₀, hM₀⟩ := (hK.mainTerm_props hC).exists_bound
  obtain ⟨MK, hMK⟩ := exists_bound_family hK hC
  refine ⟨|M₀| + (1 + |MK|) * ∑ c, |M c|, by positivity, fun x hx => ?_⟩
  have hxs : x ∈ puncturedStrip C := interior_strip_subset hx
  obtain ⟨hs0, hs1, -⟩ := scale_spec C x
  by_cases hnear : ∃ c : C, cornerSize c (equivRealProdCLM.symm x) < 1 / 256
  · obtain ⟨c, hc⟩ := hnear
    obtain ⟨hy, hye, -, hinv, hdeep⟩ := cornerMap_near hC c.2 hxs
    obtain ⟨hcut, -⟩ := hdeep (hc.le.trans (by norm_num))
    set y := holoMap (cornerMap c) x
    set k := cornerDeriv c (equivRealProdCLM.symm x)
    have hP : ‖(cornerFactor (K (1, x)) k⁻¹).comp (B x)‖ ≤ |M c| := by
      have h := hM c (1, y) ⟨h1, hy, trivial⟩
      have e : cornerTerm c K B (fun _ => 0) y = (cornerFactor (K (1, x)) k⁻¹).comp (B x) := by
        rw [cornerTerm, hcut, foldHeight_props.2.2 y (by rw [hye]; linarith)]
        simp only [cornerPullTerm, Prod.mk.eta, y, hinv, k]
        ext v : 1
        simp
      rw [← e]
      exact h.trans (le_abs_self _)
    have eB : B x = (cornerFactor (K (1, x)) k).comp ((cornerFactor (K (1, x)) k⁻¹).comp (B x)) :=
      calc B x = (cornerShift c K 1 x).comp (B x) := by
            rw [cornerShift_one hK c.2 hxs, ContinuousLinearMap.id_comp]
        _ = _ := ContinuousLinearMap.comp_assoc _ _ _
    calc scale C x * ‖B x‖
        ≤ scale C x * (‖k‖ * (1 + |MK|) * |M c|) := by
          refine mul_le_mul_of_nonneg_left ?_ hs0.le
          rw [eB]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            ((norm_cornerFactor_le _ _).trans
              (by gcongr; exact (hMK 1 h1 x hxs).trans (le_abs_self _))) hP (norm_nonneg _)
            (by positivity))
      _ = scale C x * ‖k‖ * ((1 + |MK|) * |M c|) := by ring
      _ ≤ 1 * ((1 + |MK|) * ∑ c, |M c|) := by
          gcongr
          exacts [scale_mul_norm_cornerDeriv_le c.2 x,
            Finset.single_le_sum (f := fun c => |M c|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ c)]
      _ ≤ _ := by rw [one_mul]; exact le_add_of_nonneg_left (abs_nonneg _)
  · push Not at hnear
    have h := hM₀ (1, x) ⟨h1, hxs.1.1, trivial⟩
    rw [mainTerm, mainCut_core₀ fun c hc => hnear ⟨c, hc⟩, one_smul] at h
    exact ((mul_le_of_le_one_left (norm_nonneg _) hs1).trans (h.trans (le_abs_self _))).trans
      (le_add_of_nonneg_right (by positivity))

/-- **Nearby fields have nearby scaled terms** against the scale. -/
theorem scale_norm_scaledTerm_sub_le (hC : IsSpaced C) {τ M ε σ : ℝ} {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip C) (hs : 0 ≤ σ) (hb : ‖K (τ, x)‖ ≤ M ∧ ‖K (1, x)‖ ≤ M)
    (hb' : ‖K' (τ, x)‖ ≤ M ∧ ‖K' (1, x)‖ ≤ M) (hB : σ * ‖B x‖ ≤ M)
    (hd : ‖K' (τ, x) - K (τ, x)‖ ≤ ε ∧ ‖K' (1, x) - K (1, x)‖ ≤ ε)
    (hdB : σ * ‖B' x - B x‖ ≤ ε) :
    σ * ‖scaledTerm C K' B' τ x - scaledTerm C K B τ x‖ ≤
      (1 + C.card) * (3 * (1 + M) ^ 2 * ε) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hb.1
  have hε : 0 ≤ ε := (norm_nonneg _).trans hd.1
  set q := 3 * (1 + M) ^ 2 * ε
  have hq : ε ≤ q := le_mul_of_one_le_left hε (by nlinarith)
  have hterm : ∀ c ∈ C,
      σ * ‖(cornerShift c K' τ x).comp (B' x) - (cornerShift c K τ x).comp (B x)‖ ≤ q := by
    intro c hc
    have hk := cornerDeriv_ne_zero hc hx
    have e : (cornerShift c K' τ x).comp (B' x) - (cornerShift c K τ x).comp (B x) =
        (cornerShift c K' τ x).comp (B' x - B x) +
          (cornerShift c K' τ x - cornerShift c K τ x).comp (B x) := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
      abel
    calc σ * ‖_‖
        ≤ σ * ((1 + M) ^ 2 * ‖B' x - B x‖ + 2 * (1 + M) * ε * ‖B x‖) := by
          rw [e]
          exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
              (norm_cornerShift_le hb'.1 hb'.2 hk) (norm_nonneg _)))
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
              (norm_cornerShift_sub_le hb'.1 hb.2 hk hd.1 hd.2) (norm_nonneg _))))) hs
      _ = (1 + M) ^ 2 * (σ * ‖B' x - B x‖) +
          2 * (1 + M) * ε * (σ * ‖B x‖) := by ring
      _ ≤ (1 + M) ^ 2 * ε + 2 * (1 + M) * ε * (1 + M) := by
          gcongr
          linarith
      _ = q := by ring
  obtain ⟨hm₀, hm₁⟩ := mainCut_mem hC x
  have hcut : ∀ c, punctureCut core₀ c x ∈ Icc (0 : ℝ) 1 := fun c => profile_mem_Icc _ _ _
  have e : scaledTerm C K' B' τ x - scaledTerm C K B τ x = mainCut core₀ C x • (B' x - B x) +
      ∑ c ∈ C, punctureCut core₀ c x •
        ((cornerShift c K' τ x).comp (B' x) - (cornerShift c K τ x).comp (B x)) := by
    simp only [scaledTerm, smul_sub, Finset.sum_sub_distrib]
    abel
  calc σ * ‖_‖
      ≤ σ * (mainCut core₀ C x * ‖B' x - B x‖ + ∑ c ∈ C, punctureCut core₀ c x *
          ‖(cornerShift c K' τ x).comp (B' x) - (cornerShift c K τ x).comp (B x)‖) := by
        rw [e]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)))) hs
        · rw [norm_smul, Real.norm_of_nonneg hm₀]
        · rw [norm_smul, Real.norm_of_nonneg (hcut c).1]
    _ ≤ q + ∑ c ∈ C, q := by
        rw [mul_add, Finset.mul_sum]
        refine add_le_add ?_ (Finset.sum_le_sum fun c hc => ?_)
        · rw [mul_left_comm]
          exact ((mul_le_of_le_one_left (by positivity) hm₁).trans hdB).trans hq
        · rw [mul_left_comm]
          exact (mul_le_of_le_one_left (by positivity) (hcut c).2).trans (hterm c hc)
    _ = (1 + C.card) * q := by rw [Finset.sum_const, nsmul_eq_mul]; ring

variable {T : ℝ}

/-- **Where a piece is seen only its puncture changes the scaled term**: the scaled term is that
of one puncture for the fields moved to the piece. -/
theorem scaledTerm_side (hT : 4 ≤ T) {k : Bool} {τ : ℝ} {x : ℝ × ℝ} (hx : x.2 ∈ neckSide T k) :
    scaledTerm ({0, 2 * T} : Finset ℝ) K B τ x =
      scaledTerm ({0} : Finset ℝ) (fun q => K (q.1, moveTime (-glueShift T k) q.2))
        (fun y => B (moveTime (-glueShift T k) y)) τ (moveTime (glueShift T k) x) := by
  have hfar : punctureCut core₀ (glueShift T !k) x = 0 :=
    profile_of_ge (by norm_num) (le_trans (by norm_num) (one_fourth_le_cornerSize_side hT hx))
  have hcut : punctureCut core₀ 0 (moveTime (glueShift T k) x) =
      punctureCut core₀ (glueShift T k) x := by
    rw [punctureCut, punctureCut, cornerSize_piece]
  have hd := cornerDeriv_piece T k x
  have hne : (0 : ℝ) ≠ 2 * T := by linarith
  simp only [scaledTerm, mainCut, Finset.sum_singleton, Finset.sum_pair hne, cornerShift,
    moveTime_neg_moveTime, hcut, hd]
  cases k <;> simp [glueShift] at hfar ⊢ <;> simp [hfar] <;>
    exact zero_smul ℝ (_ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))

variable {P : Bool → ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {S : Bool → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φ : Fin 4 → Fin d → ℝ} {φw : Fin d → ℝ}

/-- **Fields near those of the pieces have operators patched from theirs**, as finely as wished
for long necks and at all parameters at once. -/
theorem exists_isPatched_of_fields_near
    (h₁ : IsFramedStrip ({0} : Finset ℝ) (P false) (S false) φw (φ 0) fun _ => φ 1)
    (h₂ : IsFramedStrip ({0} : Finset ℝ) (P true) (S true) (φ 3) φw fun _ => φ 2)
    {Kg : ℝ → ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Bg : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ∀ᶠ T in atTop, IsFramedStrip ({0, 2 * T} : Finset ℝ) (Kg T) (Bg T) (φ 3) (φ 0)
      (cornerEnds (2 * T) φ))
    (hclose : ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ k,
      ∀ᵐ x ∂puncturedMeasure ({0, 2 * T} : Finset ℝ), x.2 ∈ neckSide T k →
        (∀ τ ∈ Icc (0 : ℝ) 1,
          ‖Kg T (τ, x) - P k (τ, moveTime (glueShift T k) x)‖ ≤ ε) ∧
        scale ({0, 2 * T} : Finset ℝ) x * ‖Bg T x - S k (moveTime (glueShift T k) x)‖ ≤ ε) :
    ∃ c : ℝ, ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hh : 1 / 5 ≤ 2 * T)
      (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T), ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ L : Bool → PuncturedSections d isSpaced_zero 4 →L[ℝ]
        Lp (Fin d → ℂ) 4 (puncturedMeasure ({0} : Finset ℝ)),
      (∀ k, IsLeadMap (fun x => P k (τ, x)) (scaledTerm ({0} : Finset ℝ) (P k) (S k) τ) (L k)) →
      (neckPatching d 4 (fun _ : Bool => isSpaced_zero) (isSpaced_pair hh) hN
        (gluePunctures_pair T)).IsPatched
          (rectangleFramedMap hh (Kg T) (Bg T) τ) (L false) (L true) c ε := by
  obtain ⟨M₁, hM₁⟩ := exists_bound_family h₁ isSpaced_zero
  obtain ⟨M₂, hM₂⟩ := exists_bound_family h₂ isSpaced_zero
  obtain ⟨N₁, hN₁₀, hN₁⟩ := exists_scale_term_le h₁ isSpaced_zero
  obtain ⟨N₂, hN₂₀, hN₂⟩ := exists_scale_term_le h₂ isSpaced_zero
  set a := |M₁| + |M₂| + N₁ + N₂
  have ha : 0 ≤ a := by positivity
  have hP : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y ∈ puncturedStrip ({0} : Finset ℝ), ‖P k (τ, y)‖ ≤ a :=
    fun k τ hτ y hy => by
      cases k
      · linarith [hM₁ τ hτ y hy, le_abs_self M₁, abs_nonneg M₂]
      · linarith [hM₂ τ hτ y hy, le_abs_self M₂, abs_nonneg M₁]
  have hS : ∀ k, ∀ y ∈ interior strip, scale ({0} : Finset ℝ) y * ‖S k y‖ ≤ a := fun k y hy => by
    cases k
    · linarith [hN₁ y hy, abs_nonneg M₁, abs_nonneg M₂]
    · linarith [hN₂ y hy, abs_nonneg M₁, abs_nonneg M₂]
  obtain ⟨c, C, -, hC, hpatch⟩ := exists_isPatched_neckPatching_near d 4
    (fun _ : Bool => isSpaced_zero) ha
  set q := 6 * (1 + (a + 1)) ^ 2
  have hq : 1 ≤ q := by
    have := one_le_pow₀ (n := 2) (show (1 : ℝ) ≤ 1 + (a + 1) by linarith)
    linarith
  refine ⟨c, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ > 0, q * δ ≤ 1 ∧ C * (q * δ) ≤ ε / 2 := by
    refine ⟨min 1 (ε / (2 * (C + 1))) / q, by positivity, ?_, ?_⟩ <;>
      rw [mul_div_cancel₀ _ (by positivity)]
    · exact min_le_left _ _
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC).trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
  filter_upwards [hG, hclose δ hδ, eventually_gt_atTop 0, eventually_ge_atTop (2 * C / ε)]
    with T hG hd hT0 hTC hh hN τ hτ L hL
  have hpat := hpatch T hN (isSpaced_pair hh) (gluePunctures_pair T) (fun x => Kg T (τ, x))
    (scaledTerm ({0, 2 * T} : Finset ℝ) (Kg T) (Bg T) τ) (fun k x => P k (τ, x))
    (fun k => scaledTerm ({0} : Finset ℝ) (P k) (S k) τ) _ L (q * δ)
    (isLeadMap_rectangleFramedMap (hh := hh) hG hτ) hL (by positivity) hδ1
    (fun k => (ae_mem_puncturedStrip _).mono fun y hy => hP k τ hτ y hy) fun k => ?_
  · have hCT : C / T + C * (q * δ) ≤ ε := by
      have : C / T ≤ ε / 2 := by
        rw [div_le_div_iff₀ hT0 two_pos]
        rw [div_le_iff₀ hε] at hTC
        linarith
      linarith
    exact ⟨hpat.one_le, hpat.cutW_le, hpat.resW_le, hpat.resE_le,
      fun y => (hpat.ins y).trans (mul_le_mul_of_nonneg_right hCT (norm_nonneg _)),
      fun y => (hpat.ins' y).trans (mul_le_mul_of_nonneg_right hCT (norm_nonneg _)),
      fun y => (hpat.res y).trans (mul_le_mul_of_nonneg_right hCT (norm_nonneg _)),
      fun y => (hpat.res' y).trans (mul_le_mul_of_nonneg_right hCT (norm_nonneg _))⟩
  filter_upwards [hd k, ae_mem_interior _] with x hx hxi hxk
  obtain ⟨hK, hB⟩ := hx hxk
  set m := moveTime (glueShift T k) x with hm
  have hmi : m ∈ interior strip := by
    rw [HeegaardFloer.strip, interior_prod_eq, interior_univ] at hxi ⊢
    exact ⟨hxi.1, mem_univ _⟩
  have hms : m ∈ puncturedStrip ({0} : Finset ℝ) := interior_strip_subset hmi
  have hs := (scale_spec ({0, 2 * T} : Finset ℝ) x).1.le
  have hsm : scale ({0, 2 * T} : Finset ℝ) x * ‖S k m‖ ≤ a := by
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hS k m hmi)
    have h := mul_le_mul_of_nonneg_right
      (scaleRatio_le_one (fun _ : Bool => ({0} : Finset ℝ)) T k x)
      (scale_spec ({0} : Finset ℝ) m).1.le
    rwa [gluePunctures_pair, one_mul, Punctured.scaleRatio, mul_assoc,
      mul_comm (unscale _ _), (scale_spec _ _).2.2, mul_one] at h
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hδ' : δ ≤ q * δ := le_mul_of_one_le_left hδ.le hq
  have hb : ∀ σ ∈ Icc (0 : ℝ) 1, ‖Kg T (σ, x)‖ ≤ a + 1 := fun σ hσ =>
    (norm_le_norm_add_norm_sub' _ (P k (σ, m))).trans
      (add_le_add (hP k σ hσ m hms) ((hK σ hσ).trans (hδ'.trans hδ1)))
  refine ⟨(hK τ hτ).trans hδ', ?_⟩
  rw [scaledTerm_side hN.four_le hxk]
  refine (scale_norm_scaledTerm_sub_le (M := a + 1) (ε := δ) isSpaced_zero hms hs
    ⟨(hP k τ hτ m hms).trans (by linarith), (hP k 1 m1 m hms).trans (by linarith)⟩ ?_
    (hsm.trans (by linarith)) ?_ ?_).trans_eq ?_
  · simpa [hm] using And.intro (hb τ hτ) (hb 1 m1)
  · simpa [hm] using And.intro (hK τ hτ) (hK 1 m1)
  · simpa [hm] using hB
  · simp [q]
    ring

end FloerTheory.RectangleSigns

end
