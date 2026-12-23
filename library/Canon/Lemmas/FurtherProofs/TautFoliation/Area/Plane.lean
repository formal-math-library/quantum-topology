/-
Stokes' theorem in the plane for a weight with a jump along each half axis.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Stokes' theorem with a weight that is constant on the quadrants

Let `ω` be a continuously differentiable one-form of compact support on the plane and `g` a
function of the quadrant.  The integral of `g dω` is the sum of the integrals of `ω` along the
four half axes, each weighted by the jump of `g` across it, left less right.

## Main result

* `FurtherProofs.TautFoliation.integral_quadrant_mul_extDeriv`
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace FurtherProofs.TautFoliation

/-- On the line: a weight that is constant on the two half lines, against the derivative of a
function of compact support. -/
theorem integral_sign_mul_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (g : SignType → ℝ) :
    ∫ t, g (SignType.sign t) * deriv φ t = (g (-1) - g 1) * φ 0 := by
  have hint : Integrable (deriv φ) :=
    (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  have h1 : ∫ t in Ioi (0 : ℝ), g (SignType.sign t) * deriv φ t = -(g 1 * φ 0) := by
    rw [setIntegral_congr_fun (g := fun t => g 1 * deriv φ t) measurableSet_Ioi
      fun t ht => by simp only [sign_pos (mem_Ioi.1 ht)], integral_const_mul,
      hc.integral_Ioi_deriv_eq hφ 0, mul_neg]
  have h2 : ∫ t in Iio (0 : ℝ), g (SignType.sign t) * deriv φ t = g (-1) * φ 0 := by
    rw [setIntegral_congr_fun (g := fun t => g (-1) * deriv φ t) measurableSet_Iio
      fun t ht => by simp only [sign_neg (mem_Iio.1 ht)], integral_const_mul,
      ← integral_Iic_eq_integral_Iio, hc.integral_Iic_deriv_eq hφ 0]
  have i1 : IntegrableOn (fun t => g (SignType.sign t) * deriv φ t) (Ioi 0) :=
    (hint.const_mul (g 1)).integrableOn.congr_fun
      (fun t ht => by simp only [sign_pos (mem_Ioi.1 ht)]) measurableSet_Ioi
  have i2 : IntegrableOn (fun t => g (SignType.sign t) * deriv φ t) (Iic 0) :=
    (integrableOn_Iic_iff_integrableOn_Iio enorm_ne_top).2
      ((hint.const_mul (g (-1))).integrableOn.congr_fun
        (fun t ht => by simp only [sign_neg (mem_Iio.1 ht)]) measurableSet_Iio)
  rw [← intervalIntegral.integral_Iic_add_Ioi i2 i1, integral_Iic_eq_integral_Iio, h1, h2]
  ring

/-- A function of the signs of two coordinates is measurable. -/
theorem measurable_quadrant (g : SignType → SignType → ℝ) :
    Measurable fun p : ℝ × ℝ => g (SignType.sign p.1) (SignType.sign p.2) := by
  let m : MeasurableSpace SignType := ⊤
  have : DiscreteMeasurableSpace SignType := ⟨fun _ => trivial⟩
  have hs : Measurable (SignType.sign : ℝ → SignType) := by
    refine measurable_to_countable' fun s => ?_
    rcases s with _ | _ | _
    · exact (measurableSet_singleton (0 : ℝ)).congr (by ext; simp [sign_eq_zero_iff])
    · exact (measurableSet_Iio (a := (0 : ℝ))).congr (by ext; simp [sign_eq_neg_one_iff])
    · exact (measurableSet_Ioi (a := (0 : ℝ))).congr (by ext; simp [sign_eq_one_iff])
  exact (Measurable.of_discrete (f := fun s : SignType × SignType => g s.1 s.2)).comp
    ((hs.comp measurable_fst).prodMk (hs.comp measurable_snd))

/-- **Stokes' theorem in the plane with a weight `g` that is constant on the quadrants**: the
boundary consists of the axes, weighted by the jumps of `g` across them, left less right. -/
theorem integral_quadrant_mul_extDeriv {ω : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ} (hω : ContDiff ℝ 1 ω)
    (hc : HasCompactSupport ω) (g : SignType → SignType → ℝ) :
    ∫ z : ℂ, g (SignType.sign z.re) (SignType.sign z.im) * extDeriv ω z ![1, Complex.I] =
      (∫ t : ℝ, (g (SignType.sign t) 1 - g (SignType.sign t) (-1)) * ω t ![1]) +
        ∫ t : ℝ, (g (-1) (SignType.sign t) - g 1 (SignType.sign t)) *
          ω (t * Complex.I) ![Complex.I] := by
  set P : ℂ → ℝ := fun z => ω z ![1] with hP
  set Q : ℂ → ℝ := fun z => ω z ![Complex.I] with hQ
  have hev : ∀ v : Fin 1 → ℂ, ContDiff ℝ 1 (fun z => ω z v) ∧ HasCompactSupport fun z => ω z v :=
    fun v => ⟨(ContinuousAlternatingMap.apply ℝ ℂ ℝ v).contDiff.comp hω,
      hc.comp_left (g := fun α : ℂ [⋀^Fin 1]→L[ℝ] ℝ => α v) rfl⟩
  have hd : ∀ z, extDeriv ω z ![1, Complex.I] = fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I := by
    intro z
    rw [extDeriv_apply (hω.differentiable one_ne_zero z), Fin.sum_univ_two]
    have h0 : (0 : Fin 2).removeNth ![(1 : ℂ), Complex.I] = ![Complex.I] := by
      ext i; fin_cases i; rfl
    have h1 : (1 : Fin 2).removeNth ![(1 : ℂ), Complex.I] = ![1] := by
      ext i; fin_cases i; rfl
    simp [h0, h1, hP, hQ, sub_eq_add_neg]
  have hF : ∀ R : ℂ → ℝ, ContDiff ℝ 1 R → HasCompactSupport R → ∀ v : ℂ,
      Integrable fun p : ℝ × ℝ => g (SignType.sign p.1) (SignType.sign p.2) *
        fderiv ℝ R ⟨p.1, p.2⟩ v := by
    intro R hR hRc v
    obtain ⟨B, hB⟩ : ∃ B, ∀ s t, |g s t| ≤ B := by
      obtain ⟨B, hB⟩ := (Set.toFinite (range fun s : SignType × SignType => |g s.1 s.2|)).bddAbove
      exact ⟨B, fun s t => hB ⟨(s, t), rfl⟩⟩
    refine Integrable.bdd_mul (c := B) ?_ (measurable_quadrant g).aestronglyMeasurable
      (Eventually.of_forall fun p => hB _ _)
    have h : Integrable fun z : ℂ => fderiv ℝ R z v :=
      ((hR.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport (hRc.fderiv_apply ℝ v)
    exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).2 h
  have hline : ∀ R : ℂ → ℝ, ContDiff ℝ 1 R → HasCompactSupport R → ∀ v w : ℂ, w ≠ 0 →
      ContDiff ℝ 1 (fun t : ℝ => R (v + t * w)) ∧ HasCompactSupport (fun t : ℝ => R (v + t * w)) ∧
        ∀ t : ℝ, deriv (fun t : ℝ => R (v + t * w)) t = fderiv ℝ R (v + t * w) w := by
    intro R hR hRc v w hw
    have hl : ContDiff ℝ 1 fun t : ℝ => v + t * w :=
      contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)
    refine ⟨hR.comp hl, ?_, fun t => ?_⟩
    · refine hRc.comp_isClosedEmbedding (g := fun t : ℝ => v + t * w) ?_
      have := (Homeomorph.addLeft v).isClosedEmbedding.comp
        (isClosedEmbedding_smul_left (𝕜 := ℝ) hw)
      simpa [Function.comp_def, Complex.real_smul] using this
    · have h1 : HasDerivAt (fun t : ℝ => v + t * w) w t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).const_add v
      exact ((hR.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1).deriv
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding]
  simp_rw [Complex.measurableEquivRealProd_symm_apply, hd, mul_sub]
  rw [integral_sub (hF Q (hev _).1 (hev _).2 1) (hF P (hev _).1 (hev _).2 Complex.I)]
  have e1 : ∫ p : ℝ × ℝ, g (SignType.sign p.1) (SignType.sign p.2) * fderiv ℝ Q ⟨p.1, p.2⟩ 1 =
      ∫ t : ℝ, (g (-1) (SignType.sign t) - g 1 (SignType.sign t)) * Q (t * Complex.I) := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ (hF Q (hev _).1 (hev _).2 1)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    obtain ⟨h1, h2, h3⟩ := hline Q (hev _).1 (hev _).2 (y * Complex.I) 1 one_ne_zero
    have h4 := integral_sign_mul_deriv h1 h2 fun s => g s (SignType.sign y)
    simp only [h3, Complex.ofReal_zero, zero_mul, add_zero] at h4
    refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans h4
    have : (⟨x, y⟩ : ℂ) = y * Complex.I + x * 1 := by apply Complex.ext <;> simp
    simp only [this]
  have e2 : ∫ p : ℝ × ℝ, g (SignType.sign p.1) (SignType.sign p.2) *
      fderiv ℝ P ⟨p.1, p.2⟩ Complex.I =
      ∫ t : ℝ, (g (SignType.sign t) (-1) - g (SignType.sign t) 1) * P t := by
    rw [Measure.volume_eq_prod, integral_prod _ (hF P (hev _).1 (hev _).2 Complex.I)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    obtain ⟨h1, h2, h3⟩ := hline P (hev _).1 (hev _).2 x Complex.I Complex.I_ne_zero
    have h4 := integral_sign_mul_deriv h1 h2 fun s => g (SignType.sign x) s
    simp only [h3, Complex.ofReal_zero, zero_mul, add_zero] at h4
    refine (integral_congr_ae (Eventually.of_forall fun y => ?_)).trans h4
    have : (⟨x, y⟩ : ℂ) = x + y * Complex.I := by apply Complex.ext <;> simp
    simp only [this]
  rw [e1, e2, sub_eq_add_neg, ← integral_neg, add_comm]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [hP]
  ring

end FurtherProofs.TautFoliation
