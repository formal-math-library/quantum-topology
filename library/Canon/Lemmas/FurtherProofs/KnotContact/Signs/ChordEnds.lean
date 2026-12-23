/-
At the ends of a map that is asymptotic to a chord the linearised equation tends to that of the
operators of the chord.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FrameAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FrameExtension
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.GaugeLimit
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StaticEnds

/-!
# Ends at chords

The capping and cocapping operators of a chord are, far out, the linearised equation of the cylinder
over the chord.  So the linearised equation of a map that is asymptotic to this cylinder tends to
these operators.

## Main results

* `KnotContact.DiscProblem.hasEnd_of_isAsymptoticToCylinder`
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {U u : ℂ → Phase}
  {κ x σ R R' : ℝ} {P : DiscProblem} {C : EndOperator}

/-- **Ends at chords.**  Where a map is asymptotic to a cylinder, its linearised equation tends to
an operator with the end of this cylinder. -/
theorem DiscProblem.hasEnd_of_isAsymptoticToCylinder (hJ : IsCylindrical J) (hp : ∀ s, K 0 s ≠ p)
    (hU : IsCylinderMap U κ) (hUJ : ∀ w, fderiv ℝ U w 1 + J (U w) (fderiv ℝ U w Complex.I) = 0)
    (hU₀ : U 0 ∈ conormalCone K ∪ fibreCone p)
    (hU₁ : U (Real.pi * Complex.I) ∈ conormalCone K ∪ fibreCone p) (hσ : σ = 1 ∨ σ = -1)
    (hu : ContDiffOn ℝ ∞ (fun w => u (x + Complex.exp w)) {w ∈ endStrip | R ≤ σ * w.re})
    (h : IsAsymptoticToCylinder u x σ U)
    (hpot : ∀ w ∈ endStrip, R < σ * w.re → (u (x + Complex.exp w)).2 ≠ 0 ∧
      P.potential (x + Complex.exp w) = linearPotential J u upperHalf (x + Complex.exp w))
    (hfr : ∀ s t : ℝ, R < σ * t → |s - x| = Real.exp t →
      u s ∈ conormalCone K ∪ fibreCone p ∧ P.frame s = linkCondition K p J (u s))
    (hC : C.IsStaticBeyond J U (linkCondition K p J (U 0))
      (linkCondition K p J (U (Real.pi * Complex.I))) R') : P.HasEnd x σ C := by
  have hTc : (linkTarget K p J).IsComplex := isComplex_linkTarget hJ
  have hTi : (linkTarget K p J).IsInvariant := isInvariant_linkTarget hJ
  obtain ⟨N, hNs, hNi, hN⟩ := exists_linkFrame_extension hp
  let G (y : Phase) : (Fin 3 → ℝ) →L[ℝ] Vec := (complexFrame J y).inverse.comp (N y)
  have hGs : ContDiffOn ℝ ∞ G {y | y.2 ≠ 0} :=
    (hTc.contDiffOn_inverse contDiffOn_id fun _ h => h).clm_comp hNs
  have hGi : ∀ (c : ℝ) (y : Phase), 0 < c → y.2 ≠ 0 → G (scaleFibre c y) = G y :=
    fun c y hc hy => ContinuousLinearMap.ext fun e => by
      simp only [G, ContinuousLinearMap.comp_apply, hNi c hc]
      exact hTc.inverse_scaleFibre hTi hc hy _
  have hG : ∀ y ∈ conormalCone K ∪ fibreCone p, G y = linkCondition K p J y := fun y hy => by
    simp only [G, hN y hy]
    rfl
  have h1 := isExpDecaying_comp hGs hGi hU hσ hu h
  have h2 : ContDiffOn ℝ ∞ (fun w : ℂ => G (u (x + Complex.exp w)) - G (U (w.im * Complex.I)))
      (stripTail σ R) :=
    (hGs.comp (hu.mono fun w hw => ⟨hw.1, le_of_lt hw.2⟩) fun w hw => (hpot w hw.1 hw.2).1).sub
      (hGs.comp (hU.1.comp ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul
        contDiff_const)).contDiffOn fun _ _ => hU.2.1 _)
  obtain ⟨hR', hr, hl, hp'⟩ := id hC
  refine ⟨R', hC.isStatic, (h1.comp_edge hσ h2 ⟨le_rfl, Real.pi_pos.le⟩).congr (R := R)
    fun w hw hw' => ?_, (h1.comp_edge hσ h2 ⟨Real.pi_pos.le, le_rfl⟩).congr (R := R)
      fun w hw hw' => ?_, ((linkTarget K p J).isExpDecaying_potential hTc hTi hU hUJ hσ hu h).congr
        (R := R) fun w hw hw' => ?_⟩
  · obtain ⟨h3, h4⟩ := hfr (x + Real.exp w.re) w.re hw' (by simp)
    rw [h4, hr R' le_rfl, ← hG _ h3, ← hG _ hU₀]
    simp
  · obtain ⟨h3, h4⟩ := hfr (x - Real.exp w.re) w.re hw' (by simp)
    rw [h4, hl (-R') le_rfl, ← hG _ h3, ← hG _ hU₁]
    simp [Complex.exp_add, sub_eq_add_neg]
  · rw [(hpot w hw hw').2]
    refine congrArg₂ _ rfl ?_
    have h3 : w.im ∈ Ioc (-Real.pi) Real.pi := ⟨by linarith [hw.1, Real.pi_pos], hw.2⟩
    have h4 : (R' * Complex.exp (w.im * Complex.I) : ℂ) ∈ upperHalf := by
      change 0 ≤ (R' * Complex.exp (w.im * Complex.I) : ℂ).im
      rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      exact mul_nonneg hR'.le (Real.sin_nonneg_of_mem_Icc hw)
    ext1 v
    rw [smul_apply, hp' _ h4 (by simp [abs_of_pos hR']), smul_inv_smul₀ (by simp [hR'.ne']),
      Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I hR' h3]
    rfl

end KnotContact

end
