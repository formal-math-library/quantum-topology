/-
The derivative of the band equation and the linearisation of its divided coefficients.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexZeros

/-!
# The derivative of the band equation

The equation with a band term is differentiable on its domain.  At the height of the divided
coefficients their linearisation is the divided derivative in the sections, moved, and where the
divided change of the height has a Lipschitz column the derivative at a nearby height differs from
the one at that height by at most that constant and has that column in the height (Ozsváth and
Szabó, proof of Theorem 8.16).

## Main results

* `FloerTheory.RectangleSigns.differentiableAt_heightMap`: differentiability.
* `FloerTheory.RectangleSigns.exists_deriv_eq_shiftValue`: the linearisation.
* `FloerTheory.RectangleSigns.norm_fderiv_band_le`: the derivative at a nearby height.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C C' : Finset ℝ} {hC : IsSpaced C}
  {hC' : IsSpaced C'} {U : Set ℝ} {ρ R r c τ : ℝ} {a : TR.LeadCoeff d ℝ} {b : TR.ZeroCoeff d ℝ}
  {w : ℝ → ℝ}

/-- The equation with a band term is differentiable on its domain. -/
theorem differentiableAt_heightMap (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b) {z : ℝ × PuncturedSections d hC p}
    (hz : z ∈ puncturedDomain U ρ) : DifferentiableAt ℝ (heightMap a b w) z := by
  have hd : DifferentiableAt ℝ (puncturedMap a b) z :=
    ((contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hz)).differentiableAt (by simp)
  exact hd.fun_add (differentiableAt_fst.smul
    ((FloerAnalysis.bandTerm (hC := hC) (p := p) (d := d) w).differentiableAt.comp z
      differentiableAt_snd))

/-- **The linearisation of the moved divided coefficients** at a section with values well inside
the ball is the divided derivative in the sections, moved. -/
theorem exists_deriv_eq_shiftValue (h : C' = C.image (· + τ)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) (hw : Continuous w) {Bw : ℝ}
    (hBw : ∀ s, |w s| ≤ Bw) (hne : ∀ s, 1 + c * w s ≠ 0)
    {M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    (hM : ∀ f, M f =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • f x)
    {Jt : Jets (puncturedMeasure C') p (Fin d → ℂ) (PuncturedSections d hC' p)}
    (hJt : IsStoredJets Jt) {K : Coefficients (puncturedMeasure C') p (Fin d → ℂ)}
    (hKa : ∀ q e, K.a q e = (1 + c * w (moveTime τ q).2)⁻¹ • a (moveTime τ q) (c, e))
    (hKb : ∀ q e, K.b q e =
      (1 + c * w (moveTime τ q).2)⁻¹ • scaledZero C b (moveTime τ q) (c, e))
    (hr : r < ρ) (hKr : K.radius = r) {m : ℝ} (hm : 0 < m)
    {ζ : PuncturedSections d hC' p} (hζ : ∀ x, ‖rep (shiftSections (hC' := hC)
      (isShiftCut_translate (image_translate_symm h)) ζ) x‖ + 2 * m ≤ r)
    (hζ' : ∀ x, ‖rep ζ x‖ + 2 * m ≤ r) :
    ∃ hin : K.InBall Jt ζ, ∀ v, K.deriv Jt hin v = shiftValue (isShiftCut_translate h)
      (M (fderiv ℝ (heightMap a b w) (c, shiftSections (hC' := hC)
        (isShiftCut_translate (image_translate_symm h)) ζ)
        (0, shiftSections (hC' := hC) (isShiftCut_translate (image_translate_symm h)) v))) := by
  set fr : PuncturedSections d hC' p →L[ℝ] PuncturedSections d hC p :=
    shiftSections (isShiftCut_translate (image_translate_symm h))
  have hsto : ∀ η, ∀ᵐ x ∂puncturedMeasure C', Jt.val η x = rep η x := fun η => by
    filter_upwards [hJt η, rep_ae_eq η] with x h₁ h₂
    exact h₁.1.trans h₂
  have hmargin : ∀ᵐ x ∂puncturedMeasure C', ‖Jt.val ζ x‖ + 2 * m ≤ K.radius := by
    filter_upwards [hsto ζ] with x hx
    rw [hx, hKr]
    exact hζ' x
  have hin : K.InBall Jt ζ := by
    filter_upwards [hmargin] with x hx
    rw [mem_closedBall_zero_iff]
    linarith
  refine ⟨hin, fun v => ?_⟩
  obtain ⟨Kr, hKr0, hKrle⟩ := exists_norm_rep_le (d := d) (hC := hC) hp hp'
  obtain ⟨Kr', hKr'0, hKr'le⟩ := exists_norm_rep_le (d := d) (hC := hC') hp hp'
  have hnear : ∀ᶠ η in 𝓝 ζ, Kr * ‖fr (η - ζ)‖ ≤ m ∧ Kr' * ‖η - ζ‖ ≤ m := by
    have h₁ : Continuous fun η => Kr * ‖fr (η - ζ)‖ := by fun_prop
    have h₂ : Continuous fun η => Kr' * ‖η - ζ‖ := by fun_prop
    exact ((h₁.tendsto' ζ 0 (by simp)).eventually_le_const hm).and
      ((h₂.tendsto' ζ 0 (by simp)).eventually_le_const hm)
  let S : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure C') := shiftValue (isShiftCut_translate h)
  have heq : K.op Jt =ᶠ[𝓝 ζ] fun η => S (M (heightMap a b w (c, fr η))) := by
    filter_upwards [hnear] with η hη
    have hη₁ : ∀ x, ‖rep (fr η) x‖ ≤ r := fun x => by
      have e := norm_add_le (rep (fr ζ) x) (rep (fr (η - ζ)) x)
      rw [← Pi.add_apply, ← map_add rep, ← map_add fr, add_sub_cancel] at e
      linarith [hζ x, hKrle (fr (η - ζ)) x]
    have hη₂ : K.InBall Jt η := by
      filter_upwards [hsto η] with x hx
      rw [mem_closedBall_zero_iff, hx, hKr]
      have e := norm_add_le (rep ζ x) (rep (η - ζ) x)
      rw [← Pi.add_apply, ← map_add rep, add_sub_cancel] at e
      linarith [hζ' x, hKr'le (η - ζ) x]
    exact op_eq_shiftValue_heightMap h hp hp' hab hc hw hBw hne hM hJt hKa hKb hη₂ hr hη₁
  have hdiff := differentiableAt_heightMap (w := w) hp hp' hab
    (z := (c, fr ζ)) ⟨hc, r, hr, fun x => by linarith [hζ x]⟩
  have h₂ := (S.comp M).hasFDerivAt.comp ζ (hdiff.hasFDerivAt.comp ζ
    ((hasFDerivAt_prodMk_right c (fr ζ)).comp ζ fr.hasFDerivAt))
  have h₁ := (hasFDerivAt_op Jt K hin (by linarith : 0 < 2 * m) hmargin).congr_of_eventuallyEq
    heq.symm
  exact DFunLike.congr_fun (h₁.unique h₂) v

/-- The derivative of a map that is, after division and up to a column, Lipschitz in the change of
the first variable. -/
theorem norm_fderiv_shift_le {W E F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × W → E) (M : E →L[ℝ] F) {c : ℝ} {x₀ : W} {col : F} {θ ρ₀ : ℝ} (hθ : 0 ≤ θ)
    (hlip : ∀ z ∈ closedBall (0 : W × ℝ) ρ₀, ∀ z' ∈ closedBall (0 : W × ℝ) ρ₀,
      ‖M (f (c + z.2, x₀ + z.1) - f (c, x₀ + z.1)) -
        M (f (c + z'.2, x₀ + z'.1) - f (c, x₀ + z'.1)) - (z.2 - z'.2) • col‖ ≤ θ * ‖z - z'‖)
    {z : W × ℝ} (hz : ‖z‖ < ρ₀) (h₁ : DifferentiableAt ℝ f (c + z.2, x₀ + z.1))
    (h₂ : DifferentiableAt ℝ f (c, x₀ + z.1)) :
    ‖M (fderiv ℝ f (c + z.2, x₀ + z.1) (1, 0)) - col‖ ≤ θ ∧
    ∀ v, ‖M (fderiv ℝ f (c + z.2, x₀ + z.1) (0, v) -
      fderiv ℝ f (c, x₀ + z.1) (0, v))‖ ≤ θ * ‖v‖ := by
  have hA₁ : HasFDerivAt (fun y : W × ℝ => (c + y.2, x₀ + y.1))
      ((ContinuousLinearMap.snd ℝ W ℝ).prod (ContinuousLinearMap.fst ℝ W ℝ)) z :=
    ((ContinuousLinearMap.snd ℝ W ℝ).hasFDerivAt.const_add c).prodMk
      ((ContinuousLinearMap.fst ℝ W ℝ).hasFDerivAt.const_add x₀)
  have hA₂ : HasFDerivAt (fun y : W × ℝ => (c, x₀ + y.1))
      ((0 : W × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ W ℝ)) z :=
    (hasFDerivAt_const c z).prodMk ((ContinuousLinearMap.fst ℝ W ℝ).hasFDerivAt.const_add x₀)
  have hF : HasFDerivAt (fun y : W × ℝ =>
      M (f (c + y.2, x₀ + y.1) - f (c, x₀ + y.1)) - y.2 • col)
      (M.comp ((fderiv ℝ f (c + z.2, x₀ + z.1)).comp
          ((ContinuousLinearMap.snd ℝ W ℝ).prod (ContinuousLinearMap.fst ℝ W ℝ)) -
        (fderiv ℝ f (c, x₀ + z.1)).comp
          ((0 : W × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ W ℝ))) -
        (ContinuousLinearMap.snd ℝ W ℝ).smulRight col) z :=
    (M.hasFDerivAt.comp z ((h₁.hasFDerivAt.comp z hA₁).sub (h₂.hasFDerivAt.comp z hA₂))).sub
      ((ContinuousLinearMap.snd ℝ W ℝ).smulRight col).hasFDerivAt
  have hn := hF.le_of_lip' hθ (by
    filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hz)] with y hy
    rw [show ∀ A B : F, A - y.2 • col - (B - z.2 • col) = A - B - (y.2 - z.2) • col from
      fun A B => by rw [sub_smul]; abel]
    exact hlip y hy z (mem_closedBall_zero_iff.2 hz.le))
  refine ⟨?_, fun v => ?_⟩
  · have := ContinuousLinearMap.le_of_opNorm_le _ hn (0, 1)
    simpa [Prod.norm_def, ← Prod.zero_eq_mk] using this
  · have := ContinuousLinearMap.le_of_opNorm_le _ hn (v, 0)
    simpa [Prod.norm_def, ← Prod.zero_eq_mk, map_sub] using this

/-- **The derivative at a nearby height.**  Where the divided change of the height is Lipschitz up
to a column, the derivative there has nearly this column in the height and is nearly the one at
the height of the division in the sections. -/
theorem norm_fderiv_band_le (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    {M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}
    {ξT : PuncturedSections d hC p} {col : Lp (Fin d → ℂ) p (puncturedMeasure C)} {θ ρ₀ : ℝ}
    (hθ : 0 ≤ θ)
    (hlip : ∀ z ∈ closedBall (0 : PuncturedSections d hC p × ℝ) ρ₀,
      ∀ z' ∈ closedBall (0 : PuncturedSections d hC p × ℝ) ρ₀,
      ‖M (heightMap a b w (c + z.2, ξT + z.1) - heightMap a b w (c, ξT + z.1)) -
        M (heightMap a b w (c + z'.2, ξT + z'.1) - heightMap a b w (c, ξT + z'.1)) -
        (z.2 - z'.2) • col‖ ≤ θ * ‖z - z'‖)
    {t δ : ℝ} {ξ : PuncturedSections d hC p} (hδ : δ < ρ₀) (ht : |t - c| ≤ δ)
    (hξ : ‖ξ - ξT‖ ≤ δ) (h₁ : (t, ξ) ∈ puncturedDomain U ρ) (h₂ : (c, ξ) ∈ puncturedDomain U ρ) :
    ‖M (fderiv ℝ (heightMap a b w) (t, ξ) (1, 0)) - col‖ ≤ θ ∧
    ∀ v, ‖M (fderiv ℝ (heightMap a b w) (t, ξ) (0, v) -
      fderiv ℝ (heightMap a b w) (c, ξ) (0, v))‖ ≤ θ * ‖v‖ := by
  obtain ⟨s, rfl⟩ : ∃ s, t = c + s := ⟨t - c, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, ξ = ξT + v := ⟨ξ - ξT, by abel⟩
  rw [add_sub_cancel_left] at ht hξ
  exact norm_fderiv_shift_le (z := (v, s)) _ M hθ hlip ((max_le hξ ht).trans_lt hδ)
    (differentiableAt_heightMap hp hp' hab h₁) (differentiableAt_heightMap hp hp' hab h₂)

/-- The evaluation of the glued normalisation of a piece without punctures. -/
theorem rep_shiftSections_res {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {k : Bool} {T : ℝ}
    (hN : IsLongNeck C T) (hk : C k = ∅) {p₀ : ℝ × ℝ} (hp₀ : p₀.1 ∈ Ioo (0 : ℝ) 1)
    (hT : 4 * (|p₀.2| + 1) ≤ T) (ζ : PuncturedSections d (hN.isSpaced hC) p) :
    rep (shiftSections (hC' := hC k) (hN.isShiftCut_res k) ζ) p₀ =
      rep ζ (p₀ + (0, glueShift T k)) := by
  set χ := fun t => partCut T k (t + glueShift T k)
  set O : Set (ℝ × ℝ) := {x | x ∈ interior strip ∧ |x.2| < |p₀.2| + 1}
  have hO : IsOpen O := isOpen_interior.inter (isOpen_lt (continuous_abs.comp continuous_snd)
    continuous_const)
  have hp : p₀ ∈ O := by
    refine ⟨?_, lt_add_one _⟩
    rw [strip, interior_prod_eq, interior_Icc, interior_univ]
    exact ⟨hp₀, mem_univ _⟩
  have hsub : O ⊆ puncturedStrip (C k) := fun x hx => by
    rw [puncturedStrip, hk]
    simpa using interior_subset hx.1
  have hχ : ∀ x ∈ O, χ x.2 = 1 := fun x hx => by
    have := cuts_eq_of_abs_le (j := k) (t := x.2 + glueShift T k) hN.four_le hT
      (by simpa using hx.2.le) k
    simpa [χ] using this.2.2.1
  have hmap : ∀ x ∈ O, x + (0, glueShift T k) ∈ puncturedStrip (gluePunctures C T) := fun x hx =>
    interior_strip_subset (by
      have := hx.1
      rw [strip, interior_prod_eq, interior_Icc, interior_univ] at this ⊢
      exact ⟨by simpa using this.1, mem_univ _⟩)
  have hae : rep (shiftSections (hC' := hC k) (hN.isShiftCut_res k) ζ) =ᵐ[puncturedMeasure (C k)]
      fun x => χ x.2 • rep ζ (moveTime (-glueShift T k) x) := rep_shiftSections_ae _ _
  refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (ℝ × ℝ))) ?_ hO
    ((continuousOn_rep _).mono hsub) (((continuousOn_rep ζ).comp (by fun_prop) hmap)) hp
  have hrestr : (volume : Measure (ℝ × ℝ)).restrict O ≪ puncturedMeasure (C k) :=
    (Measure.restrict_mono (μ := (volume : Measure (ℝ × ℝ)))
      (fun x hx => puncturedStrip_subset (hsub hx)) le_rfl).absolutelyContinuous.trans
      (restrict_strip_absolutelyContinuous (C k))
  filter_upwards [hrestr.ae_le hae, ae_restrict_mem hO.measurableSet] with x hx hxO
  rw [hx, hχ x hxO, one_smul]
  exact congrArg (rep ζ) (by simp [moveTime, Prod.ext_iff])

end FloerTheory.RectangleSigns

end
