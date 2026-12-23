/-
The height column of a piece whose coefficients are those of an equation with a band term.
-/
import Canon.Lemmas.FloerAnalysis.TR.StripCoeffBridge
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandPiece
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexZeros

/-!
# The column of a band piece

A piece with the coefficients of an equation with a band term at a parameter, divided by the speed
of the band, has as linearisation the divided derivative in the section.  So where the derivative
in parameter and section at its zero is bijective it is nondegenerate with the divided derivative
in the parameter as column, and the change in the parameter is differentiable with that column
(Ozsváth and Szabó, proof of Theorem 8.16).

## Main results

* `FloerTheory.RectangleSigns.deriv_eq_divided_fderiv`: the linearisation.
* `FloerTheory.RectangleSigns.exists_divided_column`: the column.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open FloerAnalysis FloerAnalysis.Punctured
open scoped Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Finset ℝ} {hC : IsSpaced C} {G : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set ℝ} {ρ R c : ℝ} {a : TR.LeadCoeff d ℝ}
  {b : TR.ZeroCoeff d ℝ} {w : ℝ → ℝ}
  {M : Lp (Fin d → ℂ) p (puncturedMeasure C) →L[ℝ] Lp (Fin d → ℂ) p (puncturedMeasure C)}

/-- The quasilinear map of divided coefficients is the divided equation with a band term. -/
theorem op_eq_divided_heightMap (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    (hc : c ∈ U) (hw : Continuous w) {Bw : ℝ} (hBw : ∀ s, |w s| ≤ Bw)
    (hne : ∀ s, 1 + c * w s ≠ 0)
    (hM : ∀ f, M f =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • f x)
    {Jt : GLUB.Jets (puncturedMeasure C) p (Fin d → ℂ) (PuncturedSections d hC p)}
    (hJt : IsStoredJets Jt) {K : GLUB.Coefficients (puncturedMeasure C) p (Fin d → ℂ)}
    (hKa : ∀ q e, K.a q e = (1 + c * w q.2)⁻¹ • a q (c, e))
    (hKb : ∀ q e, K.b q e = (1 + c * w q.2)⁻¹ • scaledZero C b q (c, e))
    {ξ : PuncturedSections d hC p} (hin : K.InBall Jt ξ) {r : ℝ} (hr : r < ρ)
    (hξ : ∀ x, ‖rep ξ x‖ ≤ r) :
    K.op Jt ξ = M (heightMap a b w (c, ξ)) := by
  have hmem : (c, ξ) ∈ puncturedDomain (d := d) (hC := hC) (p := p) U ρ := ⟨hc, r, hr, hξ⟩
  refine Lp.ext ((K.coeFn_op Jt hin).trans ?_)
  filter_upwards [hM (heightMap a b w (c, ξ)),
    Lp.coeFn_add (puncturedMap a b (c, ξ)) (c • FloerAnalysis.bandTerm w ξ),
    puncturedMap_ae hp hp' hab hmem, Lp.coeFn_smul c (FloerAnalysis.bandTerm w ξ),
    coeFn_bandTerm (hC := hC) (p := p) (d := d) hw hBw ξ, hJt ξ] with q e₂ e₃ e₄ e₅ e₆ hj
  rw [e₂, show heightMap a b w (c, ξ) =
    puncturedMap a b (c, ξ) + c • FloerAnalysis.bandTerm w ξ from rfl, e₃, Pi.add_apply, e₄, e₅,
    Pi.smul_apply, e₆]
  simp only [GLUB.Coefficients.opFun, GLUB.quasilinear, TR.jetExpr, hKa, hKb, hj.1, hj.2.1,
    hj.2.2, smul_apply]
  match_scalars <;> field_simp [hne]

variable (Q : PuncturedPiece (CR.realSubspace d) hC p G)

/-- **The linearisation** of the piece is the divided derivative in the section. -/
theorem deriv_eq_divided_fderiv (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    (hc : c ∈ U) (hw : Continuous w) {Bw : ℝ} (hBw : ∀ s, |w s| ≤ Bw)
    (hlow : ∀ s, 1 / 2 ≤ 1 + c * w s)
    (hM : ∀ f, M f =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • f x)
    (ha : ∀ q e, Q.coeff.a q e = (1 + c * w q.2)⁻¹ • a q (c, e))
    (hb : ∀ q e, Q.coeff.b q e = (1 + c * w q.2)⁻¹ • scaledZero C b q (c, e)) {r : ℝ}
    (hrad : Q.coeff.radius = r) (hr : r < ρ) (hsol : ∀ x, 2 * ‖rep Q.sol x‖ ≤ r)
    (η : PuncturedSections d hC p) :
    Q.coeff.deriv Q.jets Q.inBall η = M (fderiv ℝ (heightMap a b w) (c, Q.sol) (0, η)) := by
  have hr₀ : 0 < r := hrad ▸ Q.coeff.radius_pos
  have hne : ∀ s, 1 + c * w s ≠ 0 := fun s => by linarith [hlow s]
  have hmem : (c, Q.sol) ∈ puncturedDomain (d := d) (hC := hC) (p := p) U ρ :=
    ⟨hc, r, hr, fun x => by linarith [hsol x, norm_nonneg (rep Q.sol x)]⟩
  have hd : DifferentiableAt ℝ (puncturedMap a b) (c, Q.sol) :=
    ((contDiffOn_puncturedMap hp hp' hab).contDiffAt
      ((isOpen_puncturedDomain hp hp' hab.isOpen ρ).mem_nhds hmem)).differentiableAt (by simp)
  have hH : DifferentiableAt ℝ (heightMap (hC := hC) (p := p) a b w) (c, Q.sol) :=
    hd.add (differentiableAt_fst.smul
      ((FloerAnalysis.bandTerm (hC := hC) (p := p) (d := d) w).comp
        (ContinuousLinearMap.snd ℝ ℝ (PuncturedSections d hC p))).differentiableAt)
  have hop : HasFDerivAt (Q.coeff.op Q.jets) (Q.coeff.deriv Q.jets Q.inBall) Q.sol :=
    hasFDerivAt_op Q.jets Q.coeff Q.inBall (half_pos hr₀) <| by
      filter_upwards [Q.ae_norm_sol_le] with x hx
      rw [hrad] at hx ⊢
      linarith
  have hcomp := M.hasFDerivAt.comp Q.sol
    (hH.hasFDerivAt.comp Q.sol (hasFDerivAt_prodMk_right c Q.sol))
  obtain ⟨Kr, hKr, hKrle⟩ := exists_norm_rep_le (d := d) (hC := hC) hp hp'
  have heq : Q.coeff.op Q.jets =ᶠ[𝓝 Q.sol] fun ξ => M (heightMap a b w (c, ξ)) := by
    filter_upwards [closedBall_mem_nhds Q.sol
      (show 0 < r / 2 / (Kr + 1) by positivity)] with ξ hξ
    have hle : ∀ x, ‖rep ξ x‖ ≤ r := fun x => by
      have e := norm_add_le (rep Q.sol x) (rep (ξ - Q.sol) x)
      rw [← Pi.add_apply, ← map_add rep, add_sub_cancel] at e
      have h₁ : ‖rep (ξ - Q.sol) x‖ ≤ Kr * (r / 2 / (Kr + 1)) :=
        (hKrle _ x).trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hξ) hKr)
      have h₂ : Kr * (r / 2 / (Kr + 1)) ≤ r / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
        nlinarith
      linarith [hsol x]
    refine op_eq_divided_heightMap hp hp' hab hc hw hBw hne hM Q.isStoredJets ha hb ?_ hr hle
    filter_upwards [Q.isStoredJets ξ, rep_ae_eq ξ] with x hx hrep
    rw [mem_closedBall_zero_iff, hx.1, hrep, hrad]
    exact hle x
  exact DFunLike.congr_fun (hop.unique (hcomp.congr_of_eventuallyEq heq)) η

/-- **The column.**  The divided derivative in the parameter is a column of the piece, and the
change of the equation in the parameter is differentiable with that column. -/
theorem exists_divided_column [Subsingleton G] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b) (hc : c ∈ U) (hw : Continuous w) {Bw : ℝ}
    (hBw : ∀ s, |w s| ≤ Bw) (hlow : ∀ s, 1 / 2 ≤ 1 + c * w s)
    (hM : ∀ f, M f =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ • f x)
    (hMb : Function.Bijective M)
    (ha : ∀ q e, Q.coeff.a q e = (1 + c * w q.2)⁻¹ • a q (c, e))
    (hb : ∀ q e, Q.coeff.b q e = (1 + c * w q.2)⁻¹ • scaledZero C b q (c, e)) {r : ℝ}
    (hrad : Q.coeff.radius = r) (hr : r < ρ) (hsol : ∀ x, 2 * ‖rep Q.sol x‖ ≤ r)
    (hbij : Function.Bijective (fderiv ℝ (heightMap a b w) (c, Q.sol))) :
    Q.IsNondegenerateWith (M (fderiv ℝ (heightMap a b w) (c, Q.sol) (1, 0))) ∧
      ∃ K ≥ (0 : ℝ), ∃ δ > 0, δ ≤ r / 2 ∧ closedBall c δ ⊆ U ∧
      ∃ F : PuncturedSections d hC p × ℝ → Lp (Fin d → ℂ) p (puncturedMeasure C),
        F 0 = 0 ∧
        HasStrictFDerivAt F ((ContinuousLinearMap.snd ℝ (PuncturedSections d hC p) ℝ).smulRight
          (M (fderiv ℝ (heightMap a b w) (c, Q.sol) (1, 0)))) 0 ∧
        ∀ z, |z.2| ≤ δ → (∀ x, ‖rep z.1 x‖ ≤ δ) →
          ‖F z‖ ≤ K * |z.2| * (1 + ‖z.1‖) ∧
          F z =ᵐ[puncturedMeasure C] fun x => (1 + c * w x.2)⁻¹ •
            bandChange C a b w c z.2 x
              (((Q.sol + z.1 : PuncturedSections d hC p) :
                Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  have := completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  refine ⟨?_, exists_band_term hp hp' hab hc (hrad ▸ Q.coeff.radius_pos) hr hw hBw hsol hM⟩
  obtain ⟨e, he⟩ := exists_equiv_of_bijective (M.comp (fderiv ℝ (heightMap a b w) (c, Q.sol)))
    (hMb.comp hbij) (Q.coeff.deriv Q.jets Q.inBall)
    (fun η => deriv_eq_divided_fderiv Q hp hp' hab hc hw hBw hlow hM ha hb hrad hr hsol η)
  let u : (Fin 0 → ℝ) ≃L[ℝ] G := ContinuousLinearEquiv.equivOfInverse 0 0
    (fun _ => Subsingleton.elim _ _) fun _ => Subsingleton.elim _ _
  refine ⟨e.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr u), fun z => ?_⟩
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  simp only [ContinuousLinearEquiv.trans_apply, he]
  rfl

end FloerTheory.RectangleSigns

end
