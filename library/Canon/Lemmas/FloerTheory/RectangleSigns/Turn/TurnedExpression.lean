/-
The expression of the equation at a turned and changed jet.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Fields
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationRegular

/-!
# The expression at a turned and changed jet

Under a holomorphic change of the base a chart family has the coefficient of the derivative of the
family at the moved point and as term of order zero that one times `α - β A`, for the derivative
`α + i β` of the change.  So the stored expression of the equation at a moved and changed jet is
the derivative along the fibre of the change times the factor of the change times the expression at
the moved point.

## Main results

* `FloerTheory.RectangleSigns.chartA_comp_holoMap`: the coefficients.
* `FloerTheory.RectangleSigns.jetExpr_turned`: the expression.
-/

open Set Filter Metric ContinuousLinearMap HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)}

/-- **The coefficients of a chart family under a holomorphic change of the base.** -/
theorem chartA_comp_holoMap {g : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ} {v : Fin d → ℂ} {κ : ℂ}
    (hg : HasFDerivAt g (planeMul κ) x)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ (g x, v))
    (hf : (GLUB.fibreDeriv Φ (g x, v)).IsInvertible)
    {J : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    (hJ : ∀ q w, J q (J q w) = -w) :
    GLUB.chartA (fun q => Φ (g q.1, q.2)) (fun _ => J) (x, v) =
        GLUB.chartA Φ (fun _ => J) (g x, v) ∧
      GLUB.chartB (fun q => Φ (g q.1, q.2)) (fun _ => J) (x, v) =
        conjAction (GLUB.chartA Φ (fun _ => J) (g x, v)) κ
          (GLUB.chartB Φ (fun _ => J) (g x, v)) := by
  have hι : HasFDerivAt (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2))
      (((planeMul κ).comp (fst ℝ (ℝ × ℝ) (Fin d → ℂ))).prod (snd ℝ (ℝ × ℝ) (Fin d → ℂ))) (x, v) :=
    (hg.comp (x, v) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have h := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
    (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) (x, v) hΦ
    hι.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hι.fderiv] at h
  set Φt := fun q : (ℝ × ℝ) × (Fin d → ℂ) => Φ (g q.1, q.2) with hΦt
  have key : ∀ w : (ℝ × ℝ) × (Fin d → ℂ), GLUB.flatDeriv Φt (x, v) w =
      GLUB.flatDeriv Φ (g x, v) (planeMul κ w.1, w.2) := fun w => ContinuousLinearMap.ext_iff.1 h w
  have hF : GLUB.fibreDeriv Φt (x, v) = GLUB.fibreDeriv Φ (g x, v) :=
    ContinuousLinearMap.ext fun w => (key (0, w)).trans
      (by simp [GLUB.fibreDeriv, Prod.mk_zero_zero])
  have hB : ∀ w, GLUB.baseDeriv Φt (x, v) w = GLUB.baseDeriv Φ (g x, v) (planeMul κ w) :=
    fun w => key (w, 0)
  set B := GLUB.baseDeriv Φ (g x, v)
  set L := GLUB.flatPath (fun _ => J) (g x).1 (Φ (g x, v)) with hL
  have hsq : ∀ w, L (L w) = -w := hJ _
  have hsplit : ∀ r s : ℝ, B (r, s) = r • B (1, 0) + s • B (0, 1) := fun r s => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  refine ⟨by rw [GLUB.chartA, GLUB.chartA, hF]; rfl, ?_⟩
  simp only [GLUB.chartA, GLUB.chartB, hF, hB, planeMul_apply]
  show (GLUB.fibreDeriv Φ (g x, v)).inverse (B _ + L (B _)) = _
  rw [hsplit, hsplit (0 * κ.re - 1 * κ.im)]
  simp only [conjAction_apply, ContinuousLinearMap.comp_apply, ← hL]
  rw [hf.self_apply_inverse]
  simp only [map_add, map_smul, hsq, map_neg]
  module

variable {P : Type} {a a' : TR.LeadCoeff d P} {b b' : TR.ZeroCoeff d P} {c : P}
  {C C' : Finset ℝ} {T T' : ℂ → ℂ} {g : ℝ × ℝ → ℝ × ℝ} {x : ℝ × ℝ}
  {J : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}

/-- **The stored expression at a moved and changed jet.** -/
theorem jetExpr_turned (hf : GLUA.IsChartFamily Φ Ψ V W) (hf' : GLUA.IsChartFamily Φ' Ψ' V' W')
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O) (hgx : g x = holoMap T x)
    (hgd : HasFDerivAt g (planeMul (T' (Complex.equivRealProdCLM.symm x))) x)
    (hJ : ∀ q w, J q (J q w) = -w)
    (ha : ∀ v, a (holoMap T x) (c, v) = GLUB.chartA Φ (fun _ => J) (holoMap T x, v) ∧
      b (holoMap T x) (c, v) = GLUB.chartB Φ (fun _ => J) (holoMap T x, v))
    (ha' : ∀ v, a' x (c, v) = GLUB.chartA Φ' (fun _ => J) (x, v) ∧
      b' x (c, v) = GLUB.chartB Φ' (fun _ => J) (x, v))
    {z : TR.Jet d}
    (hm : (x, z.1) ∈ GLUA.transitionDomain (fun q => Φ (g q.1, q.2))
      (Prod.fst ⁻¹' O ∩ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (g q.1, q.2)) ⁻¹' V) W') :
    TR.jetExpr a' (Punctured.scaledZero C b') x
        (c, Punctured.scaleJet (Punctured.scale C x)
          (GLUA.transitionJet (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') x
            (Punctured.scaleJet (Punctured.scale C x)⁻¹
              (jetPull 1 0 (changeFactor C C' T T' x) z)))) =
      ((Punctured.fibreField (GLUA.transition (fun q => Φ (g q.1, q.2)) Ψ') (x, z.1)).comp
        (conjAction (a (holoMap T x) (c, z.1)) (changeFactor C C' T T' x)))
        (TR.jetExpr a (Punctured.scaledZero C' b) (holoMap T x) (c, z)) := by
  set Φt := fun q : (ℝ × ℝ) × (Fin d → ℂ) => Φ (g q.1, q.2)
  set τ := GLUA.transition Φt Ψ'
  set σ := Punctured.scale C x
  set κ := changeFactor C C' T T' x with hκ
  set A := a (holoMap T x) (c, z.1)
  set u := Punctured.scaleJet σ⁻¹ (jetPull 1 0 κ z) with hu
  have hu1 : u.1 = z.1 := by simp [u, Punctured.scaleJet_apply]
  have hσ : σ ≠ 0 := (Punctured.scale_spec C x).1.ne'
  have hm' : (g x, z.1) ∈ V := hm.1.2
  obtain ⟨eA, eB⟩ := chartA_comp_holoMap (Φ := Φ) (v := z.1) hgd
    ((hf.contMDiffOn.contMDiffAt (hf.isOpen_source.mem_nhds hm')).mdifferentiableAt (by simp))
    (hf.isInvertible _ hm') hJ
  have t := GLUA.chart_expression_transition (hf.comp_base hO hg) hf' (fun _ => J) hm u.2.1 u.2.2
  rw [show σ = Punctured.scale C x from rfl, Punctured.jetExpr_scaleJet]
  simp only [TR.jetExpr, GLUA.transitionJet, hu1, (ha' _).1, (ha' _).2]
  rw [show fderiv ℝ τ (x, z.1) ((1, 0), u.2.1) +
      GLUB.chartA Φ' (fun _ => J) (x, τ (x, z.1)) (fderiv ℝ τ (x, z.1) ((0, 1), u.2.2)) +
      GLUB.chartB Φ' (fun _ => J) (x, τ (x, z.1)) = _ from t, eA, eB, hgx, ← (ha _).1, ← (ha _).2]
  show σ • Punctured.fibreField τ (x, z.1) _ = _
  rw [ContinuousLinearMap.comp_apply, ← map_smul]
  refine congrArg _ ?_
  have hσ' : Punctured.unscale C' (holoMap T x) * Punctured.scale C' (holoMap T x) = 1 :=
    (mul_comm _ _).trans (Punctured.scale_spec C' _).2.2
  have hsq : ∀ w, A (A w) = -w := fun w => by
    simp only [A, (ha _).1, GLUB.chartA, ContinuousLinearMap.comp_apply]
    rw [(hf.isInvertible (holoMap T x, z.1) (hgx ▸ hm')).self_apply_inverse]
    show _ = -w
    erw [hJ]
    exact (map_neg (GLUB.fibreDeriv Φ (holoMap T x, z.1)).inverse
      (GLUB.fibreDeriv Φ (holoMap T x, z.1) w)).trans
      (congrArg Neg.neg ((hf.isInvertible (holoMap T x, z.1) (hgx ▸ hm')).inverse_apply_self w))
  have hterm : σ • conjAction A (T' (Complex.equivRealProdCLM.symm x))
        (b (holoMap T x) (c, z.1)) =
      conjAction A κ (Punctured.scaledZero C' b (holoMap T x) (c, z.1)) := by
    simp only [Punctured.scaledZero, hκ, changeFactor, conjAction_apply, map_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      zero_add]
    match_scalars
    · linear_combination (-σ * (T' (Complex.equivRealProdCLM.symm x)).re) * hσ'
    · linear_combination (σ * (T' (Complex.equivRealProdCLM.symm x)).im) * hσ'
  show σ • (u.2.1 + A u.2.2 + conjAction A _ _) = conjAction A κ (z.2.1 + A z.2.2 + _)
  simp only [smul_add]
  rw [← map_smul A, hterm]
  simp only [u, jetPull_apply, Punctured.scaleJet_apply, one_mul, one_smul, zero_apply, zero_smul,
    add_zero, smul_inv_smul₀ hσ]
  exact Punctured.quasilinear_turn hsq κ _ _ _

end FloerTheory.RectangleSigns

end
