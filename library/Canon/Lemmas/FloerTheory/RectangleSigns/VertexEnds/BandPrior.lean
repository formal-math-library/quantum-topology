/-
Zeros of the glued band equation with small values are near the spliced section in norm.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.GluedNear
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexZeros

/-!
# An a priori bound of small band zeros

The glued linearisation with the height column and the normalisations has an inverse bounded in
the neck, so at a fixed height it is bounded below by the equation and the normalisations.  At a
height near that of the rectangle the band term is at most the change of height times the norm, so
an increment with small values that gives a zero has small norm, whatever its normalisations are
(Ozsváth and Szabó, proof of Theorem 8.16).

## Main results

* `FloerTheory.RectangleSigns.exists_band_defect_le`: the glued equation at a band zero.
* `FloerTheory.RectangleSigns.exists_norm_band_zero_le`: small band zeros are near in norm.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (Jets Coefficients)
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A point where an equation is small against the norm is bounded by the defect, that smallness
and the constraint, where the linearisation with one column more has a bounded inverse. -/
theorem norm_le_of_near_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (J : Jets μ p V W) (c : Coefficients μ p V) {ξ ζ : W} (F : W →L[ℝ] K) {col : Lp V p μ}
    {C A M L ν Kν : ℝ} (hν : 0 ≤ ν) (hC : c.bound ≤ C) (hA : ‖J.dt ξ‖ ≤ A)
    (hL : ‖J.dt‖ ≤ L ∧ ‖J.val‖ ≤ L ∧ J.supConst ≤ L) (hξ : c.InBall J ξ)
    (hζ : c.InBall J (ξ + ζ)) (hζν : ∀ᵐ a ∂μ, ‖J.val ζ a‖ ≤ ν)
    (e : (W × ℝ) ≃L[ℝ] Lp V p μ × K) (he : ∀ z, e z = (c.deriv J hξ z.1 + z.2 • col, F z.1))
    (hM : ‖(e.symm : Lp V p μ × K →L[ℝ] W × ℝ)‖ ≤ M)
    (hz : ‖c.op J (ξ + ζ)‖ ≤ Kν * (1 + ‖ζ‖))
    (hsmall : M * (C * (ν * L + ν * (L * A + L)) + Kν) ≤ 1 / 2) :
    ‖ζ‖ ≤ 2 * M * (‖c.op J ξ‖ + Kν + ‖F ζ‖) := by
  obtain ⟨hL₁, hL₂, hL₃⟩ := hL
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans hM
  have hC₀ : 0 ≤ C := c.bound_nonneg.trans hC
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hS₀ := J.supConst_nonneg
  have hL₀ : 0 ≤ L := hS₀.trans hL₃
  set Q := C * (ν * L + ν * (L * A + L))
  have hQ : ‖c.op J (ξ + ζ) - c.op J ξ - c.deriv J hξ ζ‖ ≤ Q * ‖ζ‖ := by
    refine (c.norm_op_add_sub_deriv_le J hν hξ hζ hζν).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg ζ))
    have hν' : 0 ≤ ν * ‖J.dt‖ + ν * (J.supConst * ‖J.dt ξ‖ + ‖J.val‖) := by positivity
    exact mul_le_mul hC (add_le_add (mul_le_mul_of_nonneg_left hL₁ hν)
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hL₃ hA (norm_nonneg _) hL₀) hL₂) hν))
      hν' hC₀
  have hd : ‖c.deriv J hξ ζ‖ ≤ Q * ‖ζ‖ + ‖c.op J ξ‖ + Kν * (1 + ‖ζ‖) := by
    have hrew : c.deriv J hξ ζ =
        -(c.op J (ξ + ζ) - c.op J ξ - c.deriv J hξ ζ) + -c.op J ξ + c.op J (ξ + ζ) := by
      abel
    rw [hrew]
    refine norm_add₃_le.trans (add_le_add_three ?_ ?_ ?_)
    · rwa [norm_neg]
    · rw [norm_neg]
    · exact hz
  have hb := ContinuousLinearMap.le_of_opNorm_le _ hM (e (ζ, 0))
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at hb
  rw [he, zero_smul, add_zero, Prod.norm_mk, Prod.norm_mk, norm_zero,
    max_eq_left (norm_nonneg ζ)] at hb
  have h₁ : ‖ζ‖ ≤ M * (‖c.deriv J hξ ζ‖ + ‖F ζ‖) := hb.trans
    (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)) hM₀)
  have h₂ := mul_le_mul_of_nonneg_left hd hM₀
  have h₃ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg ζ)
  linarith

/-- A size that makes a bound small and keeps the absorption. -/
theorem exists_prior_size {M a b r δ : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r)
    (hδ : 0 < δ) :
    ∃ m > 0, m ≤ r ∧ M * a * m ≤ 1 / 2 ∧ 2 * M * b * m ≤ δ / 2 := by
  have h₁ : 0 < 2 * (M * a) + 1 := by positivity
  have h₂ : 0 < 4 * (M * b) + 1 := by positivity
  set m := min r (min (1 / (2 * (M * a) + 1)) (δ / (4 * (M * b) + 1)))
  have hm : 0 < m := by positivity
  have e₁ : m * (2 * (M * a) + 1) ≤ 1 :=
    (le_div_iff₀ h₁).1 ((min_le_right _ _).trans (min_le_left _ _))
  have e₂ : m * (4 * (M * b) + 1) ≤ δ :=
    (le_div_iff₀ h₂).1 ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨m, hm, min_le_left _ _, by linarith, by linarith⟩

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X} {j : Bool}
  {h c₀ : ℝ} {x y z v w : X}
  {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)}
  {ρ R R₁ R₂ r : ℝ}
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)}
  {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  [∀ k, CompleteSpace (G k)] {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  {Jc₁ Jc₂ : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {η₁ η₂ M₁ M₂ L₁ L₂ : ℝ} {σ₁ σ₂ : ℝ → ℝ}
  {U₁ U₂ : Set ℝ}

omit [∀ k, CompleteSpace (G k)] in
/-- **The glued equation at a band zero.**  In glued coefficients at the height of the rectangle
a small zero at a nearby height leaves at most the change of height times the norm. -/
theorem exists_band_defect_le
    (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hC₀ : C (!j) = ∅) (hCj : C j = {0, h}) (hr : r < ρ)
    (hrad : ∀ k, (P k).coeff.radius = r) (hc : |c₀| < bandRadius h)
    (habT : ∀ᶠ T in atTop, ∃ R', IsPuncturedCoeff (C j) (Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J))
    (h₁ : HasEndPath j J h c₀ Jc₁ η₁ M₁ L₁ σ₁)
    (h₂ : HasEndPath (!j) J h c₀ Jc₂ η₂ M₂ L₂ σ₂)
    (hpar : TR.IsStripCoeff U₁ ρ R₂ (TR.chartLead (Φ !j) Jc₁) (TR.chartZero (Φ !j) Jc₁))
    (hU₁ : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₁) (hU₂ : IsOpen U₂)
    (hU₂' : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₂)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin d → ℂ)) => PathCoefficients.coefficients (Jc₂ b.1) x₀ b.2)
      (U₂ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    {col : Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    {Kb δ₀ : ℝ} (hKb : 0 ≤ Kb) (hδ₀ : 0 < δ₀) (hδ₀r : δ₀ ≤ r / 2)
    (hδ₀U : closedBall c₀ δ₀ ⊆ Ioo (-bandRadius h) (bandRadius h))
    {F₀ : PuncturedSections d (hC j) p × ℝ → Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hF₀ : HasStrictFDerivAt F₀
      ((ContinuousLinearMap.snd ℝ (PuncturedSections d (hC j) p) ℝ).smulRight col) 0)
    (hF₀v : ∀ z, |z.2| ≤ δ₀ → (∀ q, ‖rep z.1 q‖ ≤ δ₀) →
      ‖F₀ z‖ ≤ Kb * |z.2| * (1 + ‖z.1‖) ∧
      F₀ z =ᵐ[puncturedMeasure (C j)] fun q => (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ •
        bandChange (C j) (heightLead h (Φ j) J) (heightZero h (Φ j) J) (deriv (rectangleBandWeight h)) c₀
          z.2 q ((((P j).sol + z.1 : PuncturedSections d (hC j) p) :
            Lp (TR.Jet d) p (puncturedMeasure (C j))) q))
    :
    ∃ Kg ≥ (0 : ℝ), ∃ δ₁ > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck C T)
      (Jt : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
        (PuncturedSections d (hN.isSpaced hC) p))
      (c : Coefficients (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)), IsStoredJets Jt →
      (∀ q e, c.a q e = (1 + c₀ * deriv (rectangleBandWeight h) (moveTime (glueShift T j) q).2)⁻¹ •
        heightLead h (glueVertex j T Φ) J (moveTime (glueShift T j) q) (c₀, e)) →
      (∀ q e, c.b q e = (1 + c₀ * deriv (rectangleBandWeight h) (moveTime (glueShift T j) q).2)⁻¹ •
        scaledZero (C j) (heightZero h (glueVertex j T Φ) J) (moveTime (glueShift T j) q) (c₀, e)) →
      ∀ (t : ℝ) (ζ : PuncturedSections d (hN.isSpaced hC) p),
        c.InBall Jt (gluedSection P hN + ζ) → |t - c₀| ≤ δ₁ → (∀ q, ‖rep ζ q‖ ≤ δ₁) →
        rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          ((0, t), frameSections hC hC₀ hN (gluedSection P hN + ζ)) = 0 →
        ‖c.op Jt (gluedSection P hN + ζ)‖ ≤ Kg * |t - c₀| * (1 + ‖ζ‖) := by
  have hh := H.rectangle.height_pos
  have hr0 : 0 < r := hrad j ▸ (P j).coeff.radius_pos
  let wf := deriv (rectangleBandWeight h)
  have hw : Continuous wf := contDiff_bandWeight.continuous_deriv (by simp)
  obtain ⟨Bw, -, hBw⟩ := exists_bound_deriv_bandWeight hh
  have hcU : c₀ ∈ Ioo (-bandRadius h) (bandRadius h) := ⟨(abs_lt.1 hc).1, (abs_lt.1 hc).2⟩
  have hlow : ∀ s, 1 / 2 ≤ 1 + c₀ * wf s := fun s => half_le_bandSpeed hh hc s
  have hne : ∀ s, 1 + c₀ * wf s ≠ 0 := fun s => by linarith [hlow s]
  obtain ⟨M₀, hM₀, hM₀0⟩ := exists_speedDivision (d := d) (p := p) (C := C j) hw hlow
  obtain ⟨Bn, hBn, E₁, hE₁, hnear⟩ := H.exists_isBandNear (p := p) hCj h₁ h₂ hpar hU₁ hU₂ hU₂' hsm
    hr0 hr
  obtain ⟨Kf, hKf, hfr⟩ := exists_norm_frameSections_le (d := d) (p := p) (hC := hC) hC₀
  obtain ⟨cN, hcN, hcNb⟩ := exists_glue_norm_le p (CR.realSubspace d) hC
  obtain ⟨Ks, hKs, hKsd⟩ : ∃ Ks ≥ (0 : ℝ),
      (3 + 0 + 18 * ((C j).card : ℝ)) * (1 + 9 * (C j).card) = Ks :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K', hK', hKfK'⟩ : ∃ K' ≥ (1 : ℝ), Kf ≤ K' := ⟨_, le_max_right Kf 1, le_max_left _ _⟩
  have hK'0 : 0 < K' := one_pos.trans_le hK'
  let E := max E₁ (K' * (cN * (‖(P false).sol‖ + ‖(P true).sol‖)))
  let δ₁ := min δ₀ (min η₁ η₂)
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ (lt_min h₁.radius_pos h₂.radius_pos)
  obtain ⟨Kt, hKt, hterm⟩ := exists_band_term_near (C := C j) (hC := hC j) (c := c₀)
    (a₀ := heightLead h (Φ j) J) (b₀ := heightZero h (Φ j) J) hp hp' hr hδ₁ hw hBw hM₀
    (ξ₀ := (P j).sol) ((min_le_left _ _).trans hδ₀r) hKb hF₀
    (fun z ht hz => hF₀v z (ht.trans (min_le_left _ _)) fun q => (hz q).trans (min_le_left _ _))
    (B := Bn) (E := E) hBn (hE₁.trans (le_max_left _ _))
  obtain ⟨ε₁, hε₁, ρ₁, -, hterm⟩ := hterm 1 one_pos
  -- the band
  obtain ⟨Rb, hRbN, hRbh, hRb0⟩ := ((hnear ε₁ hε₁).and
    ((eventually_ge_atTop (3 * h)).and (eventually_ge_atTop (0 : ℝ)))).exists
  obtain ⟨Mc, hMc⟩ := exists_timeMultiplier (d := d) (p := p) (C := C j) (m := bandCut Rb)
    (continuous_bandCut Rb) (B := 1) fun s =>
      abs_le.2 ⟨by linarith [(bandCut_mem_Icc Rb s).1], (bandCut_mem_Icc Rb s).2⟩
  refine ⟨Ks * Kt * K', mul_nonneg (mul_nonneg hKs hKt) hK'0.le, δ₁, hδ₁, ?_⟩
  filter_upwards [hRbN, habT, eventually_gt_atTop (Rb + 3), eventually_ge_atTop (1 : ℝ)]
    with T ⟨gJ, g, hgJ, hg0, hgle, hbn⟩ ⟨R', habG⟩ hTRb hT1 hN Jt c hst hca hcb t ζ hin' ht hζm
      hzero
  have hg : gluePunctures C T = (C j).image (· + glueShift T j) := gluePunctures_eq_image hC₀
  have hbase : ∀ q, ‖rep (gluedSection P hN) q‖ ≤ r / 2 :=
    norm_rep_le_of_ae_norm_le _ (half_pos hr0).le (by
      filter_upwards [ae_norm_val_gluedSection_le P hN hrad hst, hst (gluedSection P hN)]
        with q h₁ h₂
      rwa [← h₂.1])
  let fr := frameSections (d := d) (p := p) hC hC₀ hN
  let ξT := fr (gluedSection P hN)
  let Sh : Lp (Fin d → ℂ) p (puncturedMeasure (C j)) →L[ℝ]
      Lp (Fin d → ℂ) p (puncturedMeasure (gluePunctures C T)) :=
    shiftValue (isShiftCut_translate hg)
  have hShn : ‖Sh‖ ≤ Ks :=
    (norm_shiftValue_translate_le (hC j) (hN.isSpaced hC) hg).trans_eq hKsd
  have hA' : ∀ ζ, ‖fr ζ‖ ≤ K' * ‖ζ‖ := fun ζ =>
    (hfr T hN ζ).1.trans (mul_le_mul_of_nonneg_right hKfK' (norm_nonneg _))
  have hξT : ∀ q, 2 * ‖rep ξT q‖ ≤ r := fun q => by
    rw [rep_frameSections]
    linarith [hbase (q + (0, glueShift T j))]
  have hξTE : ‖ξT‖ ≤ E := by
    refine ((hfr T hN _).1.trans ?_).trans (le_max_right _ _)
    refine mul_le_mul hKfK' ?_ (norm_nonneg _) hK'0.le
    rw [gluedSection, Fintype.sum_bool, mul_add, add_comm]
    exact norm_add_le_of_le (ContinuousLinearMap.le_of_opNorm_le _ (hcNb T hT1 hN false).2.2.1 _)
      (ContinuousLinearMap.le_of_opNorm_le _ (hcNb T hT1 hN true).2.2.1 _)
  obtain ⟨-, hbound⟩ := hterm Rb R' (Ioo (-bandRadius h) (bandRadius h))
    (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J) habG
    ((closedBall_subset_closedBall (min_le_left _ _)).trans hδ₀U)
    (fun s hs => deriv_bandWeight_eq_zero hh (by
      rcases lt_abs.1 hs with hs | hs
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)))
    gJ (hgJ.trans (le_max_left _ _)) g hg0 hgle
    (hbn δ₁ ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)))
    ξT hξT hξTE (ae_frameSections_gluedSection_eq_sol P hC₀ hN (by linarith)) (Mc col) (hMc col)
  let F := Sh (M₀ (heightMap (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J) wf
      (c₀ + (t - c₀), ξT + fr ζ) -
    heightMap (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J) wf
      (c₀, ξT + fr ζ)))
  have hζfr : ∀ q, ‖rep (fr ζ) q‖ ≤ δ₁ := fun q => by
    rw [rep_frameSections]
    exact hζm _
  have hsum : ∀ q, ‖rep (gluedSection P hN + ζ) q‖ ≤ r := fun q => by
    rw [map_add, Pi.add_apply]
    linarith [norm_add_le (rep (gluedSection P hN) q) (rep ζ q), hbase q, hζm q,
      (min_le_left δ₀ (min η₁ η₂)).trans hδ₀r]
  have hop : c.op Jt (gluedSection P hN + ζ) = Sh (M₀ (heightMap
      (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J) wf
      (c₀, fr (gluedSection P hN + ζ)))) :=
    op_eq_shiftValue_heightMap hg hp hp' habG hcU hw hBw hne hM₀ hst hca hcb hin' hr
      (fun q => (congrArg norm (rep_frameSections hC₀ hN _ q)).trans_le (hsum _))
  have hz : c.op Jt (gluedSection P hN + ζ) + F = 0 := by
    have hadd : fr (gluedSection P hN + ζ) = ξT + fr ζ := map_add fr _ _
    rw [hop, hadd]
    refine (eq_zero_iff_map_add_sub (fun f => eq_zero_of_shiftValue_translate hg) hM₀0 _ _).1 ?_
    rw [rectangleEquation_eq_heightMap, hadd] at hzero
    rwa [add_sub_cancel]
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
  exact norm_comp_le_column hK' hKt hShn hA' (hbound (fr ζ, t - c₀) ht hζfr)

/-- **Small band zeros are near the spliced section in norm.**  The hypotheses are those of the
glued band zeros and normalisations bounded by the values. -/
theorem exists_norm_band_zero_le
    (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hC₀ : C (!j) = ∅) (hCj : C j = {0, h}) (hr : r < ρ)
    (hrad : ∀ k, (P k).coeff.radius = r) (hc : |c₀| < bandRadius h)
    (hab : IsPuncturedCoeff (C j) (Ioo (-bandRadius h) (bandRadius h)) ρ R₁
      (heightLead h (Φ j) J) (heightZero h (Φ j) J))
    (habT : ∀ᶠ T in atTop, ∃ R', IsPuncturedCoeff (C j) (Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J))
    (h₁ : HasEndPath j J h c₀ Jc₁ η₁ M₁ L₁ σ₁)
    (h₂ : HasEndPath (!j) J h c₀ Jc₂ η₂ M₂ L₂ σ₂)
    (hpar : TR.IsStripCoeff U₁ ρ R₂ (TR.chartLead (Φ !j) Jc₁) (TR.chartZero (Φ !j) Jc₁))
    (hU₁ : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₁) (hU₂ : IsOpen U₂)
    (hU₂' : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₂)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin d → ℂ)) => PathCoefficients.coefficients (Jc₂ b.1) x₀ b.2)
      (U₂ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, Jc₁ 0 s = K s)
    (ha₁ : ∀ q e, (P j).coeff.a q e =
      (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ • heightLead h (Φ j) J q (c₀, e))
    (hb₁ : ∀ q e, (P j).coeff.b q e = (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ •
      scaledZero (C j) (heightZero h (Φ j) J) q (c₀, e))
    (ha₂ : ∀ q e, (P !j).coeff.a q e =
      TR.chartLead (Φ !j) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
    (hb₂ : ∀ q e, (P !j).coeff.b q e =
      scaledZero (C !j) (TR.chartZero (Φ !j) fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, e))
    {col : Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hreg₁ : (P j).IsNondegenerateWith col) (hreg₂ : (P !j).IsNondegenerate)
    {Kb δ₀ : ℝ} (hKb : 0 ≤ Kb) (hδ₀ : 0 < δ₀) (hδ₀r : δ₀ ≤ r / 2)
    (hδ₀U : closedBall c₀ δ₀ ⊆ Ioo (-bandRadius h) (bandRadius h))
    {F₀ : PuncturedSections d (hC j) p × ℝ → Lp (Fin d → ℂ) p (puncturedMeasure (C j))}
    (hF₀ : HasStrictFDerivAt F₀
      ((ContinuousLinearMap.snd ℝ (PuncturedSections d (hC j) p) ℝ).smulRight col) 0)
    (hF₀v : ∀ z, |z.2| ≤ δ₀ → (∀ q, ‖rep z.1 q‖ ≤ δ₀) →
      ‖F₀ z‖ ≤ Kb * |z.2| * (1 + ‖z.1‖) ∧
      F₀ z =ᵐ[puncturedMeasure (C j)] fun q => (1 + c₀ * deriv (rectangleBandWeight h) q.2)⁻¹ •
        bandChange (C j) (heightLead h (Φ j) J) (heightZero h (Φ j) J) (deriv (rectangleBandWeight h)) c₀
          z.2 q ((((P j).sol + z.1 : PuncturedSections d (hC j) p) :
            Lp (TR.Jet d) p (puncturedMeasure (C j))) q))
    (hfun : ∀ k, ∃ L, 0 ≤ L ∧ ∀ ξ : PuncturedSections d (hC k) p, ∀ m : ℝ,
      (∀ q, ‖rep ξ q‖ ≤ m) → ‖(P k).functional ξ‖ ≤ L * m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck C T) (t : ℝ)
      (ζ : PuncturedSections d (hN.isSpaced hC) p), |t - c₀| ≤ m →
      rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, t), frameSections hC hC₀ hN (gluedSection P hN + ζ)) = 0 →
      (∀ q, ‖rep ζ q‖ ≤ m) → ‖ζ‖ ≤ δ := by
  have hh := H.rectangle.height_pos
  have hr0 : 0 < r := hrad j ▸ (P j).coeff.radius_pos
  let wf := deriv (rectangleBandWeight h)
  have hw : Continuous wf := contDiff_bandWeight.continuous_deriv (by simp)
  obtain ⟨Bw, -, hBw⟩ := exists_bound_deriv_bandWeight hh
  have hcU : c₀ ∈ Ioo (-bandRadius h) (bandRadius h) := ⟨(abs_lt.1 hc).1, (abs_lt.1 hc).2⟩
  have hlow : ∀ s, 1 / 2 ≤ 1 + c₀ * wf s := fun s => half_le_bandSpeed hh hc s
  have hne : ∀ s, 1 + c₀ * wf s ≠ 0 := fun s => by linarith [hlow s]
  obtain ⟨M₀, hM₀, hM₀0⟩ := exists_speedDivision (d := d) (p := p) (C := C j) hw hlow
  have hclosed := isClosed_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional
  -- the pieces, their coefficients and the constants of the gluing
  let R₀ := max (max (R + 1) R₁) (max R₂ 0)
  have hP := H.isJoinedPieces hp hp' (R₀ := R₀)
    ((lt_add_one R).trans_le ((le_max_left _ _).trans (le_max_left _ _)))
    ((le_max_right _ _).trans (le_max_left _ _)) hrad hab hcU hb₁ hb₂
  obtain ⟨B, hB⟩ := H.eventually_glued_coefficients (R₀ := R₀) (le_max_right _ _) hC₀ hCj hrad hr
    h₁ hpar hU₁ hK ha₁ hb₁ ha₂ hb₂
  obtain ⟨S₀, hS₀, hS⟩ := exists_sup_bound_glued (fun k => (P k).jets)
    (fun k => (P k).isStoredJets)
  obtain ⟨Mi, hMi, η, hη, δi, hδi, hinv⟩ :=
    exists_inverse_glued_column P col hp' hclosed hP hreg₁ hreg₂ B S₀
  obtain ⟨Kd, hKd, hdef⟩ := exists_norm_op_gluedSection_le P hp' hP (B := B)
  obtain ⟨cA, hcA, hdt⟩ := exists_norm_dt_le p (CR.realSubspace d) hC (G := G)
  obtain ⟨Kg, hKg, δ₁, hδ₁, hdefband⟩ := exists_band_defect_le H hp hp' hC₀ hCj hr hrad hc habT h₁ h₂ hpar hU₁ hU₂ hU₂' hsm hKb hδ₀ hδ₀r hδ₀U hF₀ hF₀v
  choose Lf hLf₀ hLf using hfun
  let A : ℝ := cA * (‖(P false).sol‖ + ‖(P true).sol‖)
  have hA : 0 ≤ A := by positivity
  set L' := 1 + S₀
  have hLf' : 0 ≤ Lf false + Lf true := add_nonneg (hLf₀ _) (hLf₀ _)
  obtain ⟨m, hm, hmr, hmQ, hmend⟩ := exists_prior_size hMi.le
    (a := (|B| + 1) * (L' + (L' * A + L')) + Kg) (by positivity)
    (b := Kg + (Lf false + Lf true)) (by positivity)
    (r := min δ₁ (r / 2)) (lt_min hδ₁ (half_pos hr0)) hδ
  set td := δ / (8 * Mi * (Kd + 1))
  have htd : 0 < td := by positivity
  -- the column
  obtain ⟨Rb, hRbη⟩ := (eventually_norm_cut_sub_le hp' col hη).exists
  obtain ⟨Mc, hMc⟩ := exists_timeMultiplier (d := d) (p := p) (C := C j) (m := bandCut Rb)
    (continuous_bandCut Rb) (B := 1) fun s =>
      abs_le.2 ⟨by linarith [(bandCut_mem_Icc Rb s).1], (bandCut_mem_Icc Rb s).2⟩
  have hcol'0 : ∀ᵐ q ∂puncturedMeasure (C j), Rb + 1 < |q.2| → Mc col q = 0 := by
    filter_upwards [hMc col] with q hq hlt
    rw [hq, bandCut_of_ge hlt.le, zero_smul]
  refine ⟨m, hm, ?_⟩
  filter_upwards [hinv, hdef td htd, hB (min δi td) (lt_min hδi htd), hdefband,
    eventually_ge_atTop (4 * (Rb + 1)), eventually_ge_atTop (1 : ℝ)]
    with T hinv hdef hcT hdefband hT4 hT1 hN t ζ ht hzero hζm
  obtain ⟨Jt, hJt⟩ := exists_jets (d := d) (hC := hN.isSpaced hC) hp hp'
  have hst : IsStoredJets Jt := fun ξ => by
    filter_upwards [hJt ξ, rep_ae_eq ξ] with q hq he
    exact ⟨hq.1.trans he.symm, hq.2⟩
  obtain ⟨c, hcg, hca, hcb⟩ := hcT hN
  have hcr : c.radius = r := (hcg.radius_eq j).trans (hrad j)
  obtain ⟨hin, hin'⟩ := FarFloer.Signs.inBall_and_inBall_add
    (fun ξ => (hJt ξ).mono fun x hx => hx.1) hr0.le hcr
    (hmr.trans (min_le_right _ _)) (ae_norm_val_gluedSection_le P hN hrad hst) hζm
  let J' : Jets (puncturedMeasure (gluePunctures C T)) p (Fin d → ℂ)
      (PuncturedSections d (hN.isSpaced hC) p) :=
    { Jt with supConst := S₀, supConst_nonneg := hS₀, ae_norm_val_le := hS T hT1 hN Jt hst }
  obtain ⟨-, e, he, hen⟩ := hinv (Rb + 1) hT4 (Mc col) hcol'0 (hRbη _ (hMc col)) hN J' hst le_rfl c _
    (min_le_left _ _) hcg hin
  have hdefect : ‖c.op Jt (gluedSection P hN)‖ ≤ Kd * (td + td) :=
    (hdef hN Jt hst c _ (lt_min hδi htd).le hcg hin).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (min_le_right _ _)) hKd)
  have hz : ‖c.op Jt (gluedSection P hN + ζ)‖ ≤ Kg * m * (1 + ‖ζ‖) :=
    (hdefband hN Jt c hst hca hcb t ζ hin' (ht.trans (hmr.trans (min_le_left _ _)))
      (fun q => (hζm q).trans (hmr.trans (min_le_left _ _))) hzero).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hKg) (by positivity))
  refine (norm_le_of_near_zero J' c (ContinuousLinearMap.pi (gluedFunctional P hN))
    (C := |B| + 1) (A := A) (L := L') (ν := m) (Kν := Kg * m) (M := Mi) hm.le
    (hcg.bound_le.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)))
    (hdt P T hT1 hN Jt hst).1
    ⟨hst.norm_le.2.2.trans (le_add_of_nonneg_right hS₀),
      hst.norm_le.1.trans (le_add_of_nonneg_right hS₀), le_add_of_nonneg_left zero_le_one⟩
    hin hin' ((hJt ζ).mono fun x hx => hx.1 ▸ hζm x) e he hen hz (by linarith)).trans ?_
  change 2 * Mi * (‖c.op Jt (gluedSection P hN)‖ + Kg * m +
    ‖ContinuousLinearMap.pi (gluedFunctional P hN) ζ‖) ≤ δ
  have hl := FarFloer.Signs.norm_gluedFunctional_le hN ζ hm.le hLf₀ hLf hζm
  have htdδ : td * (8 * Mi * (Kd + 1)) = δ := div_mul_cancel₀ δ (by positivity)
  have h4 : 2 * Mi * ‖ContinuousLinearMap.pi (gluedFunctional P hN) ζ‖ ≤
      2 * Mi * ((Lf false + Lf true) * m) := mul_le_mul_of_nonneg_left hl (by positivity)
  have h5 := mul_le_mul_of_nonneg_left hdefect (show 0 ≤ 2 * Mi by positivity)
  have h6 : 0 ≤ td * Mi := by positivity
  linarith

end FloerTheory.RectangleSigns

end
