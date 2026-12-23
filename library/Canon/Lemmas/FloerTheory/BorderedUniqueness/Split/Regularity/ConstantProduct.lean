/-
A regular disc times a constant crossing.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.NormalCoordinates
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.ProductDiscChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.ProductZero
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.ThinData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.StaticChart
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantDisc
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularRecentre
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath

/-!
# Regular discs times constant crossings

A regular disc of one factor times a constant crossing `y` of the other is regular for every
structure that along it is triangular, with a second block near `i`.  The linearisation is diagonal,
and its second block is near the operator of the constant disc at `y` for `i`, which is bijective.
How near the block has to be depends on `y` alone.

## Main results

* `FloerTheory.BorderedUniqueness.exists_pos_surjective_turned`: operators near the one of `i`.
* `FloerTheory.BorderedUniqueness.exists_pos_isRegularDisc_product`: the regular product.
-/

open Set Metric Filter MeasureTheory SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.TorusChart
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Turned

open FloerAnalysis.Continuation

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A structure read in linear coordinates with derivative `D` and inverse derivative `D'`, turned
by the quarter turn. -/
def turnedBlock (D D' K : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (s : ℝ) :
    (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  (quarterTurnBack n s).comp ((D'.comp (K.comp D)).comp (quarterTurn n s))

/-- A turned structure is near the turned `i` when the structure is near `i`. -/
theorem norm_turnedBlock_sub_le (D D' K K' : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) (s : ℝ) :
    ‖turnedBlock D D' K s - turnedBlock D D' K' s‖ ≤ ‖D'‖ * ‖K - K'‖ * ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hback : ∀ w : Fin n → ℂ, ‖quarterTurnBack n s w‖ = ‖w‖ := fun w => by
    rw [← norm_quarterTurn s (quarterTurnBack n s w), (quarterTurn_quarterTurnBack s w).1]
  have he : (turnedBlock D D' K s - turnedBlock D D' K' s) v =
      quarterTurnBack n s (D' ((K - K') (D (quarterTurn n s v)))) := by
    simp [turnedBlock]
  rw [he, hback]
  refine (D'.le_opNorm _).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ((K - K').le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (D.le_opNorm _).trans_eq (by rw [norm_quarterTurn])

/-- **Operators near the one of a turned tame `i`** are onto. -/
theorem exists_pos_surjective_turned (hp : 2 < p) (hp' : p ≠ ⊤)
    {D D' : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (hD : ∀ v, D (D' v) = v) (hD' : ∀ v, D' (D v) = v)
    (htame : ∀ v, v ≠ 0 → 0 < standardForm n v (D' (Complex.I • D v))) :
    ∃ δ > (0 : ℝ), ∀ K : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ), ContinuousOn K strip →
      (∀ q ∈ strip, ‖K q - turnedBlock D D' (Scaling.mulI (Fin n → ℂ)) q.1‖ ≤ δ) →
      (∃ C, ∀ q ∈ strip, ‖K q‖ ≤ C) ∧
      Function.Surjective (TR.linOperator (F₀ := fun _ => CR.realSubspace n)
        (F₁ := fun _ => CR.realSubspace n) (p := p) K
        fun _ => CR.diagTerm (fun k _ => halfAngles n k) (0, 0)) := by
  set K₀ : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    fun q => turnedBlock D D' (Scaling.mulI (Fin n → ℂ)) q.1
  set B₀ := CR.diagTerm (d := n) (fun k _ => halfAngles n k) (0, 0)
  have hval : ∀ q v, quarterTurn n q.1 (K₀ q v) =
      D' (Complex.I • D (quarterTurn n q.1 v)) := fun q v => by
    simp [K₀, turnedBlock, (quarterTurn_quarterTurnBack (d := n) q.1 _).1]
  have hK₀ : ContDiffOn ℝ ∞ K₀ (Icc (0 : ℝ) 1 ×ˢ univ) :=
    ((contDiff_quarterTurn.2.comp contDiff_fst).clm_comp
      (contDiff_const.clm_comp (contDiff_quarterTurn.1.comp contDiff_fst))).contDiffOn
  have hinj : ∀ (s : ℝ) (v w : Fin n → ℂ), quarterTurn n s v = quarterTurn n s w → v = w :=
    fun s v w h => by
      rw [← (quarterTurn_quarterTurnBack s v).2, h, (quarterTurn_quarterTurnBack s w).2]
  have hbij := TR.bijective_linOperator_of_turned (p := p) (K := K₀) standardForm_skew
    standardForm_smul_I (fun v hv => standardForm_pos hv) standardForm_real hK₀
    (fun q _ v => hinj q.1 _ _ (by
      rw [hval, hval, map_neg, hD, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, hD']))
    (fun q _ v hv => by
      rw [← standardForm_smul_I]
      have ht : ∀ w, Complex.I • TR.endRotation (halfAngles n) q.1 w = quarterTurn n q.1 w :=
        fun w => by simp [quarterTurn]
      rw [ht, ht, hval]
      exact htame _ fun h => hv (hinj q.1 _ _ (h.trans (map_zero _).symm)))
    hp hp' halfAngles_ne (le_refl (0 : ℝ)) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
  have := completeSpace_stripBoundarySpace hp hp' (fun _ : ℝ => CR.realSubspace n)
    fun _ => CR.realSubspace n
  set L := TR.linOperator (F₀ := fun _ => CR.realSubspace n)
    (F₁ := fun _ => CR.realSubspace n) (p := p) K₀ fun _ => B₀
  set e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.2 hbij.1)
    (LinearMap.range_eq_top.2 hbij.2)
  have hL : L ∈ range (ContinuousLinearEquiv.toContinuousLinearMap (σ₁₂ := RingHom.id ℝ)
      (M₁ := TR.StripSections n p)
      (M₂ := Lp (Fin n → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))) :=
    ⟨e, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 ContinuousLinearEquiv.isOpen L hL
  refine ⟨η / 3, by positivity, fun K hK hnear => ?_⟩
  have hC₀ : ∀ q, ‖K₀ q‖ ≤ ‖D'‖ * ‖Scaling.mulI (Fin n → ℂ)‖ * ‖D‖ := fun q => by
    simpa [K₀, turnedBlock] using norm_turnedBlock_sub_le D D' (Scaling.mulI (Fin n → ℂ)) 0 q.1
  set C := ‖D'‖ * ‖Scaling.mulI (Fin n → ℂ)‖ * ‖D‖ + η / 3
  have hb : ∀ q ∈ strip, ‖K q‖ ≤ C := fun q hq => by
    have h := norm_le_insert' (K q) (K₀ q)
    have hq' : ‖K q - K₀ q‖ ≤ η / 3 := hnear q hq
    show ‖K q‖ ≤ ‖D'‖ * ‖Scaling.mulI (Fin n → ℂ)‖ * ‖D‖ + η / 3
    linarith [hC₀ q]
  refine ⟨⟨C, hb⟩, ?_⟩
  have hd : ‖TR.linOperator (F₀ := fun _ => CR.realSubspace n)
      (F₁ := fun _ => CR.realSubspace n) (p := p) K (fun _ => B₀) - L‖ ≤ 2 * (η / 3) :=
    TR.norm_linOperator_sub_le hK hK₀.continuousOn continuousOn_const continuousOn_const
      (C := max C ‖B₀‖) (by positivity)
      (fun q hq => ⟨(hb q hq).trans (le_max_left _ _), le_max_right _ _,
        ((hC₀ q).trans (le_add_of_nonneg_right (by positivity))).trans (le_max_left _ _),
        le_max_right _ _⟩)
      fun q hq => ⟨hnear q hq, by simpa using (by positivity : (0 : ℝ) ≤ η / 3)⟩
  have hmem : TR.linOperator (F₀ := fun _ => CR.realSubspace n)
      (F₁ := fun _ => CR.realSubspace n) (p := p) K (fun _ => B₀) ∈ ball L η := by
    refine lt_of_eq_of_lt (dist_eq_norm (E := TR.StripSections n p →L[ℝ]
      Lp (Fin n → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) _ _) ?_
    exact hd.trans_lt (by linarith)
  obtain ⟨e', he'⟩ := hsub hmem
  rw [show (fun _ => CR.diagTerm (fun k _ => halfAngles n k) (0, 0)) = fun _ : ℝ × ℝ => B₀
    from rfl, ← he']
  exact e'.surjective

end Turned

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [SigmaCompactSpace S] {dA dB d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A regular disc times a constant crossing is regular**, for the structures that along it are
triangular with second block near `i`; how near depends on the crossing alone. -/
theorem exists_pos_isRegularDisc_product (hd : dA + dB = d) (hp : 2 < p) (hp' : p ≠ ⊤)
    {b₀ b₁ : Fin dB → Circle → S} (h₀ : CurveFamily.IsCurveFamily b₀)
    (h₁ : CurveFamily.IsCurveFamily b₁)
    (hs₀ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b₀ k (Circle.exp θ))
    (hs₁ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b₁ k (Circle.exp θ))
    (h₀₁ : CurveFamily.Crosses b₀ b₁) {y : SymmetricProductSpace S dB}
    (hy₀ : y ∈ torus (range ∘ b₀)) (hy₁ : y ∈ torus (range ∘ b₁)) :
    ∃ ε > (0 : ℝ), ∀ (JA : EndomorphismPath 𝓘(ℝ, Fin dA → ℂ) (SymmetricProductSpace S dA))
      (TαA TβA : Set (SymmetricProductSpace S dA)) (x x' : SymmetricProductSpace S dA)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S dA)),
      IsAlmostComplexPath 𝓘(ℝ, Fin dA → ℂ) JA →
      TR.IsRegularDisc p JA TαA TβA x x' v →
      ∀ (F : OpenPartialHomeomorph (SymmetricProductSpace S dA × SymmetricProductSpace S dB)
          (SymmetricProductSpace S d)),
        ContMDiffOn ((𝓘(ℝ, Fin dA → ℂ)).prod 𝓘(ℝ, Fin dB → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ F F.source →
        ContMDiffOn 𝓘(ℝ, Fin d → ℂ) ((𝓘(ℝ, Fin dA → ℂ)).prod 𝓘(ℝ, Fin dB → ℂ)) ∞ F.symm
          F.target →
      ∀ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
        (Tα Tβ : Set (SymmetricProductSpace S d)), IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J →
      ∀ (O : Set (SymmetricProductSpace S dA × SymmetricProductSpace S dB)),
        IsOpen O → O ⊆ F.source → (x, y) ∈ O → (x', y) ∈ O → (∀ z, (v z, y) ∈ O) →
        (∀ q ∈ O, F q ∈ Tα ↔ q.1 ∈ TαA ∧ q.2 ∈ torus (range ∘ b₀)) →
        (∀ q ∈ O, F q ∈ Tβ ↔ q.1 ∈ TβA ∧ q.2 ∈ torus (range ∘ b₁)) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ O, ∃ K : (Fin dB → ℂ) →L[ℝ] (Fin dB → ℂ),
          (∀ (α : Fin dA → ℂ) (τ : Fin dB → ℂ),
            J s (F q) (mfderiv ((𝓘(ℝ, Fin dA → ℂ)).prod 𝓘(ℝ, Fin dB → ℂ)) 𝓘(ℝ, Fin d → ℂ) F q
                ((α, τ) : (Fin dA → ℂ) × (Fin dB → ℂ))) =
              mfderiv ((𝓘(ℝ, Fin dA → ℂ)).prod 𝓘(ℝ, Fin dB → ℂ)) 𝓘(ℝ, Fin d → ℂ) F q
                ((JA s q.1 α, K τ) : (Fin dA → ℂ) × (Fin dB → ℂ))) ∧
          (q.2 = y → ‖K - Scaling.mulI (Fin dB → ℂ)‖ < ε)) →
      ∀ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d), (∀ z, u z = F (v z, y)) →
        TR.IsRegularDisc p J Tα Tβ (F (x, y)) (F (x', y)) u := by
  subst hd
  -- coordinates at the crossing in which the standard form tames `i`
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := S)
  obtain ⟨G₀, form, g0, gG0, gGt, gG, gG', gα, gβ, hself, hfa, hfb, gtame⟩ :=
    exists_generatorCoordinates h₀ h₁ hs₀ hs₁ h₀₁ hg hy₀ hy₁ (notMem_diagonal_of_mem_torus h₀ hy₀)
  obtain ⟨G, h0, hG0, hGt, hG, hG', hα, hβ, htame⟩ :=
    exists_normalisedCoordinates g0 gG0 gGt gG gG' gα gβ hself hfa hfb
      (gtame _ (ComplexStructurePath.isNearlySymmetricPathFor_smul_I Subset.rfl g))
  set D := fderiv ℝ G 0
  set D' := fderiv ℝ G.symm (G 0)
  have hblock : ∀ (K : (Fin dB → ℂ) →L[ℝ] (Fin dB → ℂ)) (s : ℝ),
      changeCoords (PathCoefficients.coefficients
        (fun _ _ => K : EndomorphismPath 𝓘(ℝ, Fin dB → ℂ) (SymmetricProductSpace S dB)) y) G
          (s, 0) = D'.comp (K.comp D) :=
    fun K s => by
      show D'.comp ((PathCoefficients.coefficients
        (fun _ _ => K : EndomorphismPath 𝓘(ℝ, Fin dB → ℂ) (SymmetricProductSpace S dB)) y
          (s, G 0)).comp D) = _
      rw [hG0]
      exact congrArg (fun M : (Fin dB → ℂ) →L[ℝ] (Fin dB → ℂ) => D'.comp (M.comp D))
        (PathCoefficients.coefficients_self _ s y)
  obtain ⟨δ, hδ, hsurj⟩ := exists_pos_surjective_turned (p := p) hp hp'
    (D := D) (D' := D') (fun v => fderiv_apply_fderiv_symm hG hG' h0 v)
    (fun v => fderiv_symm_apply_fderiv hG hG' h0 v) fun v hv => by
      have h := htame 0 (left_mem_Icc.2 zero_le_one) v hv
      rw [hblock] at h
      exact h
  refine ⟨δ / (‖D'‖ * ‖D‖ + 1), by positivity, ?_⟩
  intro JA TαA TβA x x' v hJA hv F hF hF' J Tα Tβ hJ O hO hOF hxO hx'O hvO hTα hTβ htri u hu
  -- a neighbourhood of the disc and one of the crossing with product in `O`
  obtain ⟨UA, UB, hUA, hUB, hsubA, hyUB, hUO⟩ :=
    generalized_tube_lemma (((isCompact_range v.continuous).insert x').insert x)
      (isCompact_singleton (x := y)) hO (by
        rintro ⟨a, b⟩ ⟨ha, rfl⟩
        rcases ha with rfl | rfl | ⟨z, rfl⟩
        exacts [hxO, hx'O, hvO z])
  -- the turned chart at the crossing, with values in this neighbourhood
  set N := G.source ∩ (fun w => (extChartAt 𝓘(ℝ, Fin dB → ℂ) y).symm (G w)) ⁻¹' UB
  have hN : IsOpen N := ((continuousOn_extChartAt_symm y).comp G.continuousOn
    fun w hw => hGt (G.map_source hw)).isOpen_inter_preimage G.open_source hUB
  have hN0 : (0 : Fin dB → ℂ) ∈ N := ⟨h0, by
    show (extChartAt 𝓘(ℝ, Fin dB → ℂ) y).symm (G 0) ∈ UB
    rw [hG0, (extChartAt 𝓘(ℝ, Fin dB → ℂ) y).left_inv (mem_extChartAt_source y)]
    exact hyUB rfl⟩
  set G' := G.restrOpen N hN
  have hGt' : G'.target ⊆ (extChartAt 𝓘(ℝ, Fin dB → ℂ) y).target := fun w hw => hGt hw.1
  have hGs : ContDiffOn ℝ ∞ G' G'.source := hG.mono fun w hw => hw.1
  have hGs' : ContDiffOn ℝ ∞ G'.symm G'.target := hG'.mono fun w hw => hw.1
  obtain ⟨ΨB, VB, WB, ρB, hB, hturn, hzero⟩ :=
    Continuation.exists_isDiscChart_turnedChart (x := y) (G := G') ⟨h0, hN0⟩ hG0 hGt' hGs hGs'
      (fun w hw => hα w hw.1) fun w hw => hβ w hw.1
  set ΦB := Continuation.turnedChart y G'
  -- the chart along the disc, recentred
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hc₀, ξ₀, hsec₀, hreg₀⟩ := hv
  obtain ⟨ΦA, ΨA, VA, WA, ρ, RA, hA, hρB, hmapsA, ξ, hsec, hregs⟩ :=
    hc₀.exists_recentre hp hp' hsec₀ hUA (hsubA (mem_insert _ _))
      (hsubA (mem_insert_of_mem _ (mem_insert _ _)))
      (fun z => hsubA (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self z))))
      hB.radius_pos
  have hregA := hregs JA (EuclideanSpace ℝ (Fin 0)) 0 hreg₀
  have hB' : TR.IsDiscChart (torus (range ∘ b₀)) (torus (range ∘ b₁)) y y ΦB ΨB VB WB ρ 0 :=
    { hB with
      radius_pos := hA.radius_pos
      subset_source := fun q hq => hB.subset_source ⟨hq.1, ball_subset_ball hρB hq.2⟩
      edge_zero := fun t w hw => hB.edge_zero t w (ball_subset_ball hρB hw)
      edge_one := fun t w hw => hB.edge_one t w (ball_subset_ball hρB hw) }
  have hmaps : ∀ q ∈ VA, ∀ q' ∈ VB, (ΦA q, ΦB q') ∈ O := fun q hq q' hq' =>
    hUO ⟨hmapsA hq, (hturn q' hq').2.2⟩
  obtain ⟨Ψ, V, W, R, hC, hVsub⟩ := exists_productDiscChart hOF hF hF' hA hB' hmaps hTα hTβ
  -- the coefficients
  have hcoef : ∀ q ∈ strip, ∀ w ∈ ball (0 : Fin (dA + dB) → ℂ) ρ,
      ∃ K : (Fin dB → ℂ) →L[ℝ] (Fin dB → ℂ),
      (∀ z, leftVec (GLUB.chartA (productChart F ΦA ΦB) J (q, w) z) =
          GLUB.chartA ΦA JA (q, leftVec w) (leftVec z) ∧
        rightVec (GLUB.chartA (productChart F ΦA ΦB) J (q, w) z) =
          GLUB.chartA ΦB (fun _ _ => K) (q, rightVec w) (rightVec z)) ∧
      leftVec (GLUB.chartB (productChart F ΦA ΦB) J (q, w)) = GLUB.chartB ΦA JA (q, leftVec w) ∧
      rightVec (GLUB.chartB (productChart F ΦA ΦB) J (q, w)) =
        CR.diagTerm (fun k _ => Continuation.halfAngles dB k) (0, 0) (rightVec w) ∧
      (rightVec w = 0 → ‖K - Scaling.mulI (Fin dB → ℂ)‖ < δ / (‖D'‖ * ‖D‖ + 1)) := by
    intro q hq w hw
    have hVq : (q, w) ∈ V := hC.subset_source (mk_mem_prod hq hw)
    obtain ⟨hAq, hBq⟩ := hVsub _ hVq
    have hOq := hmaps _ hAq _ hBq
    obtain ⟨K, hK, hKy⟩ := htri q.1 hq.1 _ hOq
    obtain ⟨e₁, e₂, e₃⟩ := productChart_coefficients hF hF'
      (hA.contMDiffOn.contMDiffAt (hA.isOpen_source.mem_nhds hAq))
      (hB'.contMDiffOn.contMDiffAt (hB'.isOpen_source.mem_nhds hBq)) (hOF hOq)
      (hA.isInvertible _ hAq) (hB'.isInvertible _ hBq) (hC.isInvertible _ hVq) hK
    refine ⟨K, e₁, e₂, e₃.trans ?_, fun h => hKy ?_⟩
    · exact (Continuation.turnedChart_coefficients hGt' hGs hGs' (q := (q, rightVec w))
        (hturn _ hBq)).1
    · show ΦB (q, rightVec w) = y
      rw [h]
      exact hzero q
  have hsmA := isSmoothStripCoeff_chart (P := EuclideanSpace ℝ (Fin 0)) hA hJA
  have hsm := isSmoothStripCoeff_chart (P := EuclideanSpace ℝ (Fin 0)) hC hJ
  set a := TR.chartLead (productChart F ΦA ΦB) fun _ : EuclideanSpace ℝ (Fin 0) => J
  obtain ⟨⟨r, hr, hle⟩, hval⟩ := hsec
  have hball : ∀ q, leftIncl dA dB (CR.rep ξ q) ∈ ball (0 : Fin (dA + dB) → ℂ) ρ := fun q =>
    mem_ball_zero_iff.2 ((pi_norm_lt_iff hA.radius_pos).2 (Fin.addCases
      (fun i => by simpa [leftIncl] using (norm_le_pi_norm _ i).trans_lt ((hle q).trans_lt hr))
      fun i => by simp [leftIncl, hA.radius_pos]))
  -- the block along the disc
  have hKc : ContinuousOn (rightLead a ξ) strip := by
    refine continuousOn_const.clm_comp (ContinuousOn.clm_comp ?_ continuousOn_const)
    exact hsm.contDiffOn_lead.continuousOn.comp (f := fun q : ℝ × ℝ =>
        (q, ((0 : EuclideanSpace ℝ (Fin 0)), leftIncl dA dB (CR.rep ξ q))))
      (continuousOn_id.prodMk (continuousOn_const.prodMk
        ((leftIncl dA dB).continuous.comp_continuousOn (CR.continuousOn_rep ξ))))
      fun q hq => ⟨hq, trivial, hball q⟩
  have hnear : ∀ q ∈ strip,
      ‖rightLead a ξ q - turnedBlock D D' (Scaling.mulI (Fin dB → ℂ)) q.1‖ ≤ δ := by
    intro q hq
    obtain ⟨K, e₁, -, -, hKi⟩ := hcoef q hq _ (hball q)
    have h0' : rightVec (leftIncl dA dB (CR.rep ξ q)) = 0 := (parts_leftIncl _).2
    have hz : Continuation.quarterTurn dB q.1 0 ∈ G'.source := by
      rw [map_zero]
      exact ⟨h0, hN0⟩
    have he : rightLead a ξ q = turnedBlock D D' K q.1 := ContinuousLinearMap.ext fun z => by
      show rightVec (GLUB.chartA (productChart F ΦA ΦB) J (q, leftIncl dA dB (CR.rep ξ q))
        (rightIncl dA dB z)) = _
      rw [(e₁ _).2, h0', (parts_rightIncl z).2]
      have h := (Continuation.turnedChart_coefficients hGt' hGs hGs'
        (J := (fun _ _ => K : EndomorphismPath 𝓘(ℝ, Fin dB → ℂ) (SymmetricProductSpace S dB)))
        (q := (q, (0 : Fin dB → ℂ))) hz).2 z
      rw [map_zero, show changeCoords (PathCoefficients.coefficients
        (fun _ _ => K : EndomorphismPath 𝓘(ℝ, Fin dB → ℂ) (SymmetricProductSpace S dB)) y) G'
          (q.1, 0) = _ from hblock K q.1] at h
      calc GLUB.chartA ΦB (fun _ _ => K) (q, 0) z
          = Continuation.quarterTurnBack dB q.1
              (Continuation.quarterTurn dB q.1 (GLUB.chartA ΦB (fun _ _ => K) (q, 0) z)) :=
            (Continuation.quarterTurn_quarterTurnBack q.1 _).2.symm
        _ = turnedBlock D D' K q.1 z := congrArg _ h
    rw [he]
    refine (norm_turnedBlock_sub_le D D' K _ q.1).trans ?_
    have h := (lt_div_iff₀ (by positivity)).1 (hKi h0')
    nlinarith [norm_nonneg (K - Scaling.mulI (Fin dB → ℂ)), norm_nonneg D, norm_nonneg D']
  obtain ⟨hb, hsurjK⟩ := hsurj _ hKc hnear
  obtain ⟨ξ', hrep, hregP⟩ := exists_isRegularZero_of_parts hp hp' hsmA hsm _
    (fun q hq w hw z => by
      obtain ⟨K, e₁, -⟩ := hcoef q hq w hw
      exact ⟨(e₁ z).1, fun h => (e₁ z).2.trans (by rw [h, map_zero])⟩)
    (fun q hq w hw => by
      obtain ⟨K, -, e₂, e₃, -⟩ := hcoef q hq w hw
      exact ⟨e₂, e₃⟩)
    hr hle hregA hb hsurjK
  refine ⟨_, Ψ, V, W, ρ, R, hC, ξ', ⟨⟨r, hr, fun q => ?_⟩, fun q hq => ?_⟩, hregP⟩
  · rw [hrep]
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hle q))).2 (Fin.addCases
      (fun i => by simpa [leftIncl] using (norm_le_pi_norm _ i).trans (hle q))
      fun i => by simpa [leftIncl] using (norm_nonneg _).trans (hle q))
  · have hext : stripForm u q = F (stripForm v q, y) := by
      simp only [stripForm, diskExtension]
      split_ifs <;> exact hu _
    rw [hext, hrep, hval q hq, productChart, (parts_leftIncl _).1, (parts_leftIncl _).2]
    exact congrArg (fun z => F (ΦA (q, CR.rep ξ q), z)) (hzero q).symm

end FloerTheory.BorderedUniqueness

end
