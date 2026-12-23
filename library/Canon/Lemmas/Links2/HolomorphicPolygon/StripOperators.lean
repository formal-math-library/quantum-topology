import Canon.Lemmas.Links2.HolomorphicPolygon.StripTransfer

/-!
# The Sobolev classes of a triangle on the strip and on the disk

## Main results

* `Published2.Links.HolomorphicPolygon.exists_fieldOperator`,
  `Published2.Links.HolomorphicPolygon.exists_formOperator`
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate ENNReal NNReal

open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set Filter MeasureTheory
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (scaleBy triangleStrip triangleSections frameStructure)
open FarFloer.Signs

noncomputable section

namespace Published2.Links.HolomorphicPolygon

open Published2.HolomorphicPolygon Published2.WhitneyPolygon

/-- A linear map of the plane from its two values. -/
def ofColumns (d : ℕ) : (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] ℝ × ℝ →L[ℝ] Fin d → ℂ :=
  ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (Fin d → ℂ)) (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.fst ℝ _ _) +
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (Fin d → ℂ)) (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.snd ℝ _ _)

theorem ofColumns_apply {d : ℕ} (b : (Fin d → ℂ) × (Fin d → ℂ)) (t : ℝ × ℝ) :
    ofColumns d b t = t.1 • b.1 + t.2 • b.2 := rfl

/-- The change of coordinates from the disk to the strip. -/
def stripChange (q : ℝ × ℝ) : ℂ →L[ℝ] ℝ × ℝ :=
  (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp (ContinuousLinearMap.mul ℝ ℂ (stripRate q)⁻¹)

/-- Its norm. -/
theorem norm_stripChange_le (q : ℝ × ℝ) : ‖stripChange q‖ ≤ ‖stripRate q‖⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
  rw [← norm_inv, ← norm_mul]
  exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

variable {d N : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ξ₀ : Punctured.PuncturedSections d isSpaced_zero p} {u : C(closedBall (0 : ℂ) 1, X)}
  {e : X → EuclideanSpace ℝ (Fin N)}

/-- The derivatives on the disk, in terms of the scaled jet on the strip. -/
def jetDeriv (e : X → EuclideanSpace ℝ (Fin N)) (r : StripRep d X) (q : ℝ × ℝ) :
    TR.Jet d →L[ℝ] ℂ →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (endScale triangleVertices (stripPoint q))⁻¹ •
    ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) (EuclideanSpace ℝ (Fin N))).flip (stripChange q)).comp
      ((fderiv ℝ (euclideanFrame e r) q).flip.comp (ContinuousLinearMap.fst ℝ _ _) +
        Punctured.unscale {0} q • ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (Fin d → ℂ)
          (EuclideanSpace ℝ (Fin N))) (euclideanFrame e r q)).comp
            ((ofColumns d).comp (ContinuousLinearMap.snd ℝ _ _)))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
theorem jetDeriv_apply (r : StripRep d X) (q : ℝ × ℝ) (j : TR.Jet d) :
    jetDeriv e r q j = (endScale triangleVertices (stripPoint q))⁻¹ •
      ((fderiv ℝ (euclideanFrame e r) q).flip j.1 +
        Punctured.unscale {0} q • (euclideanFrame e r q).comp (ofColumns d j.2)).comp
          (stripChange q) :=
  rfl

/-- The right-hand sides on the disk, in terms of those on the strip. -/
def formMap (e : X → EuclideanSpace ℝ (Fin N)) (r : StripRep d X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((endScale triangleVertices (stripPoint q))⁻¹ * Punctured.unscale {0} q) •
    (euclideanFrame e r q).comp (scaleBy (conj (stripRate q))⁻¹ (frameStructure r K q))

/-- The constant `C` bounds the frame `r`, its derivative and inverse, the structure `K` in the
frame and the two scales at the point `q` of the strip. -/
def IsBound (e : X → EuclideanSpace ℝ (Fin N)) (r : StripRep d X)
    (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (C : ℝ) (q : ℝ × ℝ) : Prop :=
  0 < endScale triangleVertices (stripPoint q) ∧
    (endScale triangleVertices (stripPoint q))⁻¹ * ‖stripRate q‖⁻¹ * Punctured.unscale {0} q ≤ C ∧
    Punctured.scale {0} q * endScale triangleVertices (stripPoint q) * ‖stripRate q‖ ≤ C ∧
    ‖euclideanFrame e r q‖ ≤ C ∧
    Punctured.scale {0} q * ‖fderiv ℝ (euclideanFrame e r) q‖ ≤ C ∧
    (∀ w, ‖w‖ ≤ C * ‖euclideanFrame e r q w‖) ∧ 1 + ‖frameStructure r K q‖ ≤ C

/-- The norm of a map given by two columns. -/
theorem norm_ofColumns_le (b : (Fin d → ℂ) × (Fin d → ℂ)) : ‖ofColumns d b‖ ≤ 2 * ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
  rw [ofColumns_apply]
  have h₁ : ‖t.1 • b.1‖ ≤ ‖t‖ * ‖b‖ := by
    rw [norm_smul]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (norm_nonneg _)
  have h₂ : ‖t.2 • b.2‖ ≤ ‖t‖ * ‖b‖ := by
    rw [norm_smul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (norm_nonneg _)
  linarith [norm_add_le (t.1 • b.1) (t.2 • b.2)]

section Bounds

variable {r : StripRep d X} {C : ℝ} {q : ℝ × ℝ} (hC0 : 0 < C) (h : IsBound e r K C q)
include hC0 h

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The bound for derivatives. -/
theorem norm_jetDeriv_le : ‖jetDeriv e r q‖ ≤ C * (3 * C) := by
  obtain ⟨hl, h₁, -, h₂, h₃, -, -⟩ := h
  obtain ⟨hs₀, -, hs₁⟩ := Punctured.scale_spec {0} q
  have hτ : 0 < Punctured.unscale {0} q := (pos_iff_pos_of_mul_pos (hs₁ ▸ one_pos)).1 hs₀
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun j => ?_
  rw [jetDeriv_apply, norm_smul, norm_inv, Real.norm_of_nonneg hl.le]
  set l := endScale triangleVertices (stripPoint q)
  set σ := Punctured.scale {0} q
  set τ := Punctured.unscale {0} q
  set D := fderiv ℝ (euclideanFrame e r) q
  have hD : ‖D.flip j.1‖ ≤ ‖D‖ * ‖j‖ := (D.flip.le_opNorm _).trans (by
    rw [ContinuousLinearMap.opNorm_flip]
    gcongr
    exact le_max_left _ _)
  have hE : ‖τ • (euclideanFrame e r q).comp (ofColumns d j.2)‖ ≤ τ * (C * (2 * ‖j‖)) := by
    rw [norm_smul, Real.norm_of_nonneg hτ.le]
    gcongr
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    exact (norm_ofColumns_le _).trans (by gcongr; exact le_max_right _ _)
  calc _ ≤ l⁻¹ * ((‖D‖ * ‖j‖ + τ * (C * (2 * ‖j‖))) * ‖stripRate q‖⁻¹) := by
        gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        · exact (norm_add_le _ _).trans (add_le_add hD hE)
        · exact norm_stripChange_le q
    _ = l⁻¹ * ‖stripRate q‖⁻¹ * τ * ((σ * ‖D‖ + 2 * C) * ‖j‖) := by
        have : σ = τ⁻¹ := eq_inv_of_mul_eq_one_left hs₁
        rw [this]
        field_simp
    _ ≤ C * ((C + 2 * C) * ‖j‖) := by gcongr
    _ = _ := by ring

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The bound for right-hand sides. -/
theorem norm_formMap_le : ‖formMap e r K q‖ ≤ C * (C * C) := by
  obtain ⟨hl, h₁, -, h₂, -, -, h₃⟩ := h
  obtain ⟨hs₀, -, hs₁⟩ := Punctured.scale_spec {0} q
  have hτ : 0 < Punctured.unscale {0} q := (pos_iff_pos_of_mul_pos (hs₁ ▸ one_pos)).1 hs₀
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  show ‖((endScale triangleVertices (stripPoint q))⁻¹ * Punctured.unscale {0} q) •
    euclideanFrame e r q (scaleBy (conj (stripRate q))⁻¹ (frameStructure r K q) w)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h₄ := norm_scaleBy_le (conj (stripRate q))⁻¹ (frameStructure r K q) w
  rw [norm_inv, Complex.norm_conj] at h₄
  set l := endScale triangleVertices (stripPoint q)
  set τ := Punctured.unscale {0} q
  calc _ ≤ l⁻¹ * τ * (C * (‖stripRate q‖⁻¹ * C * ‖w‖)) := by
        gcongr
        refine ((euclideanFrame e r q).le_opNorm _).trans ?_
        gcongr
        exact h₄.trans (by gcongr)
    _ = l⁻¹ * ‖stripRate q‖⁻¹ * τ * (C * C * ‖w‖) := by ring
    _ ≤ C * (C * C * ‖w‖) := by gcongr
    _ = _ := by ring

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Jets are bounded by their values and derivatives on the disk. -/
theorem norm_le_jetDeriv (hq : q ∈ openStrip) (j : TR.Jet d) :
    ‖j‖ ≤ C * (1 + C + C * C) * (‖euclideanFrame e r q j.1‖ + ‖jetDeriv e r q j‖) := by
  obtain ⟨hl, -, h₁, -, h₂, h₃, -⟩ := h
  obtain ⟨hs₀, -, hs₁⟩ := Punctured.scale_spec {0} q
  have hτ : 0 < Punctured.unscale {0} q := (pos_iff_pos_of_mul_pos (hs₁ ▸ one_pos)).1 hs₀
  have ha : ‖j.1‖ ≤ C * ‖euclideanFrame e r q j.1‖ := h₃ j.1
  have hrate := stripRate_ne_zero hq
  set l := endScale triangleVertices (stripPoint q)
  set σ := Punctured.scale {0} q
  set τ := Punctured.unscale {0} q
  set D := fderiv ℝ (euclideanFrame e r) q
  have key : ∀ (t : ℝ × ℝ) (b : Fin d → ℂ), ‖t‖ ≤ 1 → ‖equivRealProdCLM.symm t‖ ≤ 1 →
      ofColumns d j.2 t = b →
        ‖b‖ ≤ C * (C * ‖jetDeriv e r q j‖ + C * (C * ‖euclideanFrame e r q j.1‖)) := by
    intro t b ht ht' hb
    have hτt : stripChange q (stripRate q * equivRealProdCLM.symm t) = t := by
      show equivRealProdCLM ((stripRate q)⁻¹ * (stripRate q * equivRealProdCLM.symm t)) = t
      rw [inv_mul_cancel_left₀ hrate, ContinuousLinearEquiv.apply_symm_apply]
    have hval : jetDeriv e r q j (stripRate q * equivRealProdCLM.symm t) =
        l⁻¹ • (D t j.1 + τ • euclideanFrame e r q b) := by
      rw [jetDeriv_apply, smul_apply, ContinuousLinearMap.comp_apply, hτt, ← hb]
      rfl
    have hG' : euclideanFrame e r q b =
        σ • (l • jetDeriv e r q j (stripRate q * equivRealProdCLM.symm t) - D t j.1) := by
      rw [hval, smul_inv_smul₀ hl.ne', add_sub_cancel_left, smul_smul, hs₁, one_smul]
    refine (h₃ b).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
    rw [hG', norm_smul, Real.norm_of_nonneg hs₀.le]
    have h₅ : ‖jetDeriv e r q j (stripRate q * equivRealProdCLM.symm t)‖ ≤
        ‖jetDeriv e r q j‖ * ‖stripRate q‖ := ((jetDeriv e r q j).le_opNorm _).trans (by
      rw [norm_mul]
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) ht')
    have h₆ : ‖D t j.1‖ ≤ ‖D‖ * ‖j.1‖ := ((D t).le_opNorm _).trans (by
      gcongr
      exact (D.le_opNorm t).trans (mul_le_of_le_one_right (ContinuousLinearMap.opNorm_nonneg _) ht))
    calc _ ≤ σ * (l * (‖jetDeriv e r q j‖ * ‖stripRate q‖) + ‖D‖ * ‖j.1‖) := by
          gcongr
          refine (norm_sub_le _ _).trans (add_le_add ?_ h₆)
          rw [norm_smul, Real.norm_of_nonneg hl.le]
          gcongr
      _ = σ * l * ‖stripRate q‖ * ‖jetDeriv e r q j‖ + σ * ‖D‖ * ‖j.1‖ := by ring
      _ ≤ _ := by gcongr
  have k₁ := key (1, 0) j.2.1 (by simp) (by simp [Complex.equivRealProdCLM_symm_apply])
    (by simp [ofColumns_apply])
  have k₂ := key (0, 1) j.2.2 (by simp) (by simp [Complex.equivRealProdCLM_symm_apply])
    (by simp [ofColumns_apply])
  have n₁ := norm_nonneg (euclideanFrame e r q j.1)
  have n₂ := norm_nonneg (jetDeriv e r q j)
  have hX : C * ‖euclideanFrame e r q j.1‖ ≤
      C * (1 + C + C * C) * (‖euclideanFrame e r q j.1‖ + ‖jetDeriv e r q j‖) := by
    have : 0 ≤ C * ((C + C * C) * ‖euclideanFrame e r q j.1‖ +
        (1 + C + C * C) * ‖jetDeriv e r q j‖) := by positivity
    linarith
  have hY : C * (C * ‖jetDeriv e r q j‖ + C * (C * ‖euclideanFrame e r q j.1‖)) ≤
      C * (1 + C + C * C) * (‖euclideanFrame e r q j.1‖ + ‖jetDeriv e r q j‖) := by
    have : 0 ≤ C * ((1 + C) * ‖euclideanFrame e r q j.1‖ +
        (1 + C * C) * ‖jetDeriv e r q j‖) := by positivity
    linarith
  exact max_le (ha.trans hX) (max_le (k₁.trans hY) (k₂.trans hY))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Right-hand sides are bounded by those on the disk. -/
theorem norm_le_formMap (hq : q ∈ openStrip)
    (hsq : ∀ w, frameStructure r K q (frameStructure r K q w) = -w) (w : Fin d → ℂ) :
    ‖w‖ ≤ C * (C * C) * (‖formMap e r K q w‖ + ‖formMap e r K q w‖) := by
  obtain ⟨hl, -, h₁, -, -, h₃, h₄⟩ := h
  obtain ⟨hs₀, -, hs₁⟩ := Punctured.scale_spec {0} q
  have hτ : 0 < Punctured.unscale {0} q := (pos_iff_pos_of_mul_pos (hs₁ ▸ one_pos)).1 hs₀
  have hA2 : frameStructure r K q * frameStructure r K q = -1 :=
    ContinuousLinearMap.ext hsq
  have hc0 : conj (stripRate q) ≠ 0 := (map_ne_zero _).2 (stripRate_ne_zero hq)
  set l := endScale triangleVertices (stripPoint q)
  set σ := Punctured.scale {0} q
  set τ := Punctured.unscale {0} q
  set A := frameStructure r K q
  set y := scaleBy (conj (stripRate q))⁻¹ A w
  have hw : w = scaleBy (conj (stripRate q)) A y := by
    have h := DFunLike.congr_fun (scaleBy_mul_scaleBy hA2 (conj (stripRate q))
      (conj (stripRate q))⁻¹) w
    rw [mul_inv_cancel₀ hc0] at h
    exact (h.trans (by simp [scaleBy])).symm
  have hy : ‖euclideanFrame e r q y‖ = l * σ * ‖formMap e r K q w‖ := by
    have h : formMap e r K q w = (l⁻¹ * τ) • euclideanFrame e r q y := rfl
    rw [h, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc]
    have : l * σ * (l⁻¹ * τ) = 1 := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ hl.ne', hs₁, one_mul]
    rw [this, one_mul]
  have h₅ := norm_scaleBy_le (conj (stripRate q)) A y
  rw [← hw, Complex.norm_conj] at h₅
  have n := norm_nonneg (formMap e r K q w)
  calc ‖w‖ ≤ ‖stripRate q‖ * (1 + ‖A‖) * ‖y‖ := h₅
    _ ≤ ‖stripRate q‖ * C * (C * ‖euclideanFrame e r q y‖) := by
        gcongr
        exact h₃ y
    _ = σ * l * ‖stripRate q‖ * (C * C * ‖formMap e r K q w‖) := by rw [hy]; ring
    _ ≤ C * (C * C * ‖formMap e r K q w‖) := by gcongr
    _ ≤ _ := by
        have : 0 ≤ C * (C * C) * ‖formMap e r K q w‖ := by positivity
        linarith

end Bounds

section Continuity

/-- The scale of the disk is continuous on the strip. -/
theorem continuousOn_inv_endScale
    (hl : ∀ q ∈ openStrip, 0 < endScale triangleVertices (stripPoint q)) :
    ContinuousOn (fun q => (endScale triangleVertices (stripPoint q))⁻¹) openStrip := by
  refine ContinuousOn.inv₀ (continuousOn_finsetSum _ fun j _ => ContinuousOn.inv₀
    ((contDiffOn_stripPoint.continuousOn.mono
      FarFloer.Signs.openStrip_subset_triangleStrip).sub continuousOn_const).norm
    fun q hq h0 => ?_) fun q hq => (hl q hq).ne'
  have h := mem_ball_zero_iff.1 (stripPoint_mem_ball hq)
  rw [sub_eq_zero.1 (norm_eq_zero.1 h0), Complex.norm_exp_ofReal_mul_I] at h
  exact lt_irrefl _ h

/-- The derivative of the coordinates is continuous on the strip. -/
theorem continuousOn_inv_stripRate : ContinuousOn (fun q => (stripRate q)⁻¹) openStrip :=
  ContinuousOn.inv₀ (fun _ hq => (contDiffAt_stripRate hq).continuousAt.continuousWithinAt)
    fun _ hq => stripRate_ne_zero hq

/-- The scale of the strip is continuous. -/
theorem continuousOn_unscale : ContinuousOn (Punctured.unscale {0}) openStrip := fun _ hq =>
  (contDiffAt_unscale {0} hq).continuousAt.continuousWithinAt

variable {r : StripRep d X} (hG : ContDiffOn ℝ ∞ (euclideanFrame e r) triangleStrip)
  (hl : ∀ q ∈ openStrip, 0 < endScale triangleVertices (stripPoint q))
include hG hl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The derivatives on the disk depend continuously on the point. -/
theorem continuousOn_jetDeriv : ContinuousOn (jetDeriv e r) openStrip := by
  have hsub := FarFloer.Signs.openStrip_subset_triangleStrip
  have hGc : ContinuousOn (euclideanFrame e r) openStrip := hG.continuousOn.mono hsub
  have hDc : ContinuousOn (fderiv ℝ (euclideanFrame e r)) openStrip :=
    (hG.mono hsub).continuousOn_fderiv_of_isOpen isOpen_openStrip (by simp)
  have hchange : ContinuousOn stripChange openStrip := continuousOn_const.clm_comp
    ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn continuousOn_inv_stripRate)
  refine (continuousOn_inv_endScale hl).smul (ContinuousOn.clm_comp
    ((ContinuousLinearMap.continuous _).comp_continuousOn hchange) (ContinuousOn.add ?_
      (continuousOn_unscale.smul (ContinuousOn.clm_comp
        ((ContinuousLinearMap.continuous _).comp_continuousOn hGc) continuousOn_const))))
  exact ((ContinuousLinearMap.flipₗᵢ ℝ (ℝ × ℝ) (Fin d → ℂ)
    (EuclideanSpace ℝ (Fin N))).continuous.comp_continuousOn hDc).clm_comp continuousOn_const

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- So do the right-hand sides. -/
theorem continuousOn_formMap (hA : ContinuousOn (frameStructure r K) openStrip) :
    ContinuousOn (formMap e r K) openStrip := by
  have hcr : ContinuousOn (fun q => (conj (stripRate q))⁻¹) openStrip :=
    (Complex.continuous_conj.comp_continuousOn continuousOn_inv_stripRate).congr
      fun q _ => (map_inv₀ _ _).symm
  exact ((continuousOn_inv_endScale hl).mul continuousOn_unscale).smul
    ((hG.continuousOn.mono FarFloer.Signs.openStrip_subset_triangleStrip).clm_comp
      (((Complex.continuous_re.comp_continuousOn hcr).smul continuousOn_const).add
        ((Complex.continuous_im.comp_continuousOn hcr).smul hA)))

end Continuity

section Values

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The derivatives on the disk of a field with smooth coordinates. -/
theorem jetDeriv_eq {r : StripRep d X}
    (hmap : ∀ q ∈ triangleStrip, r.map q = diskExtension u (stripPoint q))
    (hG : ContDiffOn ℝ ∞ (euclideanFrame e r) triangleStrip)
    {ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)} {a : ℝ × ℝ → Fin d → ℂ}
    (ha : ContDiffOn ℝ ∞ a openStrip)
    (h : ∀ q ∈ openStrip, (show Fin d → ℂ from ξ (stripPoint q)) = r.frame q (a q)) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) :
    jetDeriv e r q (a q, Punctured.scale {0} q • fderiv ℝ a q (1, 0),
        Punctured.scale {0} q • fderiv ℝ a q (0, 1)) =
      (endScale triangleVertices (stripPoint q))⁻¹ •
        fderiv ℝ (euclideanField e (diskExtension u) ξ) (stripPoint q) := by
  rw [fderiv_euclideanField hmap hG ha h hq, jetDeriv_apply]
  have hcols : Punctured.unscale {0} q • (euclideanFrame e r q).comp (ofColumns d
      (Punctured.scale {0} q • fderiv ℝ a q (1, 0), Punctured.scale {0} q • fderiv ℝ a q (0, 1))) =
      (euclideanFrame e r q).comp (fderiv ℝ a q) := by
    refine ContinuousLinearMap.ext fun t => ?_
    show Punctured.unscale {0} q • euclideanFrame e r q (ofColumns d _ t) =
      euclideanFrame e r q (fderiv ℝ a q t)
    have ht : fderiv ℝ a q t = t.1 • fderiv ℝ a q (1, 0) + t.2 • fderiv ℝ a q (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have hs₁ := (Punctured.scale_spec {0} q).2.2
    rw [mul_comm] at hs₁
    rw [ofColumns_apply, ht, ← map_smul]
    refine congrArg _ ?_
    calc Punctured.unscale {0} q • (t.1 • Punctured.scale {0} q • fderiv ℝ a q (1, 0) +
          t.2 • Punctured.scale {0} q • fderiv ℝ a q (0, 1)) =
        (Punctured.unscale {0} q * Punctured.scale {0} q) •
          (t.1 • fderiv ℝ a q (1, 0) + t.2 • fderiv ℝ a q (0, 1)) := by module
      _ = _ := by rw [hs₁, one_smul]
  rw [hcols, add_comm]
  rfl

/-- The right-hand side on the disk of a class on the strip. -/
theorem formMap_sourceClass {r : StripRep d X} (hfr : IsFramedOn r triangleStrip)
    (hmap : ∀ q ∈ triangleStrip, r.map q = diskExtension u (stripPoint q)) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) (hsq : ∀ w, frameStructure r K q (frameStructure r K q w) = -w)
    (η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)) :
    formMap e r K q (sourceClass r K η q) = (endScale triangleVertices (stripPoint q))⁻¹ •
      euclideanField e (diskExtension u) η (stripPoint q) := by
  have hqt := FarFloer.Signs.openStrip_subset_triangleStrip hq
  have hA2 : frameStructure r K q * frameStructure r K q = -1 := ContinuousLinearMap.ext hsq
  have hc0 : conj (stripRate q) ≠ 0 := (map_ne_zero _).2 (stripRate_ne_zero hq)
  rw [euclideanField_stripPoint e (hmap q hqt) (hfr.frame_coframe hqt _).symm, sourceClass]
  set a : Fin d → ℂ := r.coframe q (η (stripPoint q)) with ha
  have hs : scaleBy (conj (stripRate q))⁻¹ (frameStructure r K q)
      (scaleBy (conj (stripRate q)) (frameStructure r K q) a) = a := by
    have h := DFunLike.congr_fun (scaleBy_mul_scaleBy hA2 (conj (stripRate q))⁻¹
      (conj (stripRate q))) a
    rw [inv_mul_cancel₀ hc0] at h
    exact h.trans (by simp [scaleBy])
  have hs₁ := (Punctured.scale_spec {0} q).2.2
  show ((endScale triangleVertices (stripPoint q))⁻¹ * Punctured.unscale {0} q) •
    euclideanFrame e r q (scaleBy (conj (stripRate q))⁻¹ (frameStructure r K q)
      (Punctured.scale {0} q • scaleBy (conj (stripRate q)) (frameStructure r K q) a)) = _
  rw [map_smul, map_smul, hs, smul_smul, mul_assoc, mul_comm (Punctured.unscale {0} q), hs₁,
    mul_one]

end Values

variable (hS : IsTriangleSetting Tα Tβ Tγ x y v Jab Jbc Jac K) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (hu : IsSmoothTriangle Tα Tβ Tγ K x y v u) (hξ₀ : IsTriangleSection Φ ρ (Punctured.rep ξ₀) u)
  (hf : Punctured.rep ξ₀ ∈ triangleSections d)
  (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
  (hinj : ∀ x, Function.Injective
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x))
include hS hp hp' hc hu hξ₀ hf he hinj

/-- All the bounds along the triangle. -/
theorem exists_bounds : ∃ C > (0 : ℝ), ∀ q ∈ openStrip,
    IsBound e (triangleRep Φ K (Punctured.rep ξ₀)) K C q := by
  obtain ⟨hr, -, -⟩ := triangleRep_spec hS hp hp' hc hu hξ₀ hf
  obtain ⟨R', hab⟩ := hS.coeff _ _ _ _ _ _ hc
  obtain ⟨s, hs, hle⟩ := exists_norm_rep_le hξ₀ hf hc.radius_pos
  obtain ⟨B, hB⟩ := hab.bounded_lead {0} (subset_univ _) isCompact_singleton s hs 0
  obtain ⟨Cw, hCw, hw⟩ := exists_endScale_le
  obtain ⟨C₁, h₁⟩ := exists_le_euclideanFrame hr he hinj
  obtain ⟨C₂, h₂⟩ := exists_euclideanFrame_le hr he
  refine ⟨Cw + |C₁| + |C₂| + (1 + |B|), by positivity, fun q hq => ?_⟩
  obtain ⟨hw₁, hw₂⟩ := hw q hq
  obtain ⟨hs₀, -, hs₁⟩ := Punctured.scale_spec {0} q
  have hc0 : 0 < ‖stripRate q‖ := norm_pos_iff.2 (stripRate_ne_zero hq)
  have hτ : 0 < Punctured.unscale {0} q := (pos_iff_pos_of_mul_pos (hs₁ ▸ one_pos)).1 hs₀
  have hl : 0 < endScale triangleVertices (stripPoint q) := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hc0.le
    nlinarith
  have hA : ‖frameStructure (triangleRep Φ K (Punctured.rep ξ₀)) K q‖ ≤ |B| := by
    rw [frameStructure_triangleRep]
    refine le_trans ?_ (le_abs_self _)
    have h := hB q (Punctured.interior_strip_subset (Punctured.interior_strip_eq_openStrip ▸ hq))
      (0, Punctured.rep ξ₀ q) ⟨rfl, mem_closedBall_zero_iff.2 (hle q)⟩
    rwa [norm_iteratedFDeriv_zero] at h
  have e₁ := abs_nonneg C₁
  have e₂ := abs_nonneg C₂
  have e₃ := abs_nonneg B
  refine ⟨hl, ?_, ?_, ?_, ?_, fun w => ?_, ?_⟩
  · refine le_trans ?_ (show Cw ≤ _ by linarith)
    rw [← mul_inv, inv_mul_le_iff₀ (by positivity)]
    linarith
  · refine le_trans ?_ (show Cw ≤ _ by linarith)
    calc _ = Punctured.scale {0} q *
          (endScale triangleVertices (stripPoint q) * ‖stripRate q‖) := by ring
      _ ≤ Punctured.scale {0} q * (Cw * Punctured.unscale {0} q) := by gcongr
      _ = Cw * (Punctured.scale {0} q * Punctured.unscale {0} q) := by ring
      _ = Cw := by rw [hs₁, mul_one]
  · exact (h₂ q hq).1.trans ((le_abs_self _).trans (by linarith))
  · exact (h₂ q hq).2.trans ((le_abs_self _).trans (by linarith))
  · exact (h₁ q hq w).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith))
      (norm_nonneg _))
  · linarith

/-- **Vector fields from the strip to the disk.**  The operator takes the coordinates of a vector
field to its class on the disk, and is bounded below. -/
theorem exists_fieldOperator : ∃ (E : Punctured.PuncturedSections d isSpaced_zero p →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) p (endMeasure triangleVertices) ×
        Lp (ℂ →L[ℝ] EuclideanSpace ℝ (Fin N)) p (endMeasure triangleVertices)) (B : ℝ≥0),
    (∀ w, ‖w‖ ≤ B * ‖E w‖) ∧
    ∀ (ξ : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z))
      (w : Punctured.PuncturedSections d isSpaced_zero p),
      ContDiffOn ℝ ∞ (Punctured.rep w) openStrip →
      (∀ q ∈ openStrip, (show Fin d → ℂ from ξ (stripPoint q)) =
        (triangleRep Φ K (Punctured.rep ξ₀)).frame q (Punctured.rep w q)) →
      IsSobolevClass e (diskExtension u) (E w) ξ := by
  obtain ⟨C, hC0, hC⟩ := exists_bounds hS hp hp' hc hu hξ₀ hf he hinj
  obtain ⟨hr, -, -⟩ := triangleRep_spec hS hp hp' hc hu hξ₀ hf
  have hmap : ∀ q ∈ triangleStrip, (triangleRep Φ K (Punctured.rep ξ₀)).map q =
      diskExtension u (stripPoint q) := fun q hq => map_triangleRep_section hξ₀ hq
  have hG := contDiffOn_euclideanFrame hr he
  set r := triangleRep Φ K (Punctured.rep ξ₀)
  have hsub := FarFloer.Signs.openStrip_subset_triangleStrip
  let c₁ : ℝ × ℝ → TR.Jet d →L[ℝ] EuclideanSpace ℝ (Fin N) := fun q =>
    (euclideanFrame e r q).comp (ContinuousLinearMap.fst ℝ _ _)
  have hc₁ : ContinuousOn c₁ openStrip := (hG.continuousOn.mono hsub).clm_comp continuousOn_const
  have hb₁ : ∀ q ∈ openStrip, ‖c₁ q‖ ≤ C := fun q hq =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right
      (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans
        (hC q hq).2.2.2.1)
  obtain ⟨E₁, hE₁⟩ := exists_transfer (p := p) hc₁ hb₁
  obtain ⟨E₂, hE₂⟩ := exists_transfer (p := p)
    (continuousOn_jetDeriv hG fun q hq => (hC q hq).1) fun q hq => norm_jetDeriv_le hC0 (hC q hq)
  obtain ⟨B, hB⟩ := exists_norm_le_transfer hE₁ hE₂ fun q hq => norm_le_jetDeriv hC0 (hC q hq) hq
  refine ⟨(E₁.prod E₂).comp (Submodule.subtypeL _), B, fun w => hB w.1, fun ξ w hw hξ => ?_⟩
  have hjet := Punctured.jet_ae_eq_fderiv w (hw.of_le (by exact_mod_cast le_top))
  constructor
  · refine ae_endMeasure_iff.2 ?_
    filter_upwards [hE₁ w.1, hjet, ae_mem_openStrip] with q h₁ h₂ hq
    refine h₁.trans ?_
    rw [euclideanField_stripPoint e (hmap q (hsub hq)) (hξ q hq), h₂]
    rfl
  · refine ae_endMeasure_iff.2 ?_
    filter_upwards [hE₂ w.1, hjet, ae_mem_openStrip] with q h₁ h₂ hq
    refine h₁.trans ?_
    rw [h₂]
    exact jetDeriv_eq hmap hG hw hξ hq

/-- **Right-hand sides from the strip to the disk.**  This operator is bounded below too. -/
theorem exists_formOperator : ∃ (Θ : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin N)) p (endMeasure triangleVertices)) (B : ℝ≥0),
    (∀ f, ‖f‖ ≤ B * ‖Θ f‖) ∧
    ∀ (f : Lp (Fin d → ℂ) p (puncturedMeasure ({0} : Finset ℝ)))
      (η : ∀ z, TangentSpace 𝓘(ℝ, Fin d → ℂ) (diskExtension u z)),
      f =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
        sourceClass (triangleRep Φ K (Punctured.rep ξ₀)) K η →
      IsFormClass e (diskExtension u) (Θ f) η := by
  obtain ⟨C, hC0, hC⟩ := exists_bounds hS hp hp' hc hu hξ₀ hf he hinj
  obtain ⟨hr, -, hfld⟩ := triangleRep_spec hS hp hp' hc hu hξ₀ hf
  have hmap : ∀ q ∈ triangleStrip, (triangleRep Φ K (Punctured.rep ξ₀)).map q =
      diskExtension u (stripPoint q) := fun q hq => map_triangleRep_section hξ₀ hq
  have hG := contDiffOn_euclideanFrame hr he
  set r := triangleRep Φ K (Punctured.rep ξ₀)
  have hsub := FarFloer.Signs.openStrip_subset_triangleStrip
  obtain ⟨Θ, hΘ⟩ := exists_transfer (p := p) (continuousOn_formMap hG (fun q hq => (hC q hq).1)
    (hfld.contDiffOn_lead.continuousOn.mono hsub)) fun q hq => norm_formMap_le hC0 (hC q hq)
  obtain ⟨B, hB⟩ := exists_norm_le_transfer hΘ hΘ fun q hq =>
    norm_le_formMap hC0 (hC q hq) hq (hfld.sq q (hsub hq))
  refine ⟨Θ, B, fun f => ?_, fun f η hη => ae_endMeasure_iff.2 ?_⟩
  · have h := hB f
    rwa [Prod.norm_mk, max_self] at h
  · filter_upwards [hΘ f, hη, ae_mem_openStrip] with q h₁ h₂ hq
    refine h₁.trans ?_
    rw [h₂]
    exact formMap_sourceClass (isFramedOn_triangle hr) hmap hq (hfld.sq q (hsub hq)) η

end Published2.Links.HolomorphicPolygon

end
