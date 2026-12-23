/-
Terms read in the rotation between the origin and the upper end.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Coordinates
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.CornerRotation

/-!
# Terms read in the rotation between the origin and the upper end

An invertible gauge conjugates the operator of two fields to the operator of the conjugated
structure and of the term with the derivatives of the gauge added.  Read in the rotation between
the origin and the upper end a term keeps its limits at the lower end and at the second puncture
and gets the angle `-2πn` added at the origin and at the upper end.

## Main definitions

* `FloerTheory.RectangleSigns.cornerRotatedStructure`, `FloerTheory.RectangleSigns.cornerRotatedTerm`:
  the fields of an operator read in the rotation.
* `FloerTheory.RectangleSigns.cornerRotatedEnds`: the ends.

## Main results

* `FloerTheory.RectangleSigns.gaugeOperator_rectangleFieldMap`: the operator of two fields in a
  gauge.
* `FloerTheory.RectangleSigns.tendsto_cornerRotatedTerm_ends`: **the limits of rotated terms**.
* `FloerTheory.RectangleSigns.isRectanglePotential_cornerRotated`: **rotated potentials are
  potentials**.
-/

open Complex (I equivRealProdCLM)
open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Punctured
open scoped Real ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {n : ℤ} {φ : Fin 4 → Fin d → ℝ}

/-- **The operator of two fields read in an invertible gauge**: the operator of two fields that the
gauge intertwines with them. -/
theorem gaugeOperator_rectangleFieldMap {hh : 1 / 5 ≤ h}
    {G A B A' B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hG : IsInvertibleGauge h G)
    (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hB : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B x)
    (hA' : IsPuncturedTerm fun x => A' x - Gauge.mulI d)
    (hB' : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B' x)
    (hAA' : ∀ x ∈ openStrip, G x * A' x = A x * G x)
    (hBB' : ∀ x ∈ openStrip,
      G x * B' x = B x * G x + fderiv ℝ G x (1, 0) + A x * fderiv ℝ G x (0, 1)) :
    gaugeOperator hh hG (rectangleFieldMap hh A B) = rectangleFieldMap hh A' B' := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  refine (gaugeFields hh hG).symm_apply_eq.2 ?_
  refine Lp.ext ?_
  filter_upwards [coeFn_rectangleFieldMap hA hB (gaugeSections hh hG ξ),
    coeFn_gaugeSections hh hG ξ, coeFn_gaugeFields hh hG (rectangleFieldMap hh A' B' ξ),
    coeFn_rectangleFieldMap hA' hB' ξ, ae_mem_interior ({0, h} : Finset ℝ)] with x h₁ h₂ h₃ h₄ hx
  have hxo : x ∈ openStrip := interior_strip_eq_openStrip ▸ hx
  show rectangleFieldMap hh A B (gaugeSections hh hG ξ) x = _
  rw [h₁, h₂, h₃, h₄]
  set η := (ξ : Lp (TR.Jet d) 4 (puncturedMeasure ({0, h} : Finset ℝ))) x
  have e₁ := DFunLike.congr_fun (hAA' x hxo) η.2.2
  have e₂ := DFunLike.congr_fun (hBB' x hxo) η.1
  simp only [mul_apply_eq_comp, add_apply] at e₁ e₂
  simp only [gaugeField, CR.gaugeJet_apply, smul_apply, map_add, map_smul, e₁, e₂, smul_add]
  abel

/-- A field of structures read in the rotation. -/
def cornerRotatedStructure (n : ℤ) (L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  cornerRotation d (-n) x * L x * cornerRotation d n x

/-- A term of order zero read in the rotation, for the structures `L`. -/
def cornerRotatedTerm (n : ℤ) (L B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  cornerRotation d (-n) x * (B x * cornerRotation d n x +
    fderivWithin ℝ (cornerRotation d n) strip x (1, 0) +
    L x * fderivWithin ℝ (cornerRotation d n) strip x (0, 1))

/-- The ends of rotated terms. -/
def cornerRotatedEnds (n : ℤ) (φ : Fin 4 → Fin d → ℝ) : Fin 4 → Fin d → ℝ :=
  ![φ 0, shiftEnd (-n) (φ 1), φ 2, shiftEnd (-n) (φ 3)]

/-- Rotated generic ends are generic. -/
theorem isGenericEnds_cornerRotatedEnds (n : ℤ) (hφ : IsGenericEnds φ) :
    IsGenericEnds (cornerRotatedEnds n φ) := by
  intro i
  fin_cases i
  exacts [hφ 0, isGeneric_shiftEnd _ (hφ 1), hφ 2, isGeneric_shiftEnd _ (hφ 3)]

/-- The opposite rotation is the inverse. -/
theorem cornerRotation_neg_mul (n : ℤ) (x : ℝ × ℝ) :
    cornerRotation d (-n) x * cornerRotation d n x = 1 ∧
      cornerRotation d n x * cornerRotation d (-n) x = 1 := by
  simp only [cornerRotation, neg_neg, zeroRotation_mul, add_neg_cancel, neg_add_cancel,
    zeroRotation_zero, and_self]

/-- The rotation commutes with `i`. -/
theorem cornerRotatedStructure_mulI (n : ℤ) :
    cornerRotatedStructure (d := d) n (fun _ => Gauge.mulI d) = fun _ => Gauge.mulI d :=
  funext fun x => by
    refine ContinuousLinearMap.ext fun v => ?_
    have hc := DFunLike.congr_fun (cornerRotation_neg_mul (d := d) n x).1 v
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hc
    simp only [cornerRotatedStructure, mul_apply_eq_comp, Gauge.mulI_apply]
    rw [show cornerRotation d (-n) x (I • cornerRotation d n x v) =
      I • cornerRotation d (-n) x (cornerRotation d n x v) by
        funext i
        simp only [cornerRotation, zeroRotation_apply, Pi.smul_apply, smul_eq_mul]
        split <;> ring, hc]

/-- The derivative of the rotation within the strip is continuous without the origin. -/
theorem continuousOn_fderivWithin_cornerRotation (n : ℤ) :
    ContinuousOn (fderivWithin ℝ (cornerRotation d n) strip) triangleStrip := by
  have ho : IsOpen ({0}ᶜ : Set (ℝ × ℝ)) := isOpen_compl_singleton
  have hu : UniqueDiffOn ℝ triangleStrip :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter ho
  exact ((contDiffOn_cornerRotation (d := d) n).continuousOn_fderivWithin hu (by simp)).congr
    fun x hx => (fderivWithin_inter (ho.mem_nhds hx.2)).symm

/-- The closed strip without the two punctures lies in the strip without the origin. -/
theorem puncturedStrip_subset_triangleStrip :
    puncturedStrip ({0, h} : Finset ℝ) ⊆ triangleStrip := fun _ hx =>
  (mem_triangleStrip_of_rectangleStrip (rectangleStrip_eq h ▸ hx)).1

/-- Rotated fields of an operator are bounded. -/
theorem isPuncturedTerm_cornerRotated (hh : 1 / 5 ≤ h) (n : ℤ)
    {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hB : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B x) :
    (IsPuncturedTerm fun x => cornerRotatedStructure n A x - Gauge.mulI d) ∧
      IsPuncturedTerm fun x =>
        scale ({0, h} : Finset ℝ) x • cornerRotatedTerm n A B x := by
  have hsub : openStrip ⊆ triangleStrip :=
    openStrip_subset_puncturedStrip.trans (puncturedStrip_subset_triangleStrip (h := h))
  have hG := isInvertibleGauge_cornerRotation hh d n
  obtain ⟨W, hW⟩ := hG.gauge.bounded
  obtain ⟨W', hW'⟩ := (isInvertibleGauge_cornerRotation hh d (-n)).gauge.bounded
  have hint : (interior strip : Set (ℝ × ℝ)) = openStrip := interior_strip_eq_openStrip
  have hR : ∀ m : ℤ, ContinuousOn (cornerRotation d m) openStrip := fun m =>
    (contDiffOn_cornerRotation m).continuousOn.mono hsub
  have hD := (continuousOn_fderivWithin_cornerRotation (d := d) n).mono hsub
  have hD' : ∀ v, ContinuousOn (fun x => fderivWithin ℝ (cornerRotation d n) strip x v)
      openStrip := fun v => hD.clm_apply continuousOn_const
  have hAc : ContinuousOn A openStrip :=
    hint ▸ (hA.continuousOn.add continuousOn_const).congr fun x _ => (sub_add_cancel _ _).symm
  obtain ⟨M, hM⟩ := exists_norm_le_of_isPuncturedTerm hA
  obtain ⟨N, hN⟩ := hB.bounded
  refine ⟨⟨hint ▸ (((hR (-n)).mul hAc).mul (hR n)).sub continuousOn_const,
    W' * M * W + ‖Gauge.mulI d‖, fun x hx => ?_⟩, ?_⟩
  · have hx' : x ∈ openStrip := hint ▸ hx
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    have hW0 := (norm_nonneg _).trans (hW x hx').1
    have hW0' := (norm_nonneg _).trans (hW' x hx').1
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (hW' x hx').1 (hM x hx) (norm_nonneg _) hW0')) (hW x hx').1
      (norm_nonneg _) (mul_nonneg hW0' ((norm_nonneg _).trans (hM x hx))))
  have he : ∀ x, scale ({0, h} : Finset ℝ) x • cornerRotatedTerm n A B x =
      cornerRotation d (-n) x * ((scale ({0, h} : Finset ℝ) x • B x) * cornerRotation d n x +
        scale ({0, h} : Finset ℝ) x • fderivWithin ℝ (cornerRotation d n) strip x (1, 0) +
        A x * (scale ({0, h} : Finset ℝ) x •
          fderivWithin ℝ (cornerRotation d n) strip x (0, 1))) := fun x => by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [cornerRotatedTerm, smul_add]
  simp only [he]
  refine ⟨hint ▸ (hR (-n)).mul ((((hint ▸ hB.continuousOn).mul (hR n)).add
      (continuousOn_scale.smul (hD' _))).add (hAc.mul (continuousOn_scale.smul (hD' _)))),
    W' * (N * W + W + M * W), fun x hx => ?_⟩
  have hx' : x ∈ openStrip := hint ▸ hx
  obtain ⟨hs0, -, -⟩ := scale_spec ({0, h} : Finset ℝ) x
  have hW0 := (norm_nonneg _).trans (hW x hx').1
  have hd : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖scale ({0, h} : Finset ℝ) x •
      fderivWithin ℝ (cornerRotation d n) strip x v‖ ≤ W := fun v hv => by
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx), norm_smul,
      Real.norm_of_nonneg hs0.le]
    exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_of_le_one_right (norm_nonneg _) hv)) hs0.le).trans (hW x hx').2
  refine (norm_mul_le _ _).trans (mul_le_mul (hW' x hx').1 ?_ (norm_nonneg _)
    ((norm_nonneg _).trans (hW' x hx').1))
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul (hN x hx) (hW x hx').1 (norm_nonneg _)
      ((norm_nonneg _).trans (hN x hx)))) (hd _ ?_))) ((norm_mul_le _ _).trans
        (mul_le_mul (hM x hx) (hd _ ?_) (norm_nonneg _) ((norm_nonneg _).trans (hM x hx)))))
  all_goals simp [Prod.norm_def]

/-- **The operator read in the rotation.** -/
theorem gaugeOperator_cornerRotation (hh : 1 / 5 ≤ h) (n : ℤ)
    {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hB : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B x) :
    gaugeOperator hh (isInvertibleGauge_cornerRotation hh d n) (rectangleFieldMap hh A B) =
      rectangleFieldMap hh (cornerRotatedStructure n A) (cornerRotatedTerm n A B) := by
  obtain ⟨hA', hB'⟩ := isPuncturedTerm_cornerRotated hh n hA hB
  refine gaugeOperator_rectangleFieldMap _ hA hB hA' hB' (fun x _ => ?_) fun x hx => ?_
  · rw [cornerRotatedStructure, ← mul_assoc, ← mul_assoc, (cornerRotation_neg_mul n x).2, one_mul]
  · rw [cornerRotatedTerm, ← mul_assoc, (cornerRotation_neg_mul n x).2, one_mul,
      fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1
        (interior_strip_eq_openStrip.symm ▸ hx))]

/-- Above `1/20` the rotated fields are those of the rotation across the strip. -/
theorem cornerRotated_above (n : ℤ) (L B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {x : ℝ × ℝ}
    (hx : x.1 ∈ Icc (0 : ℝ) 1) (ht : 1 / 20 < x.2) :
    cornerRotatedStructure n L x = rotatedStructure n L x ∧
      cornerRotatedTerm n L B x = rotatedTerm n B x := by
  have he : ∀ (m : ℤ) (y : ℝ × ℝ), 1 / 20 < y.2 → cornerRotation d m y = rotationField d m y :=
    fun m y hy => by
      rw [cornerRotation, (cornerAngle_far y).1 hy.le, zeroRotation_one_sub]
      rfl
  have hn : cornerRotation d n =ᶠ[𝓝[strip] x] rotationField d n :=
    eventually_of_mem (nhdsWithin_le_nhds ((isOpen_Ioi.preimage continuous_snd).mem_nhds ht))
      fun y hy => he n y hy
  obtain ⟨e₁, e₂⟩ := fderiv_rotationField (d := d) (n := n) hx
  have hd : fderivWithin ℝ (cornerRotation d n) strip x = fderiv ℝ (rotationField d n) x := by
    rw [hn.fderivWithin_eq (he n x ht)]
    exact fderivWithin_eq_fderiv (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) x
      ⟨hx, trivial⟩) ((contDiff_rotationField d n).differentiable (by simp) x)
  refine ⟨?_, ?_⟩
  · rw [cornerRotatedStructure, he _ _ ht, he _ _ ht]
    rfl
  · rw [cornerRotatedTerm, he _ _ ht, he _ _ ht, hd, e₁, e₂, rotatedTerm]
    simp only [rotationField, mul_zero, add_zero, mul_add, ← mul_assoc,
      (zeroRotation_neg_mul n x.1).1, one_mul]

/-- Below `-1/20` a term is not changed. -/
theorem cornerRotatedTerm_below (n : ℤ) (L B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {x : ℝ × ℝ}
    (ht : x.2 < -(1 / 20)) : cornerRotatedTerm n L B x = B x := by
  have he : ∀ (m : ℤ) (y : ℝ × ℝ), y.2 < -(1 / 20) → cornerRotation d m y = 1 := fun m y hy => by
    rw [cornerRotation, (cornerAngle_far y).2 hy.le, zeroRotation_edge _ (Or.inl rfl)]
    rfl
  have hn : cornerRotation d n =ᶠ[𝓝[strip] x] fun _ => 1 :=
    eventually_of_mem (nhdsWithin_le_nhds ((isOpen_Iio.preimage continuous_snd).mem_nhds ht))
      fun y hy => he n y hy
  rw [cornerRotatedTerm, he _ _ ht, he _ _ ht, hn.fderivWithin_eq (he n x ht)]
  simp

/-- **Near the origin**, read in its coordinate, a rotated term is the term rotated by the
abscissa there with the turns added. -/
theorem cornerPullTerm_cornerRotated (hh : 1 / 5 ≤ h) (n : ℤ) :
    ∃ T : ℝ, ∀ w : ℝ × ℝ, w.1 ∈ Icc (0 : ℝ) 1 → w.2 < T →
      ∀ L B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        (∀ v, L (holoMap (cornerInv 0) w) (L (holoMap (cornerInv 0) w) v) = -v) →
        cornerPullTerm 0 (fun q => cornerRotatedStructure n L q.2) (cornerRotatedTerm n L B) w =
          zeroRotation d (-n) w.1 * cornerPullTerm 0 (fun q => L q.2) B w *
              zeroRotation d n w.1 + diagI (shiftEnd (-n) (0 : Fin d → ℝ)) := by
  obtain ⟨R₀, hR₀, hR⟩ := exists_cornerInv_rectangle (h := h) (pos_of_fifth_le hh)
  obtain ⟨R, hR1, hsmall⟩ := exists_corner_small (ε := (1 / 80 : ℝ)) (by norm_num)
  refine ⟨-(max R₀ (R + 1)), fun w hw ht L B hL => ?_⟩
  obtain ⟨hm, hc, -⟩ := (hR w.1 hw w.2 (by linarith [le_max_left R₀ (R + 1)])).1
  set P := holoMap (cornerInv 0) w with hPdef
  have hPtri : P ∈ triangleStrip := (mem_triangleStrip_of_rectangleStrip hm).1
  have hPs : P.1 ^ 2 + P.2 ^ 2 < (1 / 40) ^ 2 := by
    have hs := hsmall P hPtri (by rw [hc]; linarith [le_max_right R₀ (R + 1)])
    nlinarith [abs_lt.1 ((norm_fst_le P).trans_lt hs), abs_lt.1 ((norm_snd_le P).trans_lt hs)]
  have he : ∀ (m : ℤ) (y : ℝ × ℝ), y.1 ^ 2 + y.2 ^ 2 < (1 / 40) ^ 2 →
      cornerRotation d m y = rotationField d m (cornerCoord y) := fun m y hy => by
    rw [cornerRotation, cornerAngle_near hy.le, zeroRotation_one_sub]
    rfl
  have hn : cornerRotation d n =ᶠ[𝓝[strip] P] rotationField d n ∘ cornerCoord :=
    eventually_of_mem (nhdsWithin_le_nhds ((isOpen_lt (f := fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2)
      (by fun_prop) continuous_const).mem_nhds hPs)) fun y hy => he n y hy
  set κ := cornerDeriv 0 (equivRealProdCLM.symm P) with hκdef
  have hd : fderivWithin ℝ (cornerRotation d n) strip P =
      (fderiv ℝ (rotationField d n) (cornerCoord P)).comp (planeMul κ) := by
    rw [hn.fderivWithin_eq (he n P hPs)]
    exact (((contDiff_rotationField d n).differentiable (by simp) _).hasFDerivAt
      |>.comp_hasFDerivWithinAt P (FarFloer.Signs.hasFDerivWithinAt_cornerCoord hPtri)).fderivWithin
        (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) P ⟨hPtri.1.1, trivial⟩)
  have hc1 : (cornerCoord P).1 = w.1 := by rw [hc]
  obtain ⟨e₁, e₂⟩ := fderiv_rotationField (d := d) (n := n) (x := cornerCoord P) (by rwa [hc1])
  have hlin : ∀ a b : ℝ, fderiv ℝ (rotationField d n) (cornerCoord P) (a, b) =
      a • (zeroRotation d n w.1 * diagI (shiftEnd (-n) (0 : Fin d → ℝ))) := fun a b => by
    have hsplit : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hsplit, map_add, map_smul, map_smul, e₁, e₂, hc1]
    exact add_eq_left.2 (smul_zero (A := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) b)
  have hne : κ ≠ 0 := by
    rw [rectangleStrip_eq] at hm
    refine div_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.2 fun e => hm.2 0 (by simp) ?_)
    simp [cornerSize, ← e]
  refine ContinuousLinearMap.ext fun v => ?_
  have hcancel := fun u => DFunLike.congr_fun (zeroRotation_neg_mul (d := d) n w.1).2 u
  have hcancel' := fun u => DFunLike.congr_fun (zeroRotation_neg_mul (d := d) n w.1).1 u
  simp only [mul_apply_eq_comp, one_apply_eq_self] at hcancel hcancel'
  have h10 : planeMul κ (1, 0) = (κ.re, κ.im) := by simp [planeMul_apply]
  have h01 : planeMul κ (0, 1) = (-κ.im, κ.re) := by simp [planeMul_apply]
  simp only [cornerPullTerm, ← hPdef, ← hκdef, cornerRotatedTerm, cornerRotatedStructure,
    he _ _ hPs, rotationField, hc1, hd, ContinuousLinearMap.comp_apply, h10, h01, hlin, add_apply,
    smul_apply, mul_apply_eq_comp, cornerFactor_apply, map_add, map_sub, map_smul, map_neg,
    hcancel, hcancel', hL]
  have hre : κ⁻¹.re * κ.re - κ⁻¹.im * κ.im = 1 := by
    rw [← Complex.mul_re, inv_mul_cancel₀ hne, Complex.one_re]
  have him : κ⁻¹.re * κ.im + κ⁻¹.im * κ.re = 0 := by
    rw [← Complex.mul_im, inv_mul_cancel₀ hne, Complex.one_im]
  match_scalars <;> linarith [hre, him]

/-- **The limits of rotated terms.** -/
theorem tendsto_cornerRotatedTerm_ends (hh : 1 / 5 ≤ h) (n : ℤ)
    {L B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {M : ℝ}
    (hL : ∀ j, ∀ᶠ w in 𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j,
      ‖L (rectangleEndLine h j w)‖ ≤ M)
    (hsq : ∀ᶠ w in 𝓟 (Icc (0 : ℝ) 1) ×ˢ atBot,
      ∀ v, L (holoMap (cornerInv 0) w) (L (holoMap (cornerInv 0) w) v) = -v)
    (hB : ∀ j, Tendsto (rectangleEndTerm h L B j) (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j)
      (𝓝 (diagI (φ j)))) (j : Fin 4) :
    Tendsto (rectangleEndTerm h (cornerRotatedStructure n L) (cornerRotatedTerm n L B) j)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j) (𝓝 (diagI (cornerRotatedEnds n φ j))) := by
  have key := tendsto_rotatedTerm_ends n hL hB
  fin_cases j
  · refine (hB 0).congr' (eventually_of_mem (prod_mem_prod (mem_principal_self _)
      (Iio_mem_atBot (-(1 / 20)))) fun w hw => ?_)
    exact (cornerRotatedTerm_below n L B (mem_Iio.1 hw.2)).symm
  · obtain ⟨T, hT⟩ := cornerPullTerm_cornerRotated (d := d) hh n
    obtain ⟨W, hW0, hle⟩ := exists_norm_zeroRotation_le d n
    show Tendsto _ (𝓟 (Icc (0 : ℝ) 1) ×ˢ atBot) (𝓝 (diagI (shiftEnd (-n) (φ 1))))
    have hB1 : Tendsto (cornerPullTerm 0 (fun q => L q.2) B) (𝓟 (Icc (0 : ℝ) 1) ×ˢ atBot)
        (𝓝 (diagI (φ 1))) := hB 1
    have hconj : Tendsto (fun w : ℝ × ℝ => zeroRotation d (-n) w.1 *
        cornerPullTerm 0 (fun q => L q.2) B w * zeroRotation d n w.1)
        (𝓟 (Icc (0 : ℝ) 1) ×ˢ atBot) (𝓝 (diagI (φ 1))) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
        norm_nonneg _) ?_ (by simpa using
          ((tendsto_iff_norm_sub_tendsto_zero.1 hB1).const_mul W).mul_const W))
      filter_upwards [tendsto_fst.eventually (mem_principal_self (Icc (0 : ℝ) 1))] with w hw
      obtain ⟨h₁, h₂⟩ := hle _ hw
      have e : zeroRotation d (-n) w.1 * cornerPullTerm 0 (fun q => L q.2) B w *
          zeroRotation d n w.1 - diagI (φ 1) = zeroRotation d (-n) w.1 *
            (cornerPullTerm 0 (fun q => L q.2) B w - diagI (φ 1)) * zeroRotation d n w.1 := by
        rw [mul_sub, sub_mul, rotated_diagI]
      rw [e]
      exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) h₁ (norm_nonneg _) (by positivity))
    have := hconj.add_const (diagI (shiftEnd (-n) (0 : Fin d → ℝ)))
    rw [diagI_add_shift] at this
    refine this.congr' ?_
    filter_upwards [hsq, prod_mem_prod (mem_principal_self (Icc (0 : ℝ) 1)) (Iio_mem_atBot T)]
      with w hw hwT
    exact (hT w hwT.1 hwT.2 L B hw).symm
  · obtain ⟨T, -, hT⟩ := exists_cornerInv_rectangle (h := h) (pos_of_fifth_le hh)
    obtain ⟨R, -, hR⟩ := exists_end_separation (h := h) (pos_of_fifth_le hh)
      (ε := (1 / 20 : ℝ)) (by norm_num)
    refine (key 2).congr' (eventually_of_mem (prod_mem_prod (mem_principal_self _)
      (Iio_mem_atBot (-max T R))) fun w hw => ?_)
    have hw2 : w.2 < -max T R := hw.2
    obtain ⟨hm, he, -⟩ := (hT w.1 hw.1 w.2 (by linarith [le_max_left T R])).2
    have h20 := ((hR _ hm).2 (by rw [he]; linarith [le_max_right T R])).1
    have h2 := abs_lt.1 ((norm_snd_le _).trans_lt h20)
    simp only [Prod.snd_add] at h2
    obtain ⟨e₁, e₂⟩ := cornerRotated_above n L B
      (x := holoMap (cornerInv h) w) (rectangleEndLine_abscissa h 2 hw.1) (by linarith)
    show cornerPullTerm h (fun q => rotatedStructure n L q.2) (rotatedTerm n B) w =
      cornerPullTerm h (fun q => cornerRotatedStructure n L q.2) (cornerRotatedTerm n L B) w
    simp only [cornerPullTerm, e₁, e₂]
  · refine (key 3).congr' (eventually_of_mem (prod_mem_prod (mem_principal_self _)
      (Ioi_mem_atTop (1 / 20))) fun w hw => ?_)
    exact ((cornerRotated_above n L B hw.1 (mem_Ioi.1 hw.2)).2).symm

/-- **Rotated potentials are potentials.** -/
theorem isRectanglePotential_cornerRotated (hh : 1 / 5 ≤ h) (n : ℤ)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsRectanglePotential h φ B) :
    IsRectanglePotential h (cornerRotatedEnds n φ)
      (cornerRotatedTerm n (fun _ => Gauge.mulI d) B) := by
  have hl := hB.hasEndLimits (pos_of_fifth_le hh).ne' (pure ())
  have hpure : ∀ {m : Filter (ℝ × ℝ)} {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {X : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      Tendsto (fun q : Unit × ℝ × ℝ => F q.2) ((pure () : Filter Unit) ×ˢ m) (𝓝 X) ↔
        Tendsto F m (𝓝 X) := fun {m F X} => by
    rw [pure_prod, tendsto_map'_iff]
    rfl
  have key := tendsto_cornerRotatedTerm_ends (φ := φ) hh n
    (L := fun _ => Gauge.mulI d) (B := B) (M := ‖Gauge.mulI d‖)
    (fun _ => Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ v => by simp [smul_smul]) fun j => by
      fin_cases j
      · simpa [rectangleEndTerm, rectangleEndFilter] using hpure.1 hl.bot
      · simpa [rectangleEndTerm, rectangleEndFilter] using hpure.1 hl.first
      · simpa [rectangleEndTerm, rectangleEndFilter] using hpure.1 hl.second
      · simpa [rectangleEndTerm, rectangleEndFilter] using hpure.1 hl.top
  simp only [cornerRotatedStructure_mulI] at key
  have hlim : HasEndLimits (fun _ : Unit => h) (cornerRotatedEnds n φ)
      (fun _ => cornerRotatedTerm n (fun _ => Gauge.mulI d) B) (pure ()) := by
    have h0 := key 0
    have h1 := key 1
    have h2 := key 2
    have h3 := key 3
    simp only [rectangleEndTerm, rectangleEndFilter, Matrix.cons_val] at h0 h1 h2 h3
    exact ⟨hpure.2 h3, hpure.2 h0, hpure.2 h1, hpure.2 h2⟩
  refine hlim.isRectanglePotential ?_
  have hR : ∀ m : ℤ, ContinuousOn (cornerRotation d m) (puncturedStrip ({0, h} : Finset ℝ)) :=
    fun m => (contDiffOn_cornerRotation m).continuousOn.mono puncturedStrip_subset_triangleStrip
  have hD := (continuousOn_fderivWithin_cornerRotation (d := d) n).mono
    (puncturedStrip_subset_triangleStrip (h := h))
  exact (hR (-n)).mul (((hB.continuousOn_term.mul (hR n)).add
    (hD.clm_apply continuousOn_const)).add (continuousOn_const.mul
      (hD.clm_apply continuousOn_const)))

/-- The operator of a potential read in the rotation is that of the rotated potential. -/
theorem gaugeOperator_cornerRotation_model (hh : 1 / 5 ≤ h) (n : ℤ)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsRectanglePotential h φ B) :
    gaugeOperator hh (isInvertibleGauge_cornerRotation hh d n) (rectangleModelMap hh B) =
      rectangleModelMap hh (cornerRotatedTerm n (fun _ => Gauge.mulI d) B) := by
  rw [← rectangleFieldMap_mulI hh B (hB.isPuncturedTerm hh),
    ← rectangleFieldMap_mulI hh _ ((isRectanglePotential_cornerRotated hh n hB).isPuncturedTerm hh),
    gaugeOperator_cornerRotation hh n (mulI_field_props d).1 (hB.isPuncturedTerm hh),
    cornerRotatedStructure_mulI]

end FloerTheory.RectangleSigns

end
