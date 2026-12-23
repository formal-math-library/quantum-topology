/-
A rotation of the first component by whole turns across the strip of a rectangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.GaugeMove
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Potential
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Insertion.Ends

/-!
# Whole turns across the strip

The field `(s, t) ↦ e^{-2πins}` of the first component is the identity on the edges and commutes
with the moves of the height, so it is an invertible gauge at every height.  Read in it a term
gets the angle `-2πn` added at both infinite ends and keeps its limits at the two punctures, so a
gauge with a shift at the upper end becomes one with the shift at the lower end.

## Main definitions

* `FloerTheory.RectangleSigns.rotationField`: the field.
* `FloerTheory.RectangleSigns.rotatedStructure`, `FloerTheory.RectangleSigns.rotatedTerm`: the fields
  of an operator read in it.

## Main results

* `FloerTheory.RectangleSigns.gaugeOperator_rotation`: the operator read in the field.
* `FloerTheory.RectangleSigns.tendsto_rotatedTerm_ends`: **the limits of rotated terms**.
* `FloerTheory.RectangleSigns.isRectanglePotential_rotated`: rotated potentials are potentials.
-/

open Complex Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Punctured
open scoped Real ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {n : ℤ} {φ : Fin 4 → Fin d → ℝ}

/-- The first component rotated by `n` whole turns across the strip. -/
def rotationField (d : ℕ) (n : ℤ) (x : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  zeroRotation d n x.1

/-- A field of structures read in the rotation. -/
def rotatedStructure (n : ℤ) (L : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  zeroRotation d (-n) x.1 * L x * zeroRotation d n x.1

/-- A term of order zero read in the rotation. -/
def rotatedTerm (n : ℤ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  zeroRotation d (-n) x.1 * B x * zeroRotation d n x.1 + diagI (shiftEnd (-n) (0 : Fin d → ℝ))

/-- The ends of rotated terms. -/
def rotatedEnds (n : ℤ) (φ : Fin 4 → Fin d → ℝ) : Fin 4 → Fin d → ℝ :=
  ![shiftEnd (-n) (φ 0), φ 1, φ 2, shiftEnd (-n) (φ 3)]

/-- Rotated generic ends are generic. -/
theorem isGenericEnds_rotatedEnds (n : ℤ) (hφ : IsGenericEnds φ) :
    IsGenericEnds (rotatedEnds n φ) := by
  intro i
  fin_cases i
  exacts [isGeneric_shiftEnd _ (hφ 0), hφ 1, hφ 2, isGeneric_shiftEnd _ (hφ 3)]

/-- The rotation is smooth. -/
theorem contDiff_rotationField (d : ℕ) (n : ℤ) : ContDiff ℝ ∞ (rotationField d n) :=
  (TR.contDiff_endRotation _).comp contDiff_fst

/-- Its inverse. -/
theorem inverse_rotationField (d : ℕ) (n : ℤ) :
    (fun x => Ring.inverse (rotationField d n x)) = rotationField d (-n) :=
  funext fun _ => inverse_zeroRotation n _

/-- Two opposite rotations cancel. -/
theorem zeroRotation_neg_mul (n : ℤ) (s : ℝ) :
    zeroRotation d (-n) s * zeroRotation d n s = 1 ∧
      zeroRotation d n s * zeroRotation d (-n) s = 1 := by
  simp only [zeroRotation_mul, neg_add_cancel, add_neg_cancel, zeroRotation_zero, and_self]

/-- The rotations are bounded over the interval. -/
theorem exists_norm_zeroRotation_le (d : ℕ) (n : ℤ) :
    ∃ B, 0 ≤ B ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ‖zeroRotation d n s‖ ≤ B ∧ ‖zeroRotation d (-n) s‖ ≤ B := by
  have hc : ∀ m : ℤ, ContinuousOn (zeroRotation d m) (Icc (0 : ℝ) 1) := fun m =>
    (TR.contDiff_endRotation (n := 1) _).continuous.continuousOn
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc n)
  obtain ⟨A', hA'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc (-n))
  exact ⟨max 0 (max A A'), le_max_left _ _, fun s hs =>
    ⟨(hA s hs).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hA' s hs).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

/-- The rotation changes frames of sections. -/
theorem isScaledGauge_rotationField (C : Finset ℝ) (d : ℕ) (n : ℤ) :
    IsScaledGauge C (rotationField d n) := by
  obtain ⟨B, hB, hle⟩ := exists_norm_zeroRotation_le d n
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((contDiff_rotationField d n).continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const : Continuous fun s : ℝ => (s, (0 : ℝ)))).continuousOn
    (s := Icc (0 : ℝ) 1)
  refine ⟨(contDiff_rotationField d n).contDiffOn, ⟨max B M, fun x hx => ?_⟩,
    fun x _ he v hv => ?_⟩
  · have hs : x.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx.1
    refine ⟨(hle _ hs).1.trans (le_max_left _ _), ?_⟩
    obtain ⟨hs0, hs1, -⟩ := scale_spec C x
    have hd : fderiv ℝ (rotationField d n) x = fderiv ℝ (rotationField d n) (x.1, 0) := by
      have hg : ∀ y : ℝ × ℝ, HasFDerivAt (rotationField d n)
          ((fderiv ℝ (zeroRotation d n) y.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) y := fun y =>
        (((TR.contDiff_endRotation (n := 1) _).differentiable (by simp) y.1).hasFDerivAt).comp y
          hasFDerivAt_fst
      rw [(hg x).fderiv, (hg _).fderiv]
    rw [hd]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans
      ((hM x.1 hs).trans (le_max_right _ _))
  · simpa [rotationField, zeroRotation_edge n he] using hv

/-- **The rotation is an invertible gauge** at every height. -/
theorem isInvertibleGauge_rotationField (h : ℝ) (d : ℕ) (n : ℤ) :
    IsInvertibleGauge h (rotationField d n) :=
  ⟨isScaledGauge_rotationField _ d n,
    inverse_rotationField d n ▸ isScaledGauge_rotationField _ d (-n),
    fun _ _ => isUnit_zeroRotation n _⟩

/-- The derivatives of the rotation in the two directions. -/
theorem fderiv_rotationField {x : ℝ × ℝ} (hx : x.1 ∈ Icc (0 : ℝ) 1) :
    fderiv ℝ (rotationField d n) x (1, 0) =
        zeroRotation d n x.1 * diagI (shiftEnd (-n) (0 : Fin d → ℝ)) ∧
      fderiv ℝ (rotationField d n) x (0, 1) = 0 := by
  have hr : HasDerivAt (zeroRotation d n) (deriv (zeroRotation d n) x.1) x.1 :=
    ((TR.contDiff_endRotation (n := 1) _).differentiable (by simp) _).hasDerivAt
  have he : deriv (zeroRotation d n) x.1 =
      zeroRotation d n x.1 * diagI (shiftEnd (-n) (0 : Fin d → ℝ)) := by
    rw [← hr.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one _ hx),
      derivWithin_zeroRotation n hx, (commute_zeroRotation_diagI n x.1 _).eq]
  rw [show fderiv ℝ (rotationField d n) x = _ from
    (hr.hasFDerivAt.comp x hasFDerivAt_fst).fderiv]
  simp [he]

/-- Rotated fields of an operator are bounded. -/
theorem isPuncturedTerm_rotated (n : ℤ) {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hB : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B x) :
    (IsPuncturedTerm fun x => rotatedStructure n A x - Gauge.mulI d) ∧
      IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • rotatedTerm n B x := by
  obtain ⟨W, hW, hle⟩ := exists_norm_zeroRotation_le d n
  have hc : ∀ m : ℤ, ContinuousOn (fun x : ℝ × ℝ => zeroRotation d m x.1) (interior strip) :=
    fun m => (contDiff_rotationField d m).continuous.continuousOn
  have hmem : ∀ x ∈ interior (strip : Set (ℝ × ℝ)), x.1 ∈ Icc (0 : ℝ) 1 := fun x hx =>
    (interior_subset hx).1
  have hconj : ∀ (X : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) {x : ℝ × ℝ}, x ∈ interior strip →
      ‖zeroRotation d (-n) x.1 * X * zeroRotation d n x.1‖ ≤ W * ‖X‖ * W := fun X x hx => by
    obtain ⟨h₁, h₂⟩ := hle _ (hmem x hx)
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) h₁ (norm_nonneg _) (by positivity))
  have hAc : ContinuousOn A (interior strip) :=
    (hA.continuousOn.add continuousOn_const).congr fun x _ => (sub_add_cancel _ _).symm
  obtain ⟨M, hM⟩ := exists_norm_le_of_isPuncturedTerm hA
  obtain ⟨N, hN⟩ := hB.bounded
  refine ⟨⟨(((hc (-n)).mul hAc).mul (hc n)).sub continuousOn_const,
    W * M * W + ‖Gauge.mulI d‖, fun x hx => (norm_sub_le _ _).trans (add_le_add
      ((hconj _ hx).trans (by gcongr; exact hM x hx)) le_rfl)⟩, ?_⟩
  have he : ∀ x, scale ({0, h} : Finset ℝ) x • rotatedTerm n B x =
      zeroRotation d (-n) x.1 * (scale ({0, h} : Finset ℝ) x • B x) * zeroRotation d n x.1 +
        scale ({0, h} : Finset ℝ) x • diagI (shiftEnd (-n) (0 : Fin d → ℝ)) := fun x => by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [rotatedTerm, smul_add]
  simp only [he]
  refine ⟨?_, W * N * W + ‖diagI (shiftEnd (-n) (0 : Fin d → ℝ))‖, fun x hx => ?_⟩
  · exact (((hc (-n)).mul hB.continuousOn).mul (hc n)).add
      ((interior_strip_eq_openStrip ▸ continuousOn_scale).smul continuousOn_const)
  · obtain ⟨hs0, hs1, -⟩ := scale_spec ({0, h} : Finset ℝ) x
    refine (norm_add_le _ _).trans (add_le_add ((hconj _ hx).trans (by gcongr; exact hN x hx)) ?_)
    rw [norm_smul, Real.norm_of_nonneg hs0.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1

/-- **The operator read in the rotation.** -/
theorem gaugeOperator_rotation (hh : 1 / 5 ≤ h) (n : ℤ)
    {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hB : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B x) :
    gaugeOperator hh (isInvertibleGauge_rotationField h d n) (rectangleFieldMap hh A B) =
      rectangleFieldMap hh (rotatedStructure n A) (rotatedTerm n B) := by
  obtain ⟨hA', hB'⟩ := isPuncturedTerm_rotated n hA hB
  refine ContinuousLinearMap.ext fun ξ => ?_
  refine (gaugeFields hh (isInvertibleGauge_rotationField h d n)).symm_apply_eq.2 ?_
  refine Lp.ext ?_
  filter_upwards [coeFn_rectangleFieldMap hA hB
      (gaugeSections hh (isInvertibleGauge_rotationField h d n) ξ),
    coeFn_gaugeSections hh (isInvertibleGauge_rotationField h d n) ξ,
    coeFn_gaugeFields hh (isInvertibleGauge_rotationField h d n)
      (rectangleFieldMap hh (rotatedStructure n A) (rotatedTerm n B) ξ),
    coeFn_rectangleFieldMap hA' hB' ξ, ae_mem_interior ({0, h} : Finset ℝ)] with x h₁ h₂ h₃ h₄ hx
  show rectangleFieldMap hh A B (gaugeSections hh _ ξ) x = _
  rw [h₁, h₂, h₃, h₄]
  obtain ⟨e₁, e₂⟩ := fderiv_rotationField (d := d) (n := n) (interior_subset hx).1
  have hcancel := fun v => DFunLike.congr_fun (zeroRotation_neg_mul (d := d) n x.1).2 v
  simp only [mul_apply_eq_comp, one_apply_eq_self] at hcancel
  simp only [gaugeField, CR.gaugeJet_apply, e₁, e₂, rotatedStructure, rotatedTerm, rotationField,
    add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul, hcancel, zero_apply,
    smul_zero, add_zero, smul_add]
  abel

/-- The structure `i` is fixed by the rotations. -/
theorem rotatedStructure_mulI (n : ℤ) :
    rotatedStructure (d := d) n (fun _ => Gauge.mulI d) = fun _ => Gauge.mulI d :=
  funext fun x => by
    refine ContinuousLinearMap.ext fun v => ?_
    have := DFunLike.congr_fun (zeroRotation_neg_mul (d := d) n x.1).1 v
    simp only [mul_apply_eq_comp, one_apply_eq_self] at this
    simp only [rotatedStructure, mul_apply_eq_comp, Gauge.mulI_apply]
    rw [show zeroRotation d (-n) x.1 (Complex.I • zeroRotation d n x.1 v) =
      Complex.I • zeroRotation d (-n) x.1 (zeroRotation d n x.1 v) by
        funext i
        simp only [zeroRotation_apply, Pi.smul_apply, smul_eq_mul]
        split <;> ring, this]

/-- Commuting rotations. -/
theorem rotated_diagI (n : ℤ) (s : ℝ) (a : Fin d → ℝ) :
    zeroRotation d (-n) s * diagI a * zeroRotation d n s = diagI a := by
  rw [mul_assoc, ← (commute_zeroRotation_diagI n s a).eq, ← mul_assoc,
    (zeroRotation_neg_mul n s).1, one_mul]

/-- A shift adds its turns. -/
theorem diagI_add_shift (n : ℤ) (a : Fin d → ℝ) :
    diagI a + diagI (shiftEnd n (0 : Fin d → ℝ)) = diagI (shiftEnd n a) := by
  ext v i
  simp only [diagI, add_apply, Pi.add_apply, CR.diagTerm_apply, shiftEnd]
  split <;> simp <;> ring

/-- The rate at a puncture deep in its end. -/
theorem tendsto_inv_cornerDeriv_line (c : ℝ) :
    Tendsto (fun w : ℝ × ℝ => (cornerDeriv c (equivRealProdCLM.symm (holoMap (cornerInv c) w)))⁻¹)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ atBot) (𝓝 0) := by
  have hn : ∀ w : ℝ × ℝ, ‖cexp (-(π * I * equivRealProdCLM.symm w))‖ = Real.exp (π * w.2) :=
    fun w => by simp [Complex.norm_exp, equivRealProdCLM_symm_apply]
  have hu : Tendsto (fun w : ℝ × ℝ => cexp (-(π * I * equivRealProdCLM.symm w)))
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ atBot) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [hn, Real.tendsto_exp_comp_nhds_zero]
    exact (tendsto_const_mul_atBot_of_pos Real.pi_pos).2 tendsto_snd
  have h := hu.div (hu.const_sub (1 : ℂ)) (by simp)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [hu.eventually_ne (zero_ne_one (α := ℂ))] with w hw
  rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerDeriv, cornerExp_cornerInv hw,
    sub_sub_cancel, inv_div]
  rfl

/-- The abscissas of the points in the ends. -/
theorem rectangleEndLine_abscissa (h : ℝ) (j : Fin 4) {w : ℝ × ℝ} (hw : w.1 ∈ Icc (0 : ℝ) 1) :
    (rectangleEndLine h j w).1 ∈ Icc (0 : ℝ) 1 := by
  have hc : ∀ c : ℝ, (holoMap (cornerInv c) w).1 ∈ Icc (0 : ℝ) 1 := fun c => by
    simpa [holoMap, equivRealProdCLM_apply] using
      (re_cornerInv (c := c) (w := equivRealProdCLM.symm w)
        (by simpa [equivRealProdCLM_symm_apply] using hw)).1
  fin_cases j <;> first | exact hw | exact hc _

/-- **The limits of rotated terms.** -/
theorem tendsto_rotatedTerm_ends (n : ℤ) {L B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {M : ℝ}
    (hL : ∀ j, ∀ᶠ w in 𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j,
      ‖L (rectangleEndLine h j w)‖ ≤ M)
    (hB : ∀ j, Tendsto (rectangleEndTerm h L B j) (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j)
      (𝓝 (diagI (φ j)))) (j : Fin 4) :
    Tendsto (rectangleEndTerm h (rotatedStructure n L) (rotatedTerm n B) j)
      (𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j) (𝓝 (diagI (rotatedEnds n φ j))) := by
  obtain ⟨W, hW, hle⟩ := exists_norm_zeroRotation_le d n
  set m := 𝓟 (Icc (0 : ℝ) 1) ×ˢ rectangleEndFilter j
  have hs : ∀ᶠ w : ℝ × ℝ in m, w.1 ∈ Icc (0 : ℝ) 1 :=
    tendsto_fst.eventually (mem_principal_self _)
  set c : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := diagI (shiftEnd (-n) (0 : Fin d → ℝ))
  have hconj : ∀ (a : ℝ × ℝ → ℝ), (∀ᶠ w in m, a w ∈ Icc (0 : ℝ) 1) → Tendsto (fun w =>
      zeroRotation d (-n) (a w) * rectangleEndTerm h L B j w * zeroRotation d n (a w)) m
      (𝓝 (diagI (φ j))) := fun a ha => by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ (by simpa using
        ((tendsto_iff_norm_sub_tendsto_zero.1 (hB j)).const_mul W).mul_const W))
    filter_upwards [ha] with w hw
    obtain ⟨h₁, h₂⟩ := hle _ hw
    have e : zeroRotation d (-n) (a w) * rectangleEndTerm h L B j w * zeroRotation d n (a w) -
        diagI (φ j) = zeroRotation d (-n) (a w) * (rectangleEndTerm h L B j w - diagI (φ j)) *
          zeroRotation d n (a w) := by rw [mul_sub, sub_mul, rotated_diagI]
    rw [e]
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) h₁ (norm_nonneg _) (by positivity))
  have hcorner : ∀ (e : ℝ), (∀ w, rectangleEndLine h j w = holoMap (cornerInv e) w) →
      rectangleEndFilter j = atBot →
      (∀ L' B', rectangleEndTerm (d := d) h L' B' j = cornerPullTerm e (fun q => L' q.2) B') →
      Tendsto (rectangleEndTerm h (rotatedStructure n L) (rotatedTerm n B) j) m
        (𝓝 (diagI (φ j))) := fun e hline hfil hterm => by
    set a : ℝ × ℝ → ℝ := fun w => (holoMap (cornerInv e) w).1
    have ha : ∀ᶠ w in m, a w ∈ Icc (0 : ℝ) 1 := hs.mono fun w hw => by
      simpa only [hline w] using rectangleEndLine_abscissa h j hw
    set ρ : ℝ × ℝ → ℂ := fun w =>
      (cornerDeriv e (equivRealProdCLM.symm (holoMap (cornerInv e) w)))⁻¹
    have hρ : Tendsto ρ m (𝓝 0) := by
      simp only [m, hfil]
      exact tendsto_inv_cornerDeriv_line e
    have hsmall : Tendsto (fun w => (conjAction (rotatedStructure n L (rectangleEndLine h j w))
        (ρ w)).comp c) m (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using
        (hρ.norm.mul_const (1 + W * M * W)).mul_const ‖c‖)
      filter_upwards [hL j, hs] with w hw hw'
      obtain ⟨h₁, h₂⟩ := hle _ (rectangleEndLine_abscissa h j hw')
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_conjAction_le _ _).trans ?_) (norm_nonneg _))
      refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (norm_nonneg _)
      exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
        (mul_le_mul h₂ hw (norm_nonneg _) hW)) h₁ (norm_nonneg _)
        (mul_nonneg hW ((norm_nonneg _).trans hw)))
    have := (hconj a ha).add hsmall
    rw [add_zero] at this
    refine this.congr fun w => ?_
    simp only [hterm, hline, ρ, a]
    refine ContinuousLinearMap.ext fun v => ?_
    have hcancel := fun u => DFunLike.congr_fun
      (zeroRotation_neg_mul (d := d) n (holoMap (cornerInv e) w).1).2 u
    simp only [mul_apply_eq_comp, one_apply_eq_self] at hcancel
    simp only [cornerPullTerm, rotatedTerm, rotatedStructure, add_apply, mul_apply_eq_comp,
      ContinuousLinearMap.comp_apply, cornerFactor_apply, conjAction_apply, map_add, map_sub,
      map_smul, hcancel, c]
  have hinf : (∀ L' B', rectangleEndTerm (d := d) h L' B' j = B') →
      Tendsto (rectangleEndTerm h (rotatedStructure n L) (rotatedTerm n B) j) m
        (𝓝 (diagI (shiftEnd (-n) (φ j)))) := fun hterm => by
    have := (hconj (fun w => w.1) hs).add_const c
    rw [diagI_add_shift] at this
    simp only [hterm] at this ⊢
    exact this
  fin_cases j
  · exact hinf fun _ _ => rfl
  · exact hcorner 0 (fun _ => rfl) rfl fun _ _ => rfl
  · exact hcorner h (fun _ => rfl) rfl fun _ _ => rfl
  · exact hinf fun _ _ => rfl

/-- **Rotated potentials are potentials.** -/
theorem isRectanglePotential_rotated (hh : h ≠ 0) (n : ℤ)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsRectanglePotential h φ B) :
    IsRectanglePotential h (rotatedEnds n φ) (rotatedTerm n B) := by
  have hl := hB.hasEndLimits hh (pure ())
  have hpure : ∀ {m : Filter (ℝ × ℝ)} {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {X : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      Tendsto (fun q : Unit × ℝ × ℝ => F q.2) ((pure () : Filter Unit) ×ˢ m) (𝓝 X) ↔
        Tendsto F m (𝓝 X) := fun {m F X} => by
    rw [pure_prod, tendsto_map'_iff]
    rfl
  have key := tendsto_rotatedTerm_ends (h := h) (φ := φ) n
    (L := fun _ => Gauge.mulI d) (B := B) (M := ‖Gauge.mulI d‖)
    (fun _ => Eventually.of_forall fun _ => le_rfl) fun j => by
      fin_cases j
      · simpa [rectangleEndTerm, rectangleEndFilter] using hpure.1 hl.bot
      · simpa [rectangleEndTerm, rectangleEndFilter] using hpure.1 hl.first
      · simpa [rectangleEndTerm, rectangleEndFilter] using hpure.1 hl.second
      · simpa [rectangleEndTerm, rectangleEndFilter] using hpure.1 hl.top
  simp only [rotatedStructure_mulI] at key
  have hlim : HasEndLimits (fun _ : Unit => h) (rotatedEnds n φ) (fun _ => rotatedTerm n B)
      (pure ()) := by
    have h0 := key 0
    have h1 := key 1
    have h2 := key 2
    have h3 := key 3
    simp only [rectangleEndTerm, rectangleEndFilter, Matrix.cons_val] at h0 h1 h2 h3
    exact ⟨hpure.2 h3, hpure.2 h0, hpure.2 h1, hpure.2 h2⟩
  refine hlim.isRectanglePotential ?_
  exact ((((contDiff_rotationField d (-n)).continuous.continuousOn).mul hB.continuousOn_term).mul
    (contDiff_rotationField d n).continuous.continuousOn).add continuousOn_const

/-- The operator of a potential read in the rotation is that of the rotated potential. -/
theorem gaugeOperator_rotation_model (hh : 1 / 5 ≤ h) (n : ℤ)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hB : IsRectanglePotential h φ B) :
    gaugeOperator hh (isInvertibleGauge_rotationField h d n) (rectangleModelMap hh B) =
      rectangleModelMap hh (rotatedTerm n B) := by
  have hh0 : h ≠ 0 := by linarith
  rw [← rectangleFieldMap_mulI hh B (hB.isPuncturedTerm hh),
    ← rectangleFieldMap_mulI hh _ ((isRectanglePotential_rotated hh0 n hB).isPuncturedTerm hh),
    gaugeOperator_rotation hh n (mulI_field_props d).1 (hB.isPuncturedTerm hh),
    rotatedStructure_mulI]

end FloerTheory.RectangleSigns

end
