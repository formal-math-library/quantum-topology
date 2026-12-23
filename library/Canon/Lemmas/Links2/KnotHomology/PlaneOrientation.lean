/-
Coherent orientations for the real axis and the punctured unit circle in the plane.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon

/-!
# Orientations for the bigon of the plane

The real axis and the unit circle without the point `-i` are framed curves in the plane, so the
standard complex structure has coherent systems of orientations for them.

## Main result

* `Published2.KnotHomologyLemmas.nonempty_coherentOrientation_plane`: they exist.
-/

open Set HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis FloerAnalysis.Orientation

open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace Published2.KnotHomologyLemmas

private theorem mem_circle {x : Fin 1 → ℂ} (hx : x ∈ puncturedCircleTorus) :
    ‖x 0‖ = 1 ∧ x 0 ≠ -Complex.I := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact hp 0

private theorem mem_axis {x : Fin 1 → ℂ} (hx : x ∈ realAxisTorus) : (x 0).im = 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  exact hp 0

private theorem crossing {x : Fin 1 → ℂ} (hx : x ∈ realAxisTorus ∩ puncturedCircleTorus) :
    x 0 = 1 ∨ x 0 = -1 := by
  have h1 := (mem_circle hx.2).1
  have h2 : x 0 = ((x 0).re : ℂ) := Complex.ext rfl (by simpa using mem_axis hx.1)
  rw [h2, Complex.norm_real, Real.norm_eq_abs] at h1
  rcases eq_or_eq_neg_of_abs_eq h1 with h | h
  · exact Or.inl (by rw [h2, h, Complex.ofReal_one])
  · exact Or.inr (by rw [h2, h, Complex.ofReal_neg, Complex.ofReal_one])

private theorem eq_single (x : Fin 1 → ℂ) : x = single (x 0) :=
  funext fun k => by rw [Subsingleton.elim k 0]; rfl

/-- The real axis with the frame `1` and the punctured circle with the frame `i z` at `z`. -/
private def planeFraming : FramedTori (d := 1) realAxisTorus puncturedCircleTorus where
  frameα _ := ContinuousLinearMap.id ℂ _
  frameβ x := (Complex.I * x 0) • ContinuousLinearMap.id ℂ _
  angle x _ := -(x 0).re * (π / 2)
  bijective_α _ _ := Function.bijective_id
  bijective_β x hx := by
    have h : Complex.I * x 0 ≠ 0 := mul_ne_zero Complex.I_ne_zero fun h => by
      have := (mem_circle hx).1
      rw [h, norm_zero] at this
      exact zero_ne_one this
    exact ⟨fun v w e => smul_right_injective _ h e, fun v =>
      ⟨(Complex.I * x 0)⁻¹ • v, smul_inv_smul₀ h v⟩⟩
  image_α x hx := by
    rw [eq_single x, tangentVectors_realAxisTorus (mem_axis hx)]
    ext v
    simp [realVectors]
  image_β x hx := by
    have h : x 0 * conj (x 0) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (mem_circle hx).1]
      simp
    rw [eq_single x, tangentVectors_puncturedCircleTorus (mem_circle hx).1 (mem_circle hx).2]
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      change (Complex.I * x 0 * v 0 * conj (x 0)).re = 0
      rw [show Complex.I * x 0 * v 0 * conj (x 0) = Complex.I * v 0 by
        linear_combination Complex.I * v 0 * h]
      simpa using hv 0
    · intro hw
      refine ⟨fun _ => -Complex.I * (w 0 * conj (x 0)), fun _ => ?_, funext fun k => ?_⟩
      · have hw' : (w 0 * conj (x 0)).re = 0 := hw
        rw [Complex.mul_im, hw']
        simp
      · rw [Subsingleton.elim k 0]
        change Complex.I * x 0 * (-Complex.I * (w 0 * conj (x 0))) = w 0
        linear_combination w 0 * h - x 0 * w 0 * conj (x 0) * Complex.I_mul_I
  smooth_α γ s hγ _ v b hb := by
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨hγ b hb, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffWithinAt_const
  smooth_β γ s hγ _ v b hb := by
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨hγ b hb, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffWithinAt_iff_contDiffWithinAt.2
      (((contDiff_const.mul (contDiff_apply ℝ ℂ (0 : Fin 1))).smul
        (contDiff_const (c := v))).contDiffAt.comp_contDiffWithinAt b
          (contMDiffWithinAt_iff_contDiffWithinAt.1 (hγ b hb)))
  isGeneric x hx k n h := by
    have hn : (2 * n + 1 : ℤ) = 0 ∨ (2 * n - 1 : ℤ) = 0 := by
      rcases crossing hx with e | e <;> simp [e] at h <;> field_simp at h
      · exact Or.inl (by exact_mod_cast (by linarith : (2 * n + 1 : ℝ) = 0))
      · exact Or.inr (by exact_mod_cast (by linarith : (2 * n - 1 : ℝ) = 0))
    omega
  rotation x hx v := by
    have he : Complex.exp ((π : ℂ) / 2 * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
    funext k
    rcases crossing hx with e | e <;>
      simp [e, neg_mul, Complex.exp_neg, he, ← mul_assoc]

private theorem extendsLocally_planeFraming : planeFraming.ExtendsLocally := by
  have h : ∀ (T : Set (Fin 1 → ℂ)) (g : (Fin 1 → ℂ) → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)),
      ContDiff ℝ ∞ (fun x => (g x).restrictScalars ℝ) → ExtendsLocallyAlong T g :=
    fun T g hg x _ => by
    refine ⟨univ, isOpen_univ, mem_univ _, by simp [chartAt_self_eq],
      fun y => (g y).restrictScalars ℝ,
      hg.contDiffOn, fun z _ => ContinuousLinearMap.ext fun v => ?_⟩
    simp [chartDeriv, chartAt_self_eq]
    rfl
  refine ⟨h _ (fun _ => ContinuousLinearMap.id ℂ _) contDiff_const, h _ _ ?_⟩
  refine contDiff_clm_apply_iff.2 fun v => ?_
  exact (contDiff_const.mul (contDiff_apply ℝ ℂ (0 : Fin 1))).smul contDiff_const

private theorem isTamedPath_standardStructure :
    IsTamedPath realAxisTorus puncturedCircleTorus
      (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) := by
  have hone : ∀ v w : Fin 1 → ℂ, standardForm 1 v w = inner ℝ (Complex.I * v 0) (w 0) :=
    fun v w => by simp [standardForm]
  refine ⟨isAlmostComplexPath_standardStructure, fun x => ⟨standardForm 1,
    isTamingForm_standardForm 1, fun s _ v hv => (isTamingForm_standardForm 1).pos v hv,
    fun hx v hv w hw => ?_, fun hx v hv w hw => ?_⟩⟩
  · rw [eq_single x, tangentVectors_realAxisTorus (mem_axis hx)] at hv hw
    simp [hone, Complex.inner, mem_ofPred.1 hv, mem_ofPred.1 hw]
  · rw [eq_single x, tangentVectors_puncturedCircleTorus (mem_circle hx).1 (mem_circle hx).2]
      at hv hw
    have h : (x 0).re * (x 0).re + (x 0).im * (x 0).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, (mem_circle hx).1, one_pow]
    have hv' : (v 0 * conj (x 0)).re = 0 := hv
    have hw' : (w 0 * conj (x 0)).re = 0 := hw
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hv' hw'
    rw [hone, Complex.inner]
    simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    linear_combination (x 0).re * ((w 0).im * hv' - (v 0).im * hw') +
      (x 0).im * ((v 0).re * hw' - (w 0).re * hv') - ((v 0).re * (w 0).im - (v 0).im * (w 0).re) * h

/-- **Coherent systems of orientations exist** for the real axis and the punctured unit circle, with
the standard complex structure of the plane. -/
theorem nonempty_coherentOrientation_plane :
    Nonempty (CoherentOrientation
      ({standardStructure} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)))
      realAxisTorus puncturedCircleTorus) :=
  nonempty_coherentOrientation extendsLocally_planeFraming
    fun _ hJ => hJ ▸ isTamedPath_standardStructure

end Published2.KnotHomologyLemmas
