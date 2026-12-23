/-
Coherent orientations for the real axis and the unit circle in the plane.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.HeegaardFloer.BigonDifferential

/-!
# Coherent orientations for the real axis and the unit circle

In the plane, the first symmetric product of itself, the real axis and the unit circle without the
point `-i` are framed by `1` and by `i z`.  So they have coherent systems of orientations for the
standard complex structure.

## Main results

* `Published2.HatFloer.nonempty_coherentOrientation_plane`: such systems exist.
* `Published2.HatFloer.exists_signedDifferential_plane`: the differential for any of them, which
  counts the bigon from `-1` to `1`.
-/

open Set HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.HatFloer

/-- The frame `v ↦ i z v` at the point `z`. -/
def circleFrame (x : Fin 1 → ℂ) : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) :=
  (Complex.I * x 0) • ContinuousLinearMap.id ℂ _

theorem circleFrame_apply (x v : Fin 1 → ℂ) : circleFrame x v = (Complex.I * x 0) • v := rfl

theorem mem_realAxisTorus {x : Fin 1 → ℂ} : x ∈ realAxisTorus ↔ (x 0).im = 0 := by
  rw [realAxisTorus, torus_eq]
  simp

theorem mem_puncturedCircleTorus {x : Fin 1 → ℂ} :
    x ∈ puncturedCircleTorus ↔ ‖x 0‖ = 1 ∧ x 0 ≠ -Complex.I := by
  rw [puncturedCircleTorus, torus_eq]
  simp

theorem single_apply_zero (x : Fin 1 → ℂ) : single (x 0) = x := by
  funext k
  simp [Subsingleton.elim k 0]

theorem frame_ne_zero {x : Fin 1 → ℂ} (hx : x ∈ puncturedCircleTorus) : Complex.I * x 0 ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (norm_ne_zero_iff.1 ((mem_puncturedCircleTorus.1 hx).1 ▸ one_ne_zero))

theorem conj_mul_self {x : Fin 1 → ℂ} (hx : x ∈ puncturedCircleTorus) :
    x 0 * starRingEnd ℂ (x 0) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (mem_puncturedCircleTorus.1 hx).1]
  simp

theorem contDiff_circleFrame : ContDiff ℝ ∞ fun x => (circleFrame x).restrictScalars ℝ := by
  refine contDiff_clm_apply_iff.2 fun v => ?_
  simp only [ContinuousLinearMap.coe_restrictScalars', circleFrame_apply]
  exact (contDiff_const.mul (contDiff_apply ℝ ℂ (0 : Fin 1))).smul contDiff_const

/-- The real axis and the circle with their frames. -/
def framing : FramedTori (d := 1) realAxisTorus puncturedCircleTorus where
  frameα _ := ContinuousLinearMap.id ℂ _
  frameβ := circleFrame
  angle x _ := -(x 0).re * (π / 2)
  bijective_α _ _ := Function.bijective_id
  bijective_β x hx := ⟨fun v w h => smul_right_injective _ (frame_ne_zero hx) h,
    fun v => ⟨(Complex.I * x 0)⁻¹ • v, smul_inv_smul₀ (frame_ne_zero hx) v⟩⟩
  image_α x hx := by
    rw [← single_apply_zero x, tangentVectors_realAxisTorus (mem_realAxisTorus.1 hx)]
    ext v
    simp [realVectors]
  image_β x hx := by
    rw [← single_apply_zero x, tangentVectors_puncturedCircleTorus (mem_puncturedCircleTorus.1 hx).1
      (mem_puncturedCircleTorus.1 hx).2]
    refine (scalarMul_image_realVectors (frame_ne_zero hx)).trans ?_
    have h : (Complex.I * x 0)⁻¹ = -Complex.I * starRingEnd ℂ (x 0) := by
      refine inv_eq_of_mul_eq_one_right ?_
      have := conj_mul_self hx
      linear_combination this - (x 0 * starRingEnd ℂ (x 0)) * Complex.I_mul_I
    ext w
    rw [h, mem_ofPred, mem_ofPred, neg_mul, neg_mul, mul_assoc, mul_comm _ (w 0)]
    simp only [Complex.neg_im, Complex.mul_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im]
    constructor <;> intro h <;> linarith
  smooth_α γ s hγ _ v b hb := by
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨hγ b hb, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffWithinAt_const
  smooth_β γ s hγ _ v b hb := by
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨hγ b hb, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact (contMDiffWithinAt_iff_contDiffWithinAt.2
      ((contDiff_circleFrame.clm_apply contDiff_const).contDiffAt.comp_contDiffWithinAt b
        (contMDiffWithinAt_iff_contDiffWithinAt.1 (hγ b hb))))
  isGeneric x hx k n h := by
    rw [realAxisTorus_inter_puncturedCircleTorus] at hx
    have hn : (2 * n + 1 : ℤ) = 0 ∨ (2 * n - 1 : ℤ) = 0 := by
      rcases hx with rfl | rfl <;> simp at h <;> field_simp at h
      · exact Or.inr (by exact_mod_cast (by linarith : (2 * n - 1 : ℝ) = 0))
      · exact Or.inl (by exact_mod_cast (by linarith : (2 * n + 1 : ℝ) = 0))
    omega
  rotation x hx v := by
    have he : Complex.exp ((π : ℂ) / 2 * Complex.I) = Complex.I := Complex.exp_pi_div_two_mul_I
    rw [realAxisTorus_inter_puncturedCircleTorus] at hx
    funext k
    rcases hx with rfl | rfl <;>
      simp [circleFrame_apply, neg_mul, Complex.exp_neg, he, ← mul_assoc]

theorem extendsLocally_framing : framing.ExtendsLocally := by
  have h : ∀ (T : Set (Fin 1 → ℂ)) (g : (Fin 1 → ℂ) → (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)),
      ContDiff ℝ ∞ (fun x => (g x).restrictScalars ℝ) → ExtendsLocallyAlong T g :=
    fun T g hg x _ => by
    refine ⟨univ, isOpen_univ, mem_univ _, by simp [chartAt_self_eq],
      fun y => (g y).restrictScalars ℝ,
      hg.contDiffOn, fun z _ => ContinuousLinearMap.ext fun v => ?_⟩
    simp [chartDeriv, chartAt_self_eq]
    rfl
  exact ⟨h _ (fun _ => ContinuousLinearMap.id ℂ _) contDiff_const,
    h _ _ contDiff_circleFrame⟩

/-- The standard structure is tamed for the two tori. -/
theorem isTamedPath_standardStructure :
    IsTamedPath realAxisTorus puncturedCircleTorus (X := Fin 1 → ℂ) standardStructure := by
  refine ⟨isAlmostComplexPath_standardStructure, fun x => ⟨standardForm 1,
    isTamingForm_standardForm 1, fun s _ v hv => (isTamingForm_standardForm 1).pos v hv,
    fun hx v hv w hw => ?_, fun hx v hv w hw => ?_⟩⟩
  · rw [← single_apply_zero x, tangentVectors_realAxisTorus (mem_realAxisTorus.1 hx)] at hv hw
    simp [standardForm, Complex.inner, mem_ofPred.1 hv, mem_ofPred.1 hw]
  · rw [← single_apply_zero x, tangentVectors_puncturedCircleTorus (mem_puncturedCircleTorus.1 hx).1
      (mem_puncturedCircleTorus.1 hx).2] at hv hw
    have h3 := congrArg Complex.re (conj_mul_self hx)
    simp only [mem_ofPred, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re]
      at hv hw h3
    simp [standardForm, Complex.inner]
    linear_combination (x 0).re * ((w 0).im * hv - (v 0).im * hw) +
      (x 0).im * ((v 0).re * hw - (w 0).re * hv) -
        ((v 0).re * (w 0).im - (v 0).im * (w 0).re) * h3

/-- **Coherent orientations of the standard structure exist.** -/
theorem nonempty_coherentOrientation_plane :
    Nonempty (CoherentOrientation ({standardStructure} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ)
      (Fin 1 → ℂ))) realAxisTorus puncturedCircleTorus) :=
  nonempty_coherentOrientation extendsLocally_framing fun _ hJ => hJ ▸ isTamedPath_standardStructure

/-- **The differential counts the bigon**, with a sign `1` or `-1`, and nothing else, if classes
from a point to itself are not counted. -/
theorem exists_signedDifferential_plane
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ))}
    (o : CoherentOrientation 𝒥 realAxisTorus puncturedCircleTorus)
    (hJ : (standardStructure : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (Fin 1 → ℂ)) ∈ 𝒥) :
    ∃ ε : ℤˣ, ∀ P : ∀ x y : ↥(realAxisTorus ∩ puncturedCircleTorus),
      WhitneyClass realAxisTorus puncturedCircleTorus (x : Fin 1 → ℂ) y → Prop,
      (∀ x φ, ¬ P x x φ) →
      (P genMinus genPlus bigonClass → o.signedDifferential standardStructure P univ
        (Finsupp.single ⟨genMinus, trivial⟩ 1) = Finsupp.single ⟨genPlus, trivial⟩ (ε : ℤ)) ∧
      (¬ P genMinus genPlus bigonClass → o.signedDifferential standardStructure P univ
        (Finsupp.single ⟨genMinus, trivial⟩ 1) = 0) ∧
      o.signedDifferential standardStructure P univ (Finsupp.single ⟨genPlus, trivial⟩ 1) = 0 := by
  classical
  obtain ⟨ε, hε, -⟩ := existsUnique_sign_bigon o hJ
  have hε' : ε = 1 ∨ ε = -1 := by
    obtain ⟨hJ, -, -, -, r, b, hr, -, -, -, -, hb, -, rfl⟩ := id hε
    exact o.sign_eq_one_or _ _ r b hJ hr.1 hb
  obtain ⟨ε, rfl⟩ : ∃ ε' : ℤˣ, (ε' : ℤ) = ε := by
    rcases hε' with rfl | rfl
    exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
  refine ⟨ε, fun P hP => ?_⟩
  have hsame (x) : o.signedCount standardStructure x x (P x x) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun φ => if_neg (hP x φ)
  have hrev : o.signedCount standardStructure genPlus genMinus (P genPlus genMinus) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
    rw [unparametrizedModuli_reversed_eq_empty φ]
    simp
  have hbig : o.signedCount standardStructure genMinus genPlus (P genMinus genPlus) =
      if P genMinus genPlus bigonClass then (ε : ℤ) else 0 := by
    refine (finsum_eq_single _ bigonClass fun φ hφ => ?_).trans ?_
    · rw [unparametrizedModuli_eq_empty_of_ne_bigonClass hφ]
      simp
    · refine if_congr Iff.rfl ?_ rfl
      rw [unparametrizedModuli_bigonClass, finsum_mem_singleton]
      exact diskSign_eq o hε
  have hsum (x : ↥(realAxisTorus ∩ puncturedCircleTorus))
      (hx : o.signedCount standardStructure x genMinus (P x genMinus) = 0) :
      o.signedDifferential standardStructure P univ (Finsupp.single ⟨x, trivial⟩ 1) =
        Finsupp.single ⟨genPlus, trivial⟩
          (o.signedCount standardStructure x genPlus (P x genPlus)) := by
    refine (Finsupp.linearCombination_single ℤ 1 _).trans ((one_smul ℤ _).trans ?_)
    refine finsum_eq_single _ (⟨genPlus, trivial⟩ : ↥(univ : Set _)) fun y hy => ?_
    obtain rfl : y = ⟨genMinus, trivial⟩ := Subtype.ext
      ((eq_genMinus_or_eq_genPlus y.1).resolve_right fun h => hy (Subtype.ext h))
    exact (congrArg _ hx).trans (Finsupp.single_zero _)
  rw [hsum _ (hsame _), hsum _ hrev, hsame, hbig, Finsupp.single_zero]
  exact ⟨fun h => by rw [if_pos h], fun h => by rw [if_neg h, Finsupp.single_zero], rfl⟩

end Published2.HatFloer
