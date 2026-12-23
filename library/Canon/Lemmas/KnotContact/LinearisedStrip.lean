/-
The standard structure linearised along the strip over a chord.
-/
import Canon.Lemmas.KnotContact.Oval
import Canon.Lemmas.KnotContact.StandardStructure
import Canon.Lemmas.KnotContact.StripMap
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The standard structure along a strip

The inverse of the frame of the standard structure, the derivative of the structure on horizontal
vectors and the value of the linearisation along the strip over a chord.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff
open Complex (I)
open StructureModels (standard standard_apply)

/-- The vertical part of the standard frame at covectors of length one. -/
def verticalIm : (Fin 3 → ℂ) →L[ℝ] Phase :=
  -((ContinuousLinearMap.inr ℝ Space Space).comp
    ((ContinuousLinearMap.fst ℝ Space Space).comp horizontalIm))

theorem complexFrame_standard_eq (x : Phase) :
    complexFrame standard x = horizontalRe + ‖x.2‖ • verticalIm := by
  refine ContinuousLinearMap.ext fun ζ => Prod.ext ?_ ?_ <;>
    simp [complexFrame, verticalIm, standard_apply, horizontalIm, horizontalRe]

theorem complexFrame_standard_apply (x : Phase) (ζ : Fin 3 → ℂ) :
    complexFrame standard x ζ = (WithLp.toLp 2 fun i => (ζ i).re,
      -(‖x.2‖ • WithLp.toLp 2 fun i => (ζ i).im)) := by
  refine Prod.ext ?_ ?_ <;> ext i <;>
    simp [complexFrame, horizontalRe, horizontalIm, standard_apply]

theorem bijective_complexFrame_standard {x : Phase} (hx : x.2 ≠ 0) :
    Function.Bijective (complexFrame standard x) := by
  have hn := norm_ne_zero_iff.2 hx
  refine ⟨(injective_iff_map_eq_zero _).2 fun ζ h => funext fun i => Complex.ext ?_ ?_, fun y =>
    ⟨fun i => ⟨y.1 i, -(y.2 i / ‖x.2‖)⟩, ?_⟩⟩
  · simpa [complexFrame_standard_apply] using congrArg (fun v : Phase => v.1 i) h
  · simpa [complexFrame_standard_apply, hn] using congrArg (fun v : Phase => v.2 i) h
  · refine Prod.ext ?_ ?_ <;> ext i <;> simp [complexFrame_standard_apply]
    field_simp

/-- The inverse of a bijective linear map takes a value to its argument. -/
theorem inverse_eq_of_bijective {A : (Fin 3 → ℂ) →L[ℝ] Phase} (hb : Function.Bijective A)
    {ζ : Fin 3 → ℂ} {y : Phase} (h : A ζ = y) : A.inverse y = ζ := by
  set e := (LinearEquiv.ofBijective A.toLinearMap hb).toContinuousLinearEquiv
  have he : A = (e : (Fin 3 → ℂ) →L[ℝ] Phase) := ContinuousLinearMap.ext fun _ => rfl
  rw [← h, he, ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply ζ

theorem inverse_complexFrame_standard {x : Phase} (hx : x.2 ≠ 0) {ζ : Fin 3 → ℂ} {y : Phase}
    (h : complexFrame standard x ζ = y) : (complexFrame standard x).inverse y = ζ :=
  inverse_eq_of_bijective (bijective_complexFrame_standard hx) h

/-- The derivative of the standard structure on a horizontal vector. -/
theorem fderiv_standard_horizontal {x : Phase} (hx : x.2 ≠ 0) (v : Phase) (a : Space) :
    fderiv ℝ standard x v (a, 0) = (0, -((‖x.2‖⁻¹ * ⟪x.2, v.2⟫) • a)) := by
  have hd : DifferentiableAt ℝ standard x :=
    (StructureModels.contDiffAt_standard hx).differentiableAt (by simp)
  have hn : HasFDerivAt (fun y : Phase => ‖y.2‖)
      ((‖x.2‖⁻¹ • innerSL ℝ x.2).comp (ContinuousLinearMap.snd ℝ Space Space)) x := by
    have h1 : HasFDerivAt (fun u : Space => ‖u‖) (‖x.2‖⁻¹ • innerSL ℝ x.2) x.2 := by
      have := (hasStrictFDerivAt_norm_sq x.2).hasFDerivAt.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))
      rw [show (fun u : Space => √(‖u‖ ^ 2)) = fun u => ‖u‖ from
        funext fun u => Real.sqrt_sq (norm_nonneg u)] at this
      refine this.congr_fderiv ?_
      ext b
      simp [Real.sqrt_sq (norm_nonneg x.2)]
      field_simp
    exact h1.comp x hasFDerivAt_snd
  have he : (fun y => standard y (a, 0)) = fun y : Phase => ‖y.2‖ • ((0, -a) : Phase) :=
    funext fun y => by simp [standard_apply]
  have h2 := (hn.smul_const ((0, -a) : Phase))
  rw [← he] at h2
  have h3 : HasFDerivAt (fun y => standard y (a, 0))
      ((ContinuousLinearMap.apply ℝ Phase (a, 0)).comp (fderiv ℝ standard x)) x :=
    ((ContinuousLinearMap.apply ℝ Phase (a, 0)).hasFDerivAt (x := standard x)).comp x hd.hasFDerivAt
  have := congrArg (fun L => L v) (h3.unique h2)
  simpa [smul_smul] using this

/-- The field `x.1 0 • standard` at the covector `(0, 0, 1)` linearised along a line in the first
coordinate. -/
theorem linearisedVarying_aux (ζ : Fin 3 → ℂ) :
    (complexFrame (fun x : Phase => x.1 0 • standard ((0 : Space), !₂[0, 0, 1]))
        (!₂[(0 : ℂ).re + 1, 0, 0], !₂[0, 0, 1])).inverse
      (fderivWithin ℝ (fun w : ℂ => complexFrame
            (fun x : Phase => x.1 0 • standard ((0 : Space), !₂[0, 0, 1]))
            (!₂[w.re + 1, 0, 0], !₂[0, 0, 1])) Set.univ 0 1 ζ +
        ((!₂[(0 : ℂ).re + 1, 0, 0] : Space) 0 • standard ((0 : Space), !₂[0, 0, 1]))
          (fderivWithin ℝ (fun w : ℂ => complexFrame
            (fun x : Phase => x.1 0 • standard ((0 : Space), !₂[0, 0, 1]))
            (!₂[w.re + 1, 0, 0], !₂[0, 0, 1])) Set.univ 0 I ζ) +
        fderiv ℝ (fun x : Phase => x.1 0 • standard ((0 : Space), !₂[0, 0, 1]))
          (!₂[(0 : ℂ).re + 1, 0, 0], !₂[0, 0, 1])
          (complexFrame (fun x : Phase => x.1 0 • standard ((0 : Space), !₂[0, 0, 1]))
            (!₂[(0 : ℂ).re + 1, 0, 0], !₂[0, 0, 1]) ζ)
          (fderivWithin ℝ (fun w : ℂ => ((!₂[w.re + 1, 0, 0], !₂[0, 0, 1]) : Phase)) Set.univ 0 I)) =
      fun i => I * ((ζ i).im : ℂ) := by
  set S := standard ((0 : Space), !₂[0, 0, 1])
  set x₀ : Phase := (!₂[(0 : ℂ).re + 1, 0, 0], !₂[0, 0, 1])
  have hn : ‖(!₂[0, 0, 1] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  have hu : HasFDerivAt (fun w : ℂ => ((!₂[w.re + 1, 0, 0], !₂[0, 0, 1]) : Phase))
      (Complex.reCLM.smulRight ((!₂[1, 0, 0], 0) : Phase)) 0 := by
    have e : (fun w : ℂ => ((!₂[w.re + 1, 0, 0], !₂[0, 0, 1]) : Phase)) =
        fun w => Complex.reCLM w • ((!₂[1, 0, 0], 0) : Phase) + (!₂[1, 0, 0], !₂[0, 0, 1]) := by
      funext w
      refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp
    rw [e]
    exact ((Complex.reCLM.hasFDerivAt).smul_const _).add_const _
  have hframe : (fun w : ℂ => complexFrame (fun x : Phase => x.1 0 • S)
      (!₂[w.re + 1, 0, 0], !₂[0, 0, 1])) =
      fun w : ℂ => Complex.reCLM w • S.comp horizontalIm + (horizontalRe + S.comp horizontalIm) := by
    funext w
    refine ContinuousLinearMap.ext fun v => ?_
    simp [complexFrame, add_smul]
    abel
  have hF : HasFDerivAt (fun w : ℂ => complexFrame (fun x : Phase => x.1 0 • S)
      (!₂[w.re + 1, 0, 0], !₂[0, 0, 1])) (Complex.reCLM.smulRight (S.comp horizontalIm)) 0 := by
    rw [hframe]
    exact ((Complex.reCLM.hasFDerivAt).smul_const _).add_const _
  have hx : complexFrame (fun x : Phase => x.1 0 • S) x₀ = complexFrame standard x₀ := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [complexFrame, S, x₀, standard_apply]
  rw [fderivWithin_univ, fderivWithin_univ, hF.fderiv, hu.fderiv, hx]
  refine inverse_complexFrame_standard (fun e => by simp [x₀] at e) ?_
  rw [complexFrame_standard_apply]
  refine Prod.ext ?_ ?_ <;> ext i <;>
    simp [S, x₀, hn, standard_apply, horizontalIm, complexFrame_standard_apply]

variable {K : SpaceKnot}

/-- The frame along the strip and its derivative. -/
theorem fderivWithin_frame_strip (c : ReebChord K) {w : ℂ} {S : Set ℂ}
    (hS : UniqueDiffWithinAt ℝ S w) :
    fderivWithin ℝ (fun v => complexFrame standard (stripLine c v)) S w =
      ((Real.exp (c.length / Real.pi * w.re) * (c.length / Real.pi)) •
        Complex.reCLM).smulRight verticalIm := by
  obtain ⟨s, -, hn, -⟩ := c.start_mem
  have e : (fun v => complexFrame standard (stripLine c v)) =
      fun v : ℂ => horizontalRe + Real.exp (c.length / Real.pi * v.re) • verticalIm :=
    funext fun v => by
      rw [complexFrame_standard_eq]
      simp [stripLine, norm_smul, hn]
  have h : HasFDerivAt (fun v : ℂ => Real.exp (c.length / Real.pi * v.re))
      ((Real.exp (c.length / Real.pi * w.re) * (c.length / Real.pi)) • Complex.reCLM) w := by
    have h := ((Complex.reCLM.hasFDerivAt (x := w)).const_mul (c.length / Real.pi)).exp
    rw [smul_smul] at h
    exact h
  rw [e]
  exact ((h.smul_const verticalIm).const_add horizontalRe).hasFDerivWithinAt.fderivWithin hS

theorem uniqueDiffWithinAt_strip {w : ℂ} (hw : w ∈ {v : ℂ | 0 ≤ v.im ∧ v.im ≤ Real.pi}) :
    UniqueDiffWithinAt ℝ {v : ℂ | 0 ≤ v.im ∧ v.im ≤ Real.pi} w := by
  have hconv : Convex ℝ {v : ℂ | 0 ≤ v.im ∧ v.im ≤ Real.pi} :=
    (convex_halfSpace_im_ge 0).inter (convex_halfSpace_im_le Real.pi)
  have ho : IsOpen {v : ℂ | 0 < v.im ∧ v.im < Real.pi} :=
    (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const)
  have hsub : {v : ℂ | 0 < v.im ∧ v.im < Real.pi} ⊆ {v : ℂ | 0 ≤ v.im ∧ v.im ≤ Real.pi} :=
    fun v hv => ⟨le_of_lt hv.1, le_of_lt hv.2⟩
  refine uniqueDiffWithinAt_convex hconv ⟨(Real.pi / 2 : ℝ) * I, interior_mono hsub ?_⟩
    (subset_closure hw)
  rw [ho.interior_eq]
  constructor <;> simp <;> linarith [Real.pi_pos]

/-- The linearisation of `∂u/∂x + J ∂u/∂y` along the strip over a chord, in the frame, for the
standard structure. -/
theorem linearisedStrip (c : ReebChord K) {w : ℂ}
    (hw : w ∈ {v : ℂ | 0 ≤ v.im ∧ v.im ≤ Real.pi}) (ζ : Fin 3 → ℂ) :
    (complexFrame standard (stripLine c w)).inverse
        (fderivWithin ℝ (fun v => complexFrame standard (stripLine c v))
            {v : ℂ | 0 ≤ v.im ∧ v.im ≤ Real.pi} w 1 ζ +
          standard (stripLine c w) (fderivWithin ℝ (fun v => complexFrame standard (stripLine c v))
            {v : ℂ | 0 ≤ v.im ∧ v.im ≤ Real.pi} w I ζ) +
          fderiv ℝ standard (stripLine c w) (complexFrame standard (stripLine c w) ζ)
            (fderivWithin ℝ (stripLine c) {v : ℂ | 0 ≤ v.im ∧ v.im ≤ Real.pi} w I)) =
      fun i => I * ((c.length / Real.pi *
        ((ζ i).im - (∑ j, c.start.2 j * (ζ j).im) * c.start.2 i) : ℝ) : ℂ) := by
  have hx : (stripLine c w).2 ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne' (chord_covector_ne_zero c)
  have hu := uniqueDiffWithinAt_strip hw
  obtain ⟨s, -, hn, -⟩ := c.start_mem
  have hy : fderivWithin ℝ (stripLine c) {v : ℂ | 0 ≤ v.im ∧ v.im ≤ Real.pi} w I =
      ((c.length / Real.pi) • c.start.2, 0) := by
    rw [(hasFDerivAt_stripLine c w).hasFDerivWithinAt.fderivWithin hu]
    simp [stripLineDeriv]
  rw [fderivWithin_frame_strip c hu, hy, fderiv_standard_horizontal hx]
  refine inverse_complexFrame_standard hx ?_
  rw [complexFrame_standard_apply, complexFrame_standard_apply]
  have he : ‖(stripLine c w).2‖ = Real.exp (c.length / Real.pi * w.re) := by
    simp [stripLine, norm_smul, hn]
  rw [he]
  simp only [stripLine, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
  refine Prod.ext ?_ ?_ <;> ext i <;>
    simp [verticalIm, horizontalIm, PiLp.inner_apply, Fin.sum_univ_three, standard_apply]
  field_simp
  ring

end KnotContact

end
