/-
The linearised equation along maps to families of oriented lines.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FrameAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.LineChart

/-!
# Frames of families of lines

A family of oriented lines with coordinates for the contact form gives a frame of the tangent
spaces of the cotangent bundle: the lifts of the coordinate directions to the contact planes, and
the direction of the symplectisation.  If the coordinates are holomorphic for an almost complex
structure, the frame is complex linear, and in it the linearised equation of a holomorphic map is
that of Cauchy and Riemann up to one term.

## Main definitions

* `KnotContact.LineFamily.frame`: the frame.

## Main results

* `KnotContact.fderivWithin_coordinates`: the linearised equation does not depend on coordinates.
* `KnotContact.LineFamily.IsContact.bijective_frame`, `KnotContact.LineFamily.IsContact.map_frame`:
  the frame is a complex one.
* `KnotContact.LineFamily.IsContact.linearised_frame`: the linearised equation in the frame.
-/

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate

noncomputable section

namespace KnotContact

section Naturality

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Naturality of the linearised equation.**  In coordinates `L` the structure `J` is `j`, and the
map `L ∘ X` is holomorphic.  Then the linearised equation of `L ∘ X` is that of `X`. -/
theorem fderivWithin_coordinates {L : E → F} {J : F → F →L[ℝ] F} {j : E → E → E} {X Y : ℂ → E}
    {S : Set ℂ} {z : ℂ} (hS : UniqueDiffWithinAt ℝ S z) (hX : DifferentiableWithinAt ℝ X S z)
    (hY : DifferentiableWithinAt ℝ Y S z) (hL : ContDiffAt ℝ ∞ L (X z))
    (hJ : DifferentiableAt ℝ J (L (X z))) {j' : E →L[ℝ] E}
    (hj : HasFDerivAt (fun x => j x (fderivWithin ℝ X S z Complex.I)) j' (X z))
    (h : ∀ᶠ x in 𝓝 (X z), ∀ v, J (L x) (fderiv ℝ L x v) = fderiv ℝ L x (j x v))
    (hz : fderivWithin ℝ X S z 1 + j (X z) (fderivWithin ℝ X S z Complex.I) = 0) :
    fderivWithin ℝ (fun w => fderiv ℝ L (X w) (Y w)) S z 1 +
      J (L (X z)) (fderivWithin ℝ (fun w => fderiv ℝ L (X w) (Y w)) S z Complex.I) +
        fderiv ℝ J (L (X z)) (fderiv ℝ L (X z) (Y z))
          (fderivWithin ℝ (fun w => L (X w)) S z Complex.I) =
      fderiv ℝ L (X z) (fderivWithin ℝ Y S z 1 + j (X z) (fderivWithin ℝ Y S z Complex.I) +
        j' (Y z)) := by
  have h1 : HasFDerivAt L (fderiv ℝ L (X z)) (X z) :=
    (hL.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ L) (fderiv ℝ (fderiv ℝ L) (X z)) (X z) :=
    ((hL.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hs : ∀ v w, fderiv ℝ (fderiv ℝ L) (X z) v w = fderiv ℝ (fderiv ℝ L) (X z) w v :=
    fun v w => (hL.isSymmSndFDerivAt (by simp; norm_cast)) v w
  set D := fderiv ℝ L (X z)
  set D2 := fderiv ℝ (fderiv ℝ L) (X z)
  have hV : HasFDerivWithinAt (fun w => fderiv ℝ L (X w) (Y w)) _ S z :=
    (h2.comp_hasFDerivWithinAt z hX.hasFDerivWithinAt).clm_apply hY.hasFDerivWithinAt
  have hLX : HasFDerivWithinAt (fun w => L (X w)) _ S z :=
    h1.comp_hasFDerivWithinAt z hX.hasFDerivWithinAt
  rw [hV.fderivWithin hS, hLX.fderivWithin hS]
  set A := fderivWithin ℝ X S z
  set B := fderivWithin ℝ Y S z
  -- the relation of the structures, differentiated
  have h3 : HasFDerivAt (fun x => J (L x) (fderiv ℝ L x (A Complex.I))) _ (X z) :=
    (hJ.hasFDerivAt.comp (X z) h1).clm_apply (h2.clm_apply (hasFDerivAt_const (A Complex.I) (X z)))
  have h4 : HasFDerivAt (fun x => fderiv ℝ L x (j x (A Complex.I))) _ (X z) :=
    h2.clm_apply hj
  have h5 := (h3.congr_of_eventuallyEq (h.mono fun x hx => (hx (A Complex.I)).symm)).unique h4
  have h6 : J (L (X z)) (D2 (Y z) (A Complex.I)) +
      fderiv ℝ J (L (X z)) (D (Y z)) (D (A Complex.I)) =
        D2 (Y z) (j (X z) (A Complex.I)) + D (j' (Y z)) := by
    have := DFunLike.congr_fun h5 (Y z)
    simpa [add_comm] using this
  have h7 : D2 (A 1) (Y z) = -D2 (Y z) (j (X z) (A Complex.I)) := by
    rw [hs, eq_neg_of_add_eq_zero_left hz, map_neg]
  have h8 := h.self_of_nhds (B Complex.I)
  change D (B 1) + D2 (A 1) (Y z) + J (L (X z)) (D (B Complex.I) + D2 (A Complex.I) (Y z)) +
    fderiv ℝ J (L (X z)) (D (Y z)) (D (A Complex.I)) = _
  rw [map_add, h8, hs (A Complex.I), h7, map_add, map_add, eq_sub_of_add_eq' h6.symm]
  abel

end Naturality

namespace LineFamily

variable (F : LineFamily) {r b : ℝ} {J : Phase → Phase →L[ℝ] Phase} {ζ : ℂ × ℂ} {z t : ℝ}

/-- The form `R(x) y dx + σ ds` as a linear map. -/
def slopeForm (ζ : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℝ :=
  (F.density ζ.1.re * ζ.1.im) • Complex.reCLM.comp (.fst ℝ ℂ ℂ) +
    ζ.2.im • Complex.reCLM.comp (.snd ℝ ℂ ℂ)

theorem slopeForm_apply (ζ v : ℂ × ℂ) : F.slopeForm ζ v = F.slope ζ v :=
  rfl

/-- The frame at a point of a line: the lifts of the two coordinates of the lines, and the direction
of the symplectisation. -/
def frame (ζ : ℂ × ℂ) (z t : ℝ) : Vec →L[ℝ] Phase :=
  ((fderiv ℝ F.base ζ + z • fderiv ℝ F.direction ζ + (F.slopeForm ζ).smulRight (F.direction ζ)).prod
    (t • fderiv ℝ F.direction ζ)).comp ((ContinuousLinearMap.proj 0).prod (.proj 1)) +
      (Complex.reCLM.comp (.proj 2)).smulRight (0, t • F.direction ζ) +
        (Complex.imCLM.comp (.proj 2)).smulRight (F.direction ζ, 0)

theorem frame_apply (ζ : ℂ × ℂ) (z t : ℝ) (η : Vec) : F.frame ζ z t η =
    F.lift ζ z t (η 0, η 1) + (η 2).re • (0, t • F.direction ζ) + (η 2).im • (F.direction ζ, 0) :=
  rfl

/-- The frame does not see the scale of covectors. -/
theorem frame_scale (c : ℝ) (η : Vec) : F.frame ζ z (c * t) η = scaleFibre c (F.frame ζ z t η) := by
  simp only [frame_apply, lift, scaleFibre]
  refine Prod.ext (by simp) ?_
  simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, smul_add, smul_smul]
  congr 2
  ring

theorem point_scale (c : ℝ) : F.point ζ z (c * t) = scaleFibre c (F.point ζ z t) := by
  simp [point, scaleFibre, smul_smul]

/-- A velocity in the coordinates, read in the frame. -/
def toFrame (ζ : ℂ × ℂ) (v : (ℂ × ℂ) × ℂ) : Vec :=
  ![v.1.1, v.1.2, v.2 - F.slopeForm ζ v.1 * Complex.I]

variable {F}

namespace IsContact

variable (h : F.IsContact r b)
include h

theorem contDiffAt_density (hζ : ζ ∈ ball 0 r) : ContDiffAt ℝ ∞ F.density ζ.1.re :=
  h.contDiffOn_density.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.1 (((Complex.abs_re_le_norm _).trans
    (norm_fst_le ζ)).trans_lt (mem_ball_zero_iff.1 hζ))))

/-- The form is smooth. -/
theorem contDiffAt_slopeForm (hζ : ζ ∈ ball 0 r) : ContDiffAt ℝ ∞ F.slopeForm ζ := by
  have h1 : ContDiffAt ℝ ∞ (fun ζ : ℂ × ℂ => F.density ζ.1.re) ζ :=
    (h.contDiffAt_density hζ).comp ζ (Complex.reCLM.contDiff.comp contDiff_fst).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun ζ : ℂ × ℂ => ζ.1.im) ζ :=
    (Complex.imCLM.contDiff.comp contDiff_fst).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun ζ : ℂ × ℂ => ζ.2.im) ζ :=
    (Complex.imCLM.contDiff.comp contDiff_snd).contDiffAt
  exact ((h1.mul h2).smul contDiffAt_const).add (h3.smul contDiffAt_const)

/-- The derivative of the form. -/
theorem fderiv_slopeForm_apply (hζ : ζ ∈ ball 0 r) (v w : ℂ × ℂ) : fderiv ℝ F.slopeForm ζ w v =
    (deriv F.density ζ.1.re * w.1.re * ζ.1.im + F.density ζ.1.re * w.1.im) * v.1.re +
      w.2.im * v.2.re := by
  have h1 : HasFDerivAt (fun ζ : ℂ × ℂ => ζ.1.re) (Complex.reCLM.comp (.fst ℝ ℂ ℂ)) ζ :=
    (Complex.reCLM.comp (.fst ℝ ℂ ℂ)).hasFDerivAt
  have h2 : HasFDerivAt (fun ζ : ℂ × ℂ => ζ.1.im) (Complex.imCLM.comp (.fst ℝ ℂ ℂ)) ζ :=
    (Complex.imCLM.comp (.fst ℝ ℂ ℂ)).hasFDerivAt
  have h3 : HasFDerivAt (fun ζ : ℂ × ℂ => ζ.2.im) (Complex.imCLM.comp (.snd ℝ ℂ ℂ)) ζ :=
    (Complex.imCLM.comp (.snd ℝ ℂ ℂ)).hasFDerivAt
  have h4 := ((h.contDiffAt_density hζ).differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt ζ h1
  have h5 : HasFDerivAt F.slopeForm _ ζ := ((h4.mul h2).smul_const
    (Complex.reCLM.comp (.fst ℝ ℂ ℂ))).add (h3.smul_const (Complex.reCLM.comp (.snd ℝ ℂ ℂ)))
  rw [h5.fderiv]
  change (F.density ζ.1.re * w.1.im + ζ.1.im * (deriv F.density ζ.1.re * w.1.re)) * v.1.re +
    w.2.im * v.2.re = _
  ring

/-- The derivative of the coordinates in the frame. -/
theorem fderiv_chart_eq_frame {q : (ℂ × ℂ) × ℂ} (hq : q.1 ∈ ball 0 r) (v : (ℂ × ℂ) × ℂ) :
    fderiv ℝ F.chart q v = F.frame q.1 q.2.im (Real.exp q.2.re) (F.toFrame q.1 v) := by
  rw [h.fderiv_chart hq, frame_apply]
  refine Prod.ext ?_ ?_
  · simp [toFrame, slopeForm_apply]
  · simp [toFrame, smul_smul, mul_comm]

/-- **The frame is one.** -/
theorem bijective_frame (hζ : ζ ∈ ball 0 r) (z : ℝ) (ht : 0 < t) :
    Function.Bijective (F.frame ζ z t) := by
  have hi : Function.Injective (F.frame ζ z t) := by
    refine (injective_iff_map_eq_zero _).2 fun η hη => ?_
    have h1 := h.fderiv_chart_eq_frame (q := (ζ, Real.log t + z * Complex.I)) hζ
      ((η 0, η 1), η 2 + F.slopeForm ζ (η 0, η 1) * Complex.I)
    have h2 : F.toFrame ζ ((η 0, η 1), η 2 + F.slopeForm ζ (η 0, η 1) * Complex.I) = η := by
      ext i
      fin_cases i
      · rfl
      · rfl
      · exact add_sub_cancel_right _ _
    have h3 := h.eq_zero_of_fderiv_chart (p := (ζ, Real.log t + z * Complex.I)) hζ
      (h1.trans (by simpa [Real.exp_log ht, h2] using hη))
    rw [← h2, h3]
    ext i
    fin_cases i <;> simp [toFrame]
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (F.frame ζ z t : Vec →ₗ[ℝ] Phase)) ?_).1 hi⟩
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex]

/-- The frame is complex linear. -/
theorem map_frame (hJ : IsCylindrical J) (hs : F.IsSplit J r b) (hζ : ζ ∈ ball 0 r)
    (hz : z ∈ Ioo (-r) (b + r)) (ht : 0 < t) (η : Vec) :
    J (F.point ζ z t) (F.frame ζ z t η) = F.frame ζ z t (Complex.I • η) := by
  have h0 : (F.point ζ z t).2 ≠ 0 := smul_ne_zero ht.ne' (h.direction_ne_zero hζ)
  have h1 : J (F.point ζ z t) (0, t • F.direction ζ) = (F.direction ζ, 0) := by
    refine (hJ.apply_radial _ h0).trans ?_
    simp only [point]
    rw [norm_smul, h.norm_direction ζ hζ, mul_one, Real.norm_of_nonneg ht.le, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]
  have h2 : J (F.point ζ z t) (F.direction ζ, 0) = -(0, t • F.direction ζ) := by
    rw [← h1, hJ.apply_apply _ h0]
  rw [frame_apply, map_add, map_add, map_smul, map_smul, h1, h2, hs ζ hζ z hz t ht, frame_apply]
  simp
  abel

/-- **The linearised equation in the frame.**  Along a holomorphic map with the coordinates `(Z, 0)`
of the lines and `g = log t + i z` the frame is holomorphic, up to one term. -/
theorem linearised_frame (hJ : IsCylindrical J) (hs : F.IsSplit J r b) {S : Set ℂ} {w₀ : ℂ}
    (hS : UniqueDiffWithinAt ℝ S w₀) {Z g : ℂ → ℂ} (hZ : DifferentiableWithinAt ℝ Z S w₀)
    (hg : DifferentiableWithinAt ℝ g S w₀) (hζ : (Z w₀, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) r)
    (hgi : (g w₀).im ∈ Ioo (-r) (b + r))
    (hu : fderivWithin ℝ (fun w => F.chart ((Z w, 0), g w)) S w₀ 1 + J (F.chart ((Z w₀, 0), g w₀))
      (fderivWithin ℝ (fun w => F.chart ((Z w, 0), g w)) S w₀ Complex.I) = 0)
    {η : ℂ → Vec} (hη : DifferentiableWithinAt ℝ η S w₀) :
    let V w := F.frame (Z w, 0) (g w).im (Real.exp (g w).re) (η w)
    fderivWithin ℝ V S w₀ 1 + J (F.chart ((Z w₀, 0), g w₀)) (fderivWithin ℝ V S w₀ Complex.I) +
        fderiv ℝ J (F.chart ((Z w₀, 0), g w₀)) (V w₀)
          (fderivWithin ℝ (fun w => F.chart ((Z w, 0), g w)) S w₀ Complex.I) =
      F.frame (Z w₀, 0) (g w₀).im (Real.exp (g w₀).re)
        (fderivWithin ℝ η S w₀ 1 + Complex.I • fderivWithin ℝ η S w₀ Complex.I -
          Pi.single 2 (F.density (Z w₀).re * conj (fderivWithin ℝ Z S w₀ 1) * η w₀ 0)) := by
  intro V
  let X : ℂ → (ℂ × ℂ) × ℂ := fun w => ((Z w, 0), g w)
  let Y : ℂ → (ℂ × ℂ) × ℂ := fun w =>
    ((η w 0, η w 1), η w 2 + F.slopeForm (Z w, 0) (η w 0, η w 1) * Complex.I)
  let j : (ℂ × ℂ) × ℂ → (ℂ × ℂ) × ℂ → (ℂ × ℂ) × ℂ := fun q v =>
    (Complex.I • v.1, Complex.I * (v.2 + F.slopeForm q.1 (Complex.I • v.1)) + F.slopeForm q.1 v.1)
  have hη0 (i : Fin 3) : HasFDerivWithinAt (fun w => η w i)
      ((ContinuousLinearMap.proj i).comp (fderivWithin ℝ η S w₀)) S w₀ :=
    hasFDerivWithinAt_pi'.1 hη.hasFDerivWithinAt i
  have hζd : HasFDerivWithinAt (fun w => (Z w, (0 : ℂ))) _ S w₀ :=
    hZ.hasFDerivWithinAt.prodMk (hasFDerivWithinAt_const (0 : ℂ) w₀ S)
  have hX : HasFDerivWithinAt X _ S w₀ := hζd.prodMk hg.hasFDerivWithinAt
  have hform : HasFDerivAt F.slopeForm (fderiv ℝ F.slopeForm (Z w₀, 0)) (Z w₀, 0) :=
    ((h.contDiffAt_slopeForm hζ).differentiableAt (by simp)).hasFDerivAt
  have hY : HasFDerivWithinAt Y _ S w₀ := ((hη0 0).prodMk (hη0 1)).prodMk ((hη0 2).add
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasFDerivWithinAt w₀
      ((hform.comp_hasFDerivWithinAt w₀ hζd).clm_apply ((hη0 0).prodMk (hη0 1)))).mul_const
        Complex.I))
  set E := fderivWithin ℝ η S w₀
  set P := fderivWithin ℝ Z S w₀
  have hX1 (v : ℂ) : fderivWithin ℝ X S w₀ v = ((P v, 0), fderivWithin ℝ g S w₀ v) := by
    rw [hX.fderivWithin hS]
    rfl
  have hY1 (v : ℂ) : fderivWithin ℝ Y S w₀ v = ((E v 0, E v 1), E v 2 + Complex.I *
      (F.slopeForm (Z w₀, 0) (E v 0, E v 1) +
        fderiv ℝ F.slopeForm (Z w₀, 0) (P v, 0) (η w₀ 0, η w₀ 1) : ℝ)) := by
    rw [hY.fderivWithin hS]
    rfl
  have hchart : ContDiffAt ℝ ∞ F.chart (X w₀) :=
    h.contDiffOn_chart.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hζ, mem_univ _⟩)
  have hX0 : fderivWithin ℝ X S w₀ 1 + j (X w₀) (fderivWithin ℝ X S w₀ Complex.I) = 0 := by
    refine h.eq_zero_of_fderiv_chart (p := X w₀) hζ ?_
    rw [map_add]
    refine (congrArg _ (h.apply_fderiv_chart hJ hs (p := X w₀) hζ hgi _).symm).trans ?_
    have h1 := ((hchart.differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt w₀
      hX.differentiableWithinAt.hasFDerivWithinAt).fderivWithin hS
    change fderivWithin ℝ (F.chart ∘ X) S w₀ 1 + J (F.chart (X w₀))
      (fderivWithin ℝ (F.chart ∘ X) S w₀ Complex.I) = 0 at hu
    rw [h1] at hu
    exact hu
  have hform' (v : ℂ × ℂ) : HasFDerivAt (fun x : (ℂ × ℂ) × ℂ => (F.slopeForm x.1 v : ℂ)) _ (X w₀) :=
    Complex.ofRealCLM.hasFDerivAt.comp (X w₀) ((HasFDerivAt.comp (X w₀) (g := F.slopeForm) hform
      hasFDerivAt_fst).clm_apply (hasFDerivAt_const v (X w₀)))
  have hj : HasFDerivAt (fun x => j x (fderivWithin ℝ X S w₀ Complex.I)) _ (X w₀) :=
    (hasFDerivAt_const _ _).prodMk ((((hform' _).const_add _).const_mul Complex.I).add (hform' _))
  have hJd : DifferentiableAt ℝ J (F.chart (X w₀)) :=
    (hJ.contDiffOn.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
      (smul_ne_zero (Real.exp_ne_zero _) (h.direction_ne_zero hζ)))).differentiableAt (by simp)
  have hn : ∀ᶠ x in 𝓝 (X w₀), x.1 ∈ ball (0 : ℂ × ℂ) r ∧ x.2.im ∈ Ioo (-r) (b + r) :=
    (continuous_fst.continuousAt.eventually (isOpen_ball.mem_nhds hζ)).and
      ((Complex.continuous_im.comp continuous_snd).continuousAt.eventually
        (isOpen_Ioo.mem_nhds hgi))
  have key := fderivWithin_coordinates (L := F.chart) (J := J) (j := j) hS hX.differentiableWithinAt
    hY.differentiableWithinAt hchart hJd hj
    (hn.mono fun x hx v => h.apply_fderiv_chart hJ hs hx.1 hx.2 v) hX0
  have hYV (w : ℂ) (hw : (Z w, (0 : ℂ)) ∈ ball (0 : ℂ × ℂ) r) :
      fderiv ℝ F.chart (X w) (Y w) = V w := by
    rw [h.fderiv_chart_eq_frame (q := X w) hw]
    refine congrArg (F.frame (Z w, 0) (g w).im (Real.exp (g w).re)) ?_
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact add_sub_cancel_right _ _
  have hV : (fun w => fderiv ℝ F.chart (X w) (Y w)) =ᶠ[𝓝[S] w₀] V :=
    (hζd.continuousWithinAt.eventually (isOpen_ball.mem_nhds hζ)).mono hYV
  rw [hV.fderivWithin_eq (hYV w₀ hζ), hYV w₀ hζ] at key
  refine key.trans ?_
  rw [h.fderiv_chart_eq_frame (q := X w₀) hζ]
  refine congrArg (F.frame (Z w₀, 0) (g w₀).im (Real.exp (g w₀).re)) ?_
  have hP : P Complex.I = Complex.I * P 1 := by
    have h1 : P 1 + Complex.I * P Complex.I = 0 := by
      have := congrArg (fun v => v.1.1) hX0
      simpa [hX1, j] using this
    linear_combination -Complex.I * h1 + P Complex.I * Complex.I_sq
  have hB (v w : ℂ × ℂ) : fderiv ℝ F.slopeForm (Z w₀, 0) w v = _ := h.fderiv_slopeForm_apply hζ v w
  rw [hY1, hY1, hX1]
  ext i
  fin_cases i
  · simp [toFrame, j]
  · simp [toFrame, j]
  · simp [toFrame, j, hB, slopeForm_apply, slope, hP, show (X w₀).1 = (Z w₀, 0) from rfl]
    apply Complex.ext <;> simp <;> ring

end IsContact

end LineFamily

end KnotContact

end
