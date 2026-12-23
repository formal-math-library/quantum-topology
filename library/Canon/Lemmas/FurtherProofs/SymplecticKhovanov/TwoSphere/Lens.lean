/-
An isotopy of the sphere of Hermitian matrices.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.TwoSphere.Entries

/-!
# Spheres over arcs of circles

The Hermitian matrices of the fibre over two points are a sphere over the segment between the
points.  It moves through spheres over the arcs of circles between them, and stays exact.

## Main definitions

* `SeidelSmith.lens r`: the motion.

## Main results

* `SeidelSmith.isExactPath_lens`: the motion is exact.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SymplecticKhovanov
open scoped ComplexConjugate ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

/-- The factor of the entries off the diagonal. -/
def lensFactor (r t : ℝ) : ℂ := √(1 + r ^ 2) / (1 + r * t * Complex.I)

/-- The point of the arc of a circle over the point `t` of the segment. -/
def lensHeight (r t : ℝ) : ℂ := (t + r * Complex.I) / (1 + r * t * Complex.I)

/-- The motion of the sphere over the segment to that over an arc of a circle. -/
def lens (r : ℝ) (y : Slice 1) : Slice 1 :=
  ofEntries (lensFactor r (entry 0 0 y).re * entry 0 1 y,
    lensFactor r (entry 0 0 y).re * entry 1 0 y, lensHeight r (entry 0 0 y).re)

variable {r t : ℝ} {y v : Slice 1}

/-- The denominators of the motion are not zero. -/
theorem one_add_mul_mul_I_ne_zero (r t : ℝ) : (1 + r * t * Complex.I : ℂ) ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

/-- The motion is smooth. -/
theorem contDiff_lens : ContDiff ℝ ∞ fun p : ℝ × Slice 1 => lens p.1 p.2 := by
  have hr : ContDiff ℝ ∞ fun p : ℝ × Slice 1 => (p.1 : ℂ) := Complex.ofRealCLM.contDiff.comp
    contDiff_fst
  have he : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × Slice 1 => entry i j p.2 := fun i j =>
    ((entry i j).contDiff.restrict_scalars ℝ).comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun p : ℝ × Slice 1 => ((entry 0 0 p.2).re : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp (he 0 0))
  have hD : ContDiff ℝ ∞ fun p : ℝ × Slice 1 =>
      (1 + p.1 * (entry 0 0 p.2).re * Complex.I : ℂ)⁻¹ :=
    (contDiff_const.add ((hr.mul ht).mul contDiff_const)).inv fun p =>
      one_add_mul_mul_I_ne_zero _ _
  have hs : ContDiff ℝ ∞ fun p : ℝ × Slice 1 => ((√(1 + p.1 ^ 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_const.add (contDiff_fst.pow 2)).sqrt fun p => by
      positivity)
  have h1 := (ofEntries.contDiff.restrict_scalars ℝ).comp
    (((hs.mul hD).mul (he 0 1)).prodMk (((hs.mul hD).mul (he 1 0)).prodMk
      ((ht.add (hr.mul (contDiff_const (c := Complex.I)))).mul hD)))
  exact h1

/-- The derivative of the factor. -/
theorem hasDerivAt_lensFactor (r t : ℝ) : HasDerivAt (lensFactor r)
    (-(r * Complex.I) * √(1 + r ^ 2) / (1 + r * t * Complex.I) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => (1 + r * t * Complex.I : ℂ)) (r * Complex.I) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp.const_mul (r : ℂ)).mul_const Complex.I).const_add 1
  refine ((hasDerivAt_const t _).div h1 (one_add_mul_mul_I_ne_zero r t)).congr_deriv ?_
  ring

/-- The derivative of the height. -/
theorem hasDerivAt_lensHeight (r t : ℝ) : HasDerivAt (lensHeight r)
    ((1 + r ^ 2) / (1 + r * t * Complex.I) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => (1 + r * t * Complex.I : ℂ)) (r * Complex.I) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp.const_mul (r : ℂ)).mul_const Complex.I).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => (t + r * Complex.I : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp.add_const (r * Complex.I)
  refine (h2.div h1 (one_add_mul_mul_I_ne_zero r t)).congr_deriv ?_
  congr 1
  linear_combination -(r ^ 2 : ℂ) * Complex.I_sq

/-- The derivative of the motion. -/
theorem fderiv_lens_apply (r : ℝ) (y v : Slice 1) : fderiv ℝ (lens r) y v =
    ofEntries ((entry 0 0 v).re * (-(r * Complex.I) * √(1 + r ^ 2) /
        (1 + r * (entry 0 0 y).re * Complex.I) ^ 2) * entry 0 1 y +
        lensFactor r (entry 0 0 y).re * entry 0 1 v,
      (entry 0 0 v).re * (-(r * Complex.I) * √(1 + r ^ 2) /
        (1 + r * (entry 0 0 y).re * Complex.I) ^ 2) * entry 1 0 y +
        lensFactor r (entry 0 0 y).re * entry 1 0 v,
      (entry 0 0 v).re * ((1 + r ^ 2) / (1 + r * (entry 0 0 y).re * Complex.I) ^ 2)) := by
  have he : ∀ i j, HasFDerivAt (fun y => entry i j y) ((entry i j).restrictScalars ℝ) y :=
    fun i j => ((entry i j).restrictScalars ℝ).hasFDerivAt
  have ht : HasFDerivAt (fun y => (entry 0 0 y).re)
      (Complex.reCLM.comp ((entry 0 0).restrictScalars ℝ)) y :=
    Complex.reCLM.hasFDerivAt.comp y (he 0 0)
  have h1 := (hasDerivAt_lensFactor r (entry 0 0 y).re).hasFDerivAt.comp y ht
  have h2 := (hasDerivAt_lensHeight r (entry 0 0 y).re).hasFDerivAt.comp y ht
  have h3 := (ofEntries.restrictScalars ℝ).hasFDerivAt.comp y
    ((h1.mul (he 0 1)).prodMk ((h1.mul (he 1 0)).prodMk h2))
  have h4 : HasFDerivAt (lens r) _ y := h3
  rw [h4.fderiv]
  refine congrArg ofEntries (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_restrictScalars',
      Complex.reCLM_apply, Complex.real_smul, smul_eq_mul, comp_apply]
  all_goals ring

/-- The motion starts with the matrix itself. -/
theorem lens_zero (hy : mirror 1 y = y) : lens 0 y = y := by
  have h := (mirror_one_eq_iff.1 hy).2
  refine slice_one_ext ?_ ?_ ?_
  · simp [lens, lensFactor]
  · simp [lens, lensFactor]
  · exact Complex.ext (by simp [lens, lensHeight]) (by simp [lens, lensHeight, h])

/-- The square of the root that occurs in the factor. -/
theorem sq_sqrt_one_add_sq (r : ℝ) : ((√(1 + r ^ 2) : ℝ) : ℂ) ^ 2 = 1 + r ^ 2 := by
  exact_mod_cast Real.sq_sqrt (show 0 ≤ 1 + r ^ 2 by positivity)

/-- The motion stays in the fibre. -/
theorem lens_mem_fibre (hy : y ∈ fibre 1 fun k => (symmetricPoints 1 k : ℂ))
    (hm : mirror 1 y = y) : lens r y ∈ fibre 1 fun k => (symmetricPoints 1 k : ℂ) := by
  rw [mem_fibre_one_iff] at hy ⊢
  have h1 : entry 0 0 y = (entry 0 0 y).re :=
    Complex.ext rfl (by simpa using (mirror_one_eq_iff.1 hm).2)
  rw [h1] at hy
  have hD := one_add_mul_mul_I_ne_zero r (entry 0 0 y).re
  simp only [lens, lensFactor, lensHeight, entry_zero_one_ofEntries, entry_one_zero_ofEntries,
    entry_zero_zero_ofEntries]
  field_simp
  rw [sq_sqrt_one_add_sq]
  linear_combination (1 + r ^ 2 : ℂ) * hy +
    (r ^ 2 - r ^ 2 * (entry 0 0 y).re ^ 2 : ℂ) * Complex.I_sq

/-- The height determines the point of the segment. -/
theorem lensHeight_injective (r : ℝ) : Injective (lensHeight r) := fun t t' h => by
  have hD := one_add_mul_mul_I_ne_zero r t
  have hD' := one_add_mul_mul_I_ne_zero r t'
  rw [lensHeight, lensHeight, div_eq_div_iff hD hD'] at h
  have h1 : ((t - t' : ℝ) : ℂ) * ((1 + r ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination h + (r ^ 2 * (t - t') : ℂ) * Complex.I_sq
  have h2 : ((1 + r ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have h3 := (mul_eq_zero.1 h1).resolve_right h2
  exact sub_eq_zero.1 (by exact_mod_cast h3)

/-- The factor is not zero. -/
theorem lensFactor_ne_zero (r t : ℝ) : lensFactor r t ≠ 0 :=
  div_ne_zero (by
    have : √(1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    exact_mod_cast this) (one_add_mul_mul_I_ne_zero r t)

/-- The motion is injective on the Hermitian matrices. -/
theorem injOn_lens (r : ℝ) : InjOn (lens r) {y | mirror 1 y = y} := fun y hy z hz h => by
  have h1 := (mirror_one_eq_iff.1 hy).2
  have h2 := (mirror_one_eq_iff.1 hz).2
  have h3 : (entry 0 0 y).re = (entry 0 0 z).re :=
    lensHeight_injective r (congrArg (entry 0 0) h)
  have h4 := congrArg (entry 0 1) h
  have h5 := congrArg (entry 1 0) h
  simp only [lens, h3, entry_zero_one_ofEntries, entry_one_zero_ofEntries] at h4 h5
  exact slice_one_ext (mul_left_cancel₀ (lensFactor_ne_zero _ _) h4)
    (mul_left_cancel₀ (lensFactor_ne_zero _ _) h5) (Complex.ext h3 (h1.trans h2.symm))

/-- Its derivative is injective on the Hermitian matrices. -/
theorem eq_zero_of_fderiv_lens (hv : mirror 1 v = v) (h : fderiv ℝ (lens r) y v = 0) : v = 0 := by
  rw [fderiv_lens_apply] at h
  have h1 := congrArg (entry 0 0) h
  have h2 := congrArg (entry 0 1) h
  have h3 := congrArg (entry 1 0) h
  simp only [entry_zero_one_ofEntries, entry_one_zero_ofEntries, entry_zero_zero_ofEntries,
    map_zero] at h1 h2 h3
  have h4 : (1 + r ^ 2 : ℂ) / (1 + r * (entry 0 0 y).re * Complex.I) ^ 2 ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero 2 (one_add_mul_mul_I_ne_zero _ _))
    have : (1 + r ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have h5 := (mul_eq_zero.1 h1).resolve_right h4
  rw [h5, zero_mul, zero_mul, zero_add] at h2 h3
  have h6 := lensFactor_ne_zero r (entry 0 0 y).re
  refine slice_one_ext ?_ ?_ ?_
  · rw [(mul_eq_zero.1 h2).resolve_left h6, map_zero]
  · rw [(mul_eq_zero.1 h3).resolve_left h6, map_zero]
  · rw [map_zero]
    exact Complex.ext (by exact_mod_cast h5) (mirror_one_eq_iff.1 hv).2

/-- The primitive of the Liouville form along the motion. -/
def lensPrimitive (r t : ℝ) : ℝ :=
  -(1 + r ^ 2) * (r * t / (1 + (r * t) ^ 2) + Real.arctan (r * t))

/-- The derivative of the primitive by the diagonal entry. -/
theorem hasDerivAt_lensPrimitive (r t : ℝ) :
    HasDerivAt (lensPrimitive r) (-2 * r * (1 + r ^ 2) / (1 + (r * t) ^ 2) ^ 2) t := by
  have h1 : HasDerivAt (fun t => r * t) r t := by simpa using (hasDerivAt_id t).const_mul r
  have hN : 1 + (r * t) ^ 2 ≠ 0 := by positivity
  refine (((h1.div ((h1.pow 2).const_add 1) hN).add
    ((Real.hasDerivAt_arctan (r * t)).comp t h1)).const_mul (-(1 + r ^ 2))).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- The inner product of a matrix with its velocity along the motion, in terms of the entries. -/
theorem lens_inner_eq {a b : ℂ} {r t τ : ℝ} (h : a * conj a = 1 - (t : ℂ) ^ 2) :
    √(1 + r ^ 2) / (1 - r * t * Complex.I) * conj a *
        (τ * (-(r * Complex.I) * √(1 + r ^ 2) / (1 + r * t * Complex.I) ^ 2) * a +
          √(1 + r ^ 2) / (1 + r * t * Complex.I) * b) +
      √(1 + r ^ 2) / (1 - r * t * Complex.I) * a *
        (τ * (-(r * Complex.I) * √(1 + r ^ 2) / (1 + r * t * Complex.I) ^ 2) * conj a +
          √(1 + r ^ 2) / (1 + r * t * Complex.I) * conj b) +
      2 * ((t - r * Complex.I) / (1 - r * t * Complex.I) *
        (τ * ((1 + r ^ 2) / (1 + r * t * Complex.I) ^ 2))) =
    ((1 + r ^ 2) / (1 + (r * t) ^ 2) : ℝ) * (conj a * b + a * conj b) +
      (2 * τ * (1 + r ^ 2) * (t - r ^ 2 * t * (2 - t ^ 2)) / (1 + (r * t) ^ 2) ^ 2 : ℝ) +
      (-4 * r * τ * (1 + r ^ 2) / (1 + (r * t) ^ 2) ^ 2 : ℝ) * Complex.I := by
  have hD := one_add_mul_mul_I_ne_zero r t
  have hD' : (1 - r * t * Complex.I : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg] using one_add_mul_mul_I_ne_zero (-r) t
  have hN : (1 + (r * t) ^ 2 : ℂ) = (1 + r * t * Complex.I) * (1 - r * t * Complex.I) := by
    linear_combination ((r * t) ^ 2 : ℂ) * Complex.I_sq
  push_cast
  rw [hN]
  field_simp
  rw [sq_sqrt_one_add_sq]
  linear_combination (1 + r ^ 2 : ℂ) * (1 - r * t * Complex.I) * (-2 * r * Complex.I * τ) * h +
    (1 + r ^ 2 : ℂ) * (2 * τ * r ^ 2 * t * (2 - t ^ 2)) * Complex.I_sq

/-- **The Liouville form along the motion.** -/
theorem liouvilleForm_lens (hy : y ∈ fibre 1 fun k => (symmetricPoints 1 k : ℂ))
    (hm : mirror 1 y = y) (hv : mirror 1 v = v) :
    liouvilleForm (lens r y) (fderiv ℝ (lens r) y v) =
      (entry 0 0 v).re * (-2 * r * (1 + r ^ 2) / (1 + (r * (entry 0 0 y).re) ^ 2) ^ 2) := by
  have hy' := mem_fibre_one_iff.1 hy
  have h1 : entry 0 0 y = (entry 0 0 y).re :=
    Complex.ext rfl (by simpa using (mirror_one_eq_iff.1 hm).2)
  rw [(mirror_one_eq_iff.1 hm).1, h1] at hy'
  rw [liouvilleForm, symplecticForm, fderiv_lens_apply, inner_slice_one]
  simp only [lens, lensFactor, lensHeight, entry_zero_one_ofEntries, entry_one_zero_ofEntries,
    entry_zero_zero_ofEntries, (mirror_one_eq_iff.1 hm).1, (mirror_one_eq_iff.1 hv).1, map_mul,
    map_div₀, map_add, map_one, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj, mul_neg,
    ← sub_eq_add_neg]
  have h2 := lens_inner_eq (b := entry 0 1 v) (r := r) (τ := (entry 0 0 v).re) hy'
  rw [h2]
  have h3 : (conj (entry 0 1 y) * entry 0 1 v + entry 0 1 y * conj (entry 0 1 v)).im = 0 := by
    simp
    ring
  rw [Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, h3, Complex.ofReal_im,
    Complex.im_ofReal_mul, Complex.I_im]
  ring

/-- The tangent vectors of the Hermitian matrices are Hermitian. -/
theorem mirror_eq_of_mem_tangent {L : Set (Slice 1)} (hL : ∀ y ∈ L, mirror 1 y = y) (hy : y ∈ L)
    (hv : v ∈ tangent L y) : mirror 1 v = v := by
  have h1 := fderiv_apply_eq_of_eqOn (f := (entry 1 0).restrictScalars ℝ)
    (g := Complex.conjCLE.toContinuousLinearMap.comp ((entry 0 1).restrictScalars ℝ))
    (ContinuousLinearMap.differentiableAt _) (ContinuousLinearMap.differentiableAt _)
    (fun z hz => (mirror_one_eq_iff.1 (hL z hz)).1) hy hv
  have h2 := fderiv_apply_eq_of_eqOn (f := Complex.imCLM.comp ((entry 0 0).restrictScalars ℝ))
    (g := 0) (ContinuousLinearMap.differentiableAt _) (differentiableAt_const 0)
    (fun z hz => (mirror_one_eq_iff.1 (hL z hz)).2) hy hv
  rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at h1
  rw [ContinuousLinearMap.fderiv, fderiv_zero] at h2
  exact mirror_one_eq_iff.2 ⟨h1, h2⟩

/-- The primitives depend smoothly on the time. -/
theorem contDiff_lensPrimitive (r : ℝ) :
    ContDiff ℝ ∞ (uncurry fun s (y : Slice 1) => lensPrimitive (s * r) (entry 0 0 y).re) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × Slice 1 => p.1 * r := contDiff_fst.mul contDiff_const
  have h2 : ContDiff ℝ ∞ fun p : ℝ × Slice 1 => p.1 * r * (entry 0 0 p.2).re :=
    h1.mul (Complex.reCLM.contDiff.comp (((entry 0 0).contDiff.restrict_scalars ℝ).comp
      contDiff_snd))
  exact ((contDiff_const.add (h1.pow 2)).neg).mul ((h2.div (contDiff_const.add (h2.pow 2))
    fun p => by positivity).add (Real.contDiff_arctan.comp h2))

/-- The derivative of the primitive on the slice. -/
theorem fderiv_lensPrimitive (r : ℝ) (y v : Slice 1) :
    fderiv ℝ (fun y : Slice 1 => lensPrimitive r (entry 0 0 y).re) y v =
      (entry 0 0 v).re * (-2 * r * (1 + r ^ 2) / (1 + (r * (entry 0 0 y).re) ^ 2) ^ 2) := by
  have h1 := (hasDerivAt_lensPrimitive r (entry 0 0 y).re).comp_hasFDerivAt y
    (Complex.reCLM.comp ((entry 0 0).restrictScalars ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun y => lensPrimitive r (entry 0 0 y).re) _ y := h1
  rw [h2.fderiv]
  simp
  ring

/-- **The motion is exact.** -/
theorem isExactPath_lens {L : Set (Slice 1)}
    (h : IsExactPath (2 * 1) (fun _ => fibre 1 fun k => (symmetricPoints 1 k : ℂ)) L fun _ => id)
    (hL : ∀ y ∈ L, mirror 1 y = y) (r : ℝ) :
    IsExactPath (2 * 1) (fun _ => fibre 1 fun k => (symmetricPoints 1 k : ℂ)) L
      fun s => lens (s * r) := by
  have hF : ∀ y ∈ L, y ∈ fibre 1 fun k => (symmetricPoints 1 k : ℂ) := fun y hy =>
    h.mapsTo 0 (left_mem_Icc.2 zero_le_one) hy
  have hr : ContDiff ℝ ∞ fun p : ℝ × Slice 1 => (p.1 * r, p.2) :=
    (contDiff_fst.mul contDiff_const).prodMk contDiff_snd
  have hc := contDiff_lens.comp hr
  exact
    { isCompact := h.isCompact
      isSubmanifold := h.isSubmanifold
      contDiff := hc
      zero := fun y hy => by
        rw [zero_mul]
        exact lens_zero (hL y hy)
      mapsTo := fun s _ y hy => lens_mem_fibre (hF y hy) (hL y hy)
      injOn := fun s _ => (injOn_lens _).mono hL
      injective_fderiv := fun s _ y hy v hv hv0 =>
        eq_zero_of_fderiv_lens (mirror_eq_of_mem_tangent hL hy hv) hv0
      exact := ⟨_, contDiff_lensPrimitive r, fun s _ y hy v hv => by
        rw [fderiv_lensPrimitive]
        exact liouvilleForm_lens (hF y hy) (hL y hy) (mirror_eq_of_mem_tangent hL hy hv)⟩ }

end SeidelSmith
