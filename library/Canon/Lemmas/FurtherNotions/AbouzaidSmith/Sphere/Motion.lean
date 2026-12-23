import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Sphere.Entries
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A motion of the sphere of Hermitian matrices

The first diagonal entry of the Hermitian matrices in the quadric runs through the segment from `-1`
to `1`.  The sphere is moved so that this segment bends to the upper half of the unit circle.

## Main definitions and results

* `FurtherNotions.AbouzaidSmith.Sphere.motion`: the motion.
-/

open Set EmbeddedKahler SymplecticKhovanov KhovanovStudies.SymplecticKhovanov
open scoped InnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace FurtherNotions.AbouzaidSmith.Sphere

/-- The factor of the entries off the diagonal. -/
def stretch (r z : ℝ) : ℂ := √(1 + r ^ 2) / (1 + r * z * Complex.I)

/-- The arcs from `-1` to `1`, from a segment to the upper half of the unit circle. -/
def arcPoint (r z : ℝ) : ℂ := (z + r * Complex.I) / (1 + r * z * Complex.I)

/-- The motion. -/
def motion (r : ℝ) (Q : Slice 1) : Slice 1 :=
  entries.symm (stretch r (entries Q).2.2.re * (entries Q).1,
    stretch r (entries Q).2.2.re * (entries Q).2.1, arcPoint r (entries Q).2.2.re)

theorem one_add_ne_zero (r z : ℝ) : 1 + r * z * Complex.I ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

theorem entries_motion (r : ℝ) (Q : Slice 1) : entries (motion r Q) =
    (stretch r (entries Q).2.2.re * (entries Q).1, stretch r (entries Q).2.2.re * (entries Q).2.1,
      arcPoint r (entries Q).2.2.re) := entries.apply_symm_apply _

theorem hasDerivAt_stretch (r z : ℝ) : HasDerivAt (stretch r)
    (-(√(1 + r ^ 2) * r * Complex.I) / (1 + r * z * Complex.I) ^ 2) z := by
  have h : HasDerivAt (fun z : ℝ => (1 + r * z * Complex.I : ℂ)) (r * 1 * Complex.I) z :=
    ((Complex.ofRealCLM.hasDerivAt.const_mul _).mul_const _).const_add _
  refine ((hasDerivAt_const z _).div h (one_add_ne_zero r z)).congr_deriv ?_
  simp
  ring

theorem hasDerivAt_arcPoint (r z : ℝ) : HasDerivAt (arcPoint r)
    ((1 + r ^ 2) / (1 + r * z * Complex.I) ^ 2) z := by
  have h : HasDerivAt (fun z : ℝ => (1 + r * z * Complex.I : ℂ)) (r * 1 * Complex.I) z :=
    ((Complex.ofRealCLM.hasDerivAt.const_mul _).mul_const _).const_add _
  refine ((Complex.ofRealCLM.hasDerivAt.add_const _).div h (one_add_ne_zero r z)).congr_deriv ?_
  simp
  congr 1
  linear_combination -(r ^ 2 : ℂ) * Complex.I_sq

theorem contDiff_inv_one_add :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 + p.1 * p.2 * Complex.I : ℂ)⁻¹ :=
  (contDiff_const.add (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul contDiff_const)).inv
      fun _ => one_add_ne_zero _ _

theorem contDiff_motion : ContDiff ℝ ∞ (Function.uncurry motion) := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × Slice 1 => entries p.2 :=
    (entries.contDiff.restrict_scalars ℝ).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × Slice 1 => (p.1, (entries p.2).2.2.re) :=
    contDiff_fst.prodMk (Complex.reCLM.contDiff.comp h0.snd.snd)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => stretch p.1 p.2 := by
    simp only [stretch, div_eq_mul_inv]
    exact (Complex.ofRealCLM.contDiff.comp ((contDiff_const.add (contDiff_fst.pow 2)).sqrt
      fun p : ℝ × ℝ => (by positivity : 1 + p.1 ^ 2 ≠ 0))).mul contDiff_inv_one_add
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => arcPoint p.1 p.2 := by
    simp only [arcPoint, div_eq_mul_inv]
    exact ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)).mul contDiff_inv_one_add
  exact (entries.symm.contDiff.restrict_scalars ℝ).comp (((h2.comp h1).mul h0.fst).prodMk
    (((h2.comp h1).mul h0.snd.fst).prodMk (h3.comp h1)))

/-- The derivative of the motion. -/
theorem entries_fderiv_motion (r : ℝ) (Q v : Slice 1) : entries (fderiv ℝ (motion r) Q v) =
    (stretch r (entries Q).2.2.re * (entries v).1 + (entries v).2.2.re *
        (-(√(1 + r ^ 2) * r * Complex.I) / (1 + r * (entries Q).2.2.re * Complex.I) ^ 2) *
          (entries Q).1,
      stretch r (entries Q).2.2.re * (entries v).2.1 + (entries v).2.2.re *
        (-(√(1 + r ^ 2) * r * Complex.I) / (1 + r * (entries Q).2.2.re * Complex.I) ^ 2) *
          (entries Q).2.1,
      (entries v).2.2.re * ((1 + r ^ 2) / (1 + r * (entries Q).2.2.re * Complex.I) ^ 2)) := by
  have h0 : HasDerivAt (fun τ : ℝ => Q + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add Q
  have h1 := ((contDiff_motion.comp (contDiff_prodMk_right r)).differentiable (by simp) (Q +
    (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 h0
  have h2 := (entries : Slice 1 →L[ℂ] ℂ × ℂ × ℂ).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt 0 h1
  rw [zero_smul, add_zero] at h2
  have h3 : HasDerivAt (fun τ : ℝ => entries (Q + τ • v)) (entries v) 0 :=
    ((entries : Slice 1 →L[ℂ] ℂ × ℂ × ℂ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h0
  have h4 : HasDerivAt (fun τ : ℝ => (entries (Q + τ • v)).2.2.re) (entries v).2.2.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h3.snd.snd
  have hQ : (entries Q).2.2.re = (entries (Q + (0 : ℝ) • v)).2.2.re := by rw [zero_smul, add_zero]
  have h5 := (hasDerivAt_stretch r _).scomp_of_eq 0 h4 hQ
  have h6 := (hasDerivAt_arcPoint r _).scomp_of_eq 0 h4 hQ
  have h7 := HasDerivAt.prodMk (h5.mul h3.fst) (HasDerivAt.prodMk (h5.mul h3.snd.fst) h6)
  refine (h2.unique (h7.congr_of_eventuallyEq (.of_forall fun τ => entries_motion r _))).trans ?_
  simp only [zero_smul, add_zero, Function.comp_apply, Complex.real_smul]
  ring_nf

theorem sqrt_sq (r : ℝ) : (√(1 + r ^ 2) : ℂ) ^ 2 = 1 + r ^ 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

theorem stretch_ne_zero (r z : ℝ) : stretch r z ≠ 0 :=
  div_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))) (one_add_ne_zero r z)

theorem arcPoint_sq_add (r z : ℝ) : arcPoint r z ^ 2 + stretch r z ^ 2 * (1 - z ^ 2) = 1 := by
  rw [arcPoint, stretch, div_pow, div_pow, sqrt_sq, div_mul_eq_mul_div, ← add_div,
    div_eq_one_iff_eq (pow_ne_zero 2 (one_add_ne_zero r z))]
  linear_combination (r ^ 2 - r ^ 2 * z ^ 2 : ℂ) * Complex.I_sq

theorem injective_arcPoint (r : ℝ) : Function.Injective (arcPoint r) := fun z z' h => by
  rw [arcPoint, arcPoint, div_eq_div_iff (one_add_ne_zero r z) (one_add_ne_zero r z')] at h
  have h1 : ((1 + r ^ 2) * (z - z') : ℂ) = 0 := by
    linear_combination h - (r ^ 2 * (z' - z) : ℂ) * Complex.I_sq
  have h2 : ((1 + r ^ 2) * (z - z') : ℝ) = 0 := by exact_mod_cast h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (by positivity))

theorem conj_one_add (r z : ℝ) : conj (1 + r * z * Complex.I) = 1 - r * z * Complex.I := by
  simp [sub_eq_add_neg]

theorem one_add_mul_conj (r z : ℝ) :
    (1 - r * z * Complex.I) * (1 + r * z * Complex.I) = 1 + r ^ 2 * z ^ 2 := by
  linear_combination -(r ^ 2 * z ^ 2 : ℂ) * Complex.I_sq

theorem conj_ne_zero (r z : ℝ) : (1 - r * z * Complex.I : ℂ) ≠ 0 := fun h => by
  simpa using congrArg Complex.re h

theorem conj_stretch_mul (r z : ℝ) :
    conj (stretch r z) * stretch r z = (1 + r ^ 2) / (1 + r ^ 2 * z ^ 2) := by
  rw [stretch, map_div₀, conj_one_add, Complex.conj_ofReal, div_mul_div_comm, one_add_mul_conj,
    ← sq, sqrt_sq]

theorem conj_stretch_mul_deriv (r z : ℝ) : conj (stretch r z) *
    (-(√(1 + r ^ 2) * r * Complex.I) / (1 + r * z * Complex.I) ^ 2) =
      -((1 + r ^ 2) * r) * (r * z + Complex.I) / (1 + r ^ 2 * z ^ 2) ^ 2 := by
  rw [stretch, map_div₀, conj_one_add, Complex.conj_ofReal, ← one_add_mul_conj,
    div_mul_div_comm, div_eq_div_iff (mul_ne_zero (conj_ne_zero r z)
      (pow_ne_zero 2 (one_add_ne_zero r z))) (pow_ne_zero 2 (mul_ne_zero (conj_ne_zero r z)
        (one_add_ne_zero r z)))]
  have h := sqrt_sq r
  have h1 : (r * z + Complex.I : ℂ) = Complex.I * (1 - r * z * Complex.I) := by
    linear_combination (r * z : ℂ) * Complex.I_sq
  rw [h1]
  linear_combination -(r * Complex.I * (1 - r * z * Complex.I) ^ 2 *
    (1 + r * z * Complex.I) ^ 2 : ℂ) * h

theorem conj_arcPoint_mul_deriv (r z : ℝ) : conj (arcPoint r z) *
    ((1 + r ^ 2) / (1 + r * z * Complex.I) ^ 2) =
      (1 + r ^ 2) * (z - r * Complex.I) * (1 - r * z * Complex.I) / (1 + r ^ 2 * z ^ 2) ^ 2 := by
  have h1 : conj (z + r * Complex.I) = z - r * Complex.I := by simp [sub_eq_add_neg]
  rw [arcPoint, map_div₀, conj_one_add, h1, ← one_add_mul_conj,
    div_mul_div_comm, div_eq_div_iff (mul_ne_zero (conj_ne_zero r z)
      (pow_ne_zero 2 (one_add_ne_zero r z))) (pow_ne_zero 2 (mul_ne_zero (conj_ne_zero r z)
        (one_add_ne_zero r z)))]
  ring

/-- The first diagonal entry of a Hermitian matrix. -/
theorem ofReal_re {Q : Slice 1} (hQ : Q ∈ roundSphere) :
    ((entries Q).2.2.re : ℂ) = (entries Q).2.2 :=
  Complex.ext rfl (mem_sphere_iff.1 hQ).1.2.symm

/-- The primitive of the Liouville form on the moved spheres. -/
def primitive (r : ℝ) (Q : Slice 1) : ℝ :=
  -(1 + r ^ 2) * (r * (entries Q).2.2.re / (1 + r ^ 2 * (entries Q).2.2.re ^ 2) +
    Real.arctan (r * (entries Q).2.2.re))

theorem contDiff_primitive : ContDiff ℝ ∞ (Function.uncurry primitive) := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × Slice 1 => (entries p.2).2.2.re :=
    Complex.reCLM.contDiff.comp ((entries.contDiff.restrict_scalars ℝ).comp contDiff_snd).snd.snd
  exact (contDiff_const.add (contDiff_fst.pow 2)).neg.mul (((contDiff_fst.mul h0).div
    (contDiff_const.add ((contDiff_fst.pow 2).mul (h0.pow 2))) fun p => by positivity).add
      (contDiff_fst.mul h0).arctan)

theorem fderiv_primitive (r : ℝ) (Q v : Slice 1) : fderiv ℝ (primitive r) Q v =
    (entries v).2.2.re * (-2 * r * (1 + r ^ 2) / (1 + r ^ 2 * (entries Q).2.2.re ^ 2) ^ 2) := by
  have h0 := (Complex.reCLM.comp (((ContinuousLinearMap.snd ℂ ℂ ℂ).comp
    ((ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ)).comp (entries : Slice 1 →L[ℂ] ℂ × ℂ × ℂ))).restrictScalars
      ℝ)).hasFDerivAt (x := Q)
  have h1 (z : ℝ) : HasDerivAt (fun z : ℝ => -(1 + r ^ 2) * (r * z / (1 + r ^ 2 * z ^ 2) +
      Real.arctan (r * z))) (-2 * r * (1 + r ^ 2) / (1 + r ^ 2 * z ^ 2) ^ 2) z := by
    have h2 : (1 + r ^ 2 * z ^ 2) ≠ 0 := by positivity
    have h3 := (((hasDerivAt_id z).const_mul r).div
      ((((hasDerivAt_id z).pow 2).const_mul (r ^ 2)).const_add 1) h2).add
        ((hasDerivAt_id z).const_mul r).arctan
    refine (h3.const_mul (-(1 + r ^ 2))).congr_deriv ?_
    simp only [id, Pi.pow_apply]
    field_simp
    ring
  refine (congrArg (· v) ((h1 _).comp_hasFDerivAt Q h0).fderiv).trans ?_
  simp [mul_comm]

open FurtherTheory.SymplecticKhovanov in
/-- **The motion is exact.** -/
theorem isExactPath_motion (hc : IsCompact roundSphere)
    (hs : HigherBord.IsSubmanifold (2 * 1) roundSphere) :
    IsExactPath (2 * 1) (fun _ => fibre 1 fun k => (symmetricPoints 1 k : ℂ))
      roundSphere motion where
  isCompact := hc
  isSubmanifold := hs
  contDiff := contDiff_motion
  zero Q hQ := by
    refine entries.injective ((entries_motion 0 Q).trans ?_)
    simp [stretch, arcPoint, ofReal_re hQ]
  mapsTo r _ Q hQ := by
    have h := (mem_sphere_iff.1 hQ).2
    rw [mem_fibre_iff, entries_motion]
    have h1 := arcPoint_sq_add r (entries Q).2.2.re
    rw [ofReal_re hQ] at h1
    linear_combination h1 + stretch r (entries Q).2.2.re ^ 2 * h
  injOn r _ Q hQ Q' hQ' h := by
    have h1 := congrArg entries h
    rw [entries_motion, entries_motion, Prod.ext_iff, Prod.ext_iff] at h1
    obtain ⟨h1, h2, h3⟩ := h1
    have h4 := injective_arcPoint r h3
    simp only [h4, mul_right_inj' (stretch_ne_zero r _)] at h1 h2
    refine entries.injective (Prod.ext h1 (Prod.ext h2 ?_))
    rw [← ofReal_re hQ, ← ofReal_re hQ', h4]
  injective_fderiv r _ Q hQ v hv h := by
    have h1 := congrArg entries h
    obtain ⟨⟨h2, h3⟩, -⟩ := (mem_tangent_sphere_iff hQ).1 hv
    rw [entries_fderiv_motion, map_zero, Prod.ext_iff, Prod.ext_iff] at h1
    obtain ⟨h4, h5, h6⟩ := h1
    have h7 : ((1 + r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    push_cast at h7
    have h8 := (mul_eq_zero.1 h6).resolve_right
      (div_ne_zero h7 (pow_ne_zero 2 (one_add_ne_zero r _)))
    simp only [h8, zero_mul, add_zero, Prod.fst_zero, Prod.snd_zero, mul_eq_zero,
      stretch_ne_zero, false_or] at h4 h5
    refine entries.injective ((Prod.ext h4 (Prod.ext h5 ?_)).trans (map_zero _).symm)
    exact Complex.ext (Complex.ofReal_eq_zero.1 h8) h3
  exact := ⟨primitive, contDiff_primitive, fun r _ Q hQ v hv => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := mem_sphere_iff.1 hQ
    obtain ⟨⟨h4, h5⟩, -⟩ := (mem_tangent_sphere_iff hQ).1 hv
    rw [fderiv_primitive, liouvilleForm, symplecticForm_eq, entries_motion, entries_fderiv_motion]
    rw [← ofReal_re hQ, h1] at h3
    simp only [h1, h4]
    generalize (entries Q).2.2.re = z at *
    generalize (entries v).2.2.re = w at *
    generalize (entries Q).1 = x at *
    generalize (entries v).1 = y at *
    rw [← Complex.add_im, ← Complex.im_ofReal_mul 2, ← Complex.add_im]
    have h6 : conj (stretch r z * x) * (stretch r z * y + w * (-(√(1 + r ^ 2) * r * Complex.I) /
        (1 + r * z * Complex.I) ^ 2) * x) + conj (stretch r z * conj x) * (stretch r z * conj y +
          w * (-(√(1 + r ^ 2) * r * Complex.I) / (1 + r * z * Complex.I) ^ 2) * conj x) +
        (2 : ℝ) * (conj (arcPoint r z) * (w * ((1 + r ^ 2) / (1 + r * z * Complex.I) ^ 2))) =
        ((1 + r ^ 2) / (1 + r ^ 2 * z ^ 2) * (2 * (conj x * y).re) + w * (2 * (1 + r ^ 2) *
          (z * (1 - 2 * r ^ 2 + r ^ 2 * z ^ 2))) / (1 + r ^ 2 * z ^ 2) ^ 2 : ℝ) +
          (w * (-4 * r * (1 + r ^ 2) / (1 + r ^ 2 * z ^ 2) ^ 2) : ℝ) * Complex.I := by
      have h7 : conj x * y + x * conj y = (2 * (conj x * y).re : ℝ) := by
        rw [← Complex.add_conj, map_mul, Complex.conj_conj]
      simp only [map_mul, Complex.conj_conj]
      push_cast at h7 ⊢
      linear_combination (conj x * y + x * conj y) * conj_stretch_mul r z +
        2 * w * (x * conj x) * conj_stretch_mul_deriv r z + 2 * w * conj_arcPoint_mul_deriv r z +
        (1 + r ^ 2 : ℂ) / (1 + r ^ 2 * z ^ 2) * h7 +
        2 * w * (-((1 + r ^ 2) * r) * (r * z + Complex.I) / (1 + r ^ 2 * z ^ 2) ^ 2) * h3 +
        (2 * w * (1 + r ^ 2) * r ^ 2 * z / (1 + r ^ 2 * z ^ 2) ^ 2 : ℂ) * Complex.I_sq
    have h8 (a b : ℝ) : ((a : ℂ) + b * Complex.I).im = b := by simp
    rw [h6, h8]
    ring⟩

end FurtherNotions.AbouzaidSmith.Sphere
