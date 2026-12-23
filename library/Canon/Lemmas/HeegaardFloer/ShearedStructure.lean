/-
Almost complex structures on the plane with a variable shear, tamed by the standard area form.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.NearlySymmetricPlane
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
# Sheared almost complex structures of the plane

For a function `f` on the plane, the endomorphism of the tangent space at `x` with the matrix
`(f, -(1 + f²); 1, -f)` has square `-1`; it is multiplication by `i` where `f` vanishes, and it
tames the standard area form everywhere.  When `f` is smooth it is a smooth almost complex
structure.  Such structures give nearly symmetric structures of the plane, as its own first
symmetric product, other than the complex structure.

## Main definitions and results

* `HeegaardFloer.ShearedStructure.shearedJ f`: the field of endomorphisms.
* `HeegaardFloer.ShearedStructure.isNearlySymmetricPathFor_shearedJ`: it is nearly symmetric
  for a set on which the smooth function `f` vanishes and the standard area form.
* `HeegaardFloer.ShearedStructure.outerBump`: a smooth function that vanishes exactly on the
  closed disk of radius `3`.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer
namespace ShearedStructure

open NearlySymmetricPlane

/-- The real part of the coordinate of the plane, as a real linear map. -/
noncomputable def rePart : (Fin 1 → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))

/-- The imaginary part of the coordinate of the plane, as a real linear map. -/
noncomputable def imPart : (Fin 1 → ℂ) →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1))

/-- The field of endomorphisms with the matrix `(f, -(1 + f²); 1, -f)` in the real and imaginary
parts. -/
noncomputable def shearedJ (f : (Fin 1 → ℂ) → ℝ) (x : Fin 1 → ℂ) :
    (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  (f x • rePart - (1 + f x ^ 2) • imPart).smulRight (fun _ => (1 : ℂ)) +
    (rePart - f x • imPart).smulRight (fun _ => Complex.I)

/-- The value of the sheared structure. -/
theorem shearedJ_apply (f : (Fin 1 → ℂ) → ℝ) (x v : Fin 1 → ℂ) (k : Fin 1) :
    shearedJ f x v k =
      ⟨f x * (v 0).re - (1 + f x ^ 2) * (v 0).im, (v 0).re - f x * (v 0).im⟩ := by
  apply Complex.ext <;> simp [shearedJ, rePart, imPart, -Complex.ofReal_pow]

/-- Its square is `-1`. -/
theorem shearedJ_shearedJ (f : (Fin 1 → ℂ) → ℝ) (x v : Fin 1 → ℂ) :
    shearedJ f x (shearedJ f x v) = -v := by
  funext k
  rw [Subsingleton.elim k 0, shearedJ_apply, shearedJ_apply]
  apply Complex.ext <;> simp <;> ring

/-- Where the function vanishes it is multiplication by `i`. -/
theorem shearedJ_of_eq_zero {f : (Fin 1 → ℂ) → ℝ} {x : Fin 1 → ℂ} (h : f x = 0)
    (v : Fin 1 → ℂ) : shearedJ f x v = Complex.I • v := by
  funext k
  rw [Subsingleton.elim k 0, shearedJ_apply, h]
  apply Complex.ext <;> simp

/-- It tames the standard area form: the pairing of `i v` with `J v` is positive for `v ≠ 0`. -/
theorem im_conj_mul_shearedJ_pos (f : (Fin 1 → ℂ) → ℝ) (x : Fin 1 → ℂ) {v : Fin 1 → ℂ}
    (hv : v ≠ 0) : 0 < ((starRingEnd ℂ) (v 0) * shearedJ f x v 0).im := by
  have h0 : (v 0).re ≠ 0 ∨ (v 0).im ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun k => by rw [Subsingleton.elim k 0]; exact Complex.ext h.1 h.2)
  rw [shearedJ_apply]
  have e : ((starRingEnd ℂ) (v 0) *
      (⟨f x * (v 0).re - (1 + f x ^ 2) * (v 0).im, (v 0).re - f x * (v 0).im⟩ : ℂ)).im =
      ((v 0).re - f x * (v 0).im) ^ 2 + (v 0).im ^ 2 := by
    simp
    ring
  rw [e]
  rcases eq_or_ne (v 0).im 0 with h | h
  · have h' := h0.resolve_right (not_not.2 h)
    rw [h]
    simp only [mul_zero, sub_zero]
    positivity
  · positivity

/-- The derivative of the identity map of the plane, as its first symmetric product. -/
theorem mfderiv_id_one (p w : Fin 1 → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 1 → ℂ)
      (fun x : Fin 1 → ℂ => x) p w = w := by
  have h : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin 1 => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin 1 → ℂ)
      (fun x : Fin 1 → ℂ => x) p (ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) := by
    refine ⟨continuousAt_id, ?_⟩
    simp only [mfld_simps]
    exact hasFDerivWithinAt_id _ _
  rw [h.mfderiv]
  rfl

/-- A smooth field of endomorphisms of a vector space, the same for all parameters, is a smooth
map of the tangent bundle. -/
theorem contMDiffOn_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → E →L[ℝ] E} (hL : ContDiff ℝ ∞ L) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) E =>
        (⟨a.2.1, L a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) E))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  refine ContMDiff.contMDiffOn fun a => ?_
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) E => a.2.proj) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).comp contMDiff_snd
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) E => L a.2.1 a.2.2) :=
    (hL.contMDiff.comp h1).clm_apply
      ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp contMDiff_snd)
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨h1.contMDiffAt, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact h2.contMDiffAt

/-- A smooth field of endomorphisms of a vector space with square `-1`, the same for all
parameters, is a smooth path of almost complex structures. -/
theorem isAlmostComplexPath_field {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → E →L[ℝ] E} (hL : ContDiff ℝ ∞ L) (hsq : ∀ x v, L x (L x v) = -v) :
    IsAlmostComplexPath 𝓘(ℝ, E) (X := E) (fun _ => L) :=
  ⟨fun _ _ p v => hsq p v, contMDiffOn_field hL⟩

/-- For a smooth function the sheared structure is a smooth field. -/
theorem contDiff_shearedJ {f : (Fin 1 → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (shearedJ f) := by
  unfold shearedJ
  exact (((hf.smul contDiff_const).sub ((contDiff_const.add (hf.pow 2)).smul
    contDiff_const)).smulRight contDiff_const).add
      ((contDiff_const.sub (hf.smul contDiff_const)).smulRight contDiff_const)

/-- With a smooth function that vanishes on `V`, the sheared structure is nearly symmetric for
`V` and the standard area form. -/
theorem isNearlySymmetricPathFor_shearedJ {f : (Fin 1 → ℂ) → ℝ} (hf : ContDiff ℝ ∞ f)
    {V : Set (Fin 1 → ℂ)} (hV : ∀ x ∈ V, f x = 0) :
    IsNearlySymmetricPathFor (fun p : Fin 1 → ℂ => p) V planeMetric
      (fun _ => shearedJ f) := by
  refine ⟨isAlmostComplexPath_field (contDiff_shearedJ hf) (shearedJ_shearedJ f),
    fun s _ x hx v => shearedJ_of_eq_zero (hV x hx) v, fun s _ p _ v w hv hw => ?_⟩
  rw [mfderiv_id_one, mfderiv_id_one] at hw
  have hw' : w = shearedJ f p v := hw
  rw [Fin.sum_univ_one, hw', planeMetric_inner_I_mul]
  exact im_conj_mul_shearedJ_pos f p hv

/-- Multiplication by `i` on the plane, as a real linear map. -/
noncomputable def planeI : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  (Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

/-- The map `planeI` multiplies by `i`. -/
theorem planeI_apply (v : Fin 1 → ℂ) : planeI v = Complex.I • v :=
  rfl

/-- A smooth function on the plane that is zero exactly on the closed disk of radius `3`. -/
noncomputable def outerBump (x : Fin 1 → ℂ) : ℝ :=
  expNegInvGlue ((x 0).re ^ 2 + (x 0).im ^ 2 - 9)

/-- The function is smooth. -/
theorem contDiff_outerBump : ContDiff ℝ ∞ outerBump :=
  expNegInvGlue.contDiff.comp
    ((((rePart).contDiff).pow 2).add ((imPart).contDiff.pow 2) |>.sub contDiff_const)

/-- The function vanishes on the three disks of radius `1 / 2` about `0`, `2` and `-2`. -/
theorem outerBump_eq_zero_of_mem_disks {x : Fin 1 → ℂ} (hx : x ∈ disks) : outerBump x = 0 := by
  have h3 : ‖x 0‖ ≤ 3 := by
    rcases hx with (h | h) | h <;> rw [Set.mem_ofPred_eq] at h
    · linarith
    · have := norm_le_norm_add_norm_sub' (x 0) 2
      norm_num at this
      linarith
    · have := norm_le_norm_add_norm_sub' (x 0) (-2)
      norm_num at this
      linarith
  refine expNegInvGlue.zero_of_nonpos ?_
  have h4 : ‖x 0‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg (x 0)]
  rw [Complex.sq_norm, Complex.normSq_apply] at h4
  nlinarith

/-- The function is positive outside that disk, for instance at the point `4`. -/
theorem outerBump_four : 0 < outerBump (fun _ => 4) := by
  refine expNegInvGlue.pos_of_pos ?_
  norm_num

end ShearedStructure
end HeegaardFloer
