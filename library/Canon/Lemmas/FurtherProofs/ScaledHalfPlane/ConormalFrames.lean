/-
The complex linear frames of conormal planes.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.ScaledFrames
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.TamePath

/-!
# Complex linear frames of conormal planes

The frames `conormalFrame σ m t` of Lagrangian planes extend to complex linear maps, which are
injective for all parameters.  Two numbers and the product of the directions decide whether the
planes at the two ends of a chord are transverse.

## Main definitions

* `ScaledHalfPlane.conormalMap σ m t`: the complex linear frames.
* `ScaledHalfPlane.endValue ℓ m t`: the number of an end.

## Main results

* `ScaledHalfPlane.standardForm_conormalMap`: the planes are Lagrangian.
* `ScaledHalfPlane.eq_zero_of_conormalMap_eq`: the condition for transverse planes.
-/

open Set
open scoped ContDiff
open FloerAnalysis (CR.realSubspace Continuation.standardForm)

noncomputable section

namespace ScaledHalfPlane

/-- The complex linear map that extends `conormalFrame σ m t`. -/
def conormalMap (σ m : ℝ) (t : Fin 2 → ℝ) : (Fin 2 → ℂ) →L[ℝ] Fin 2 → ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i => (∑ j, t j * v j) * t i -
        (σ + Complex.I) * (v i - m * (∑ j, t j * v j) * t i)
      map_add' := fun v w => by
        ext i
        simp only [Pi.add_apply, Fin.sum_univ_two]
        ring
      map_smul' := fun c v => by
        ext i
        simp only [Pi.smul_apply, Fin.sum_univ_two, Complex.real_smul, RingHom.id_apply]
        ring }

/-- The entries of a frame. -/
theorem conormalMap_apply (σ m : ℝ) (t : Fin 2 → ℝ) (v : Fin 2 → ℂ) (i : Fin 2) :
    conormalMap σ m t v i = (∑ j, t j * v j) * t i -
      (σ + Complex.I) * (v i - m * (∑ j, t j * v j) * t i) :=
  rfl

/-- The frames are complex linear. -/
theorem conormalMap_I_smul (σ m : ℝ) (t : Fin 2 → ℝ) (v : Fin 2 → ℂ) :
    conormalMap σ m t (Complex.I • v) = Complex.I • conormalMap σ m t v := by
  ext i
  simp only [conormalMap_apply, Pi.smul_apply, Fin.sum_univ_two, smul_eq_mul]
  ring

/-- The frames at real vectors. -/
theorem conormalMap_ofReal (σ m : ℝ) (t a : Fin 2 → ℝ) :
    conormalMap σ m t (fun i => (a i : ℂ)) = conormalFrame σ m t a := by
  ext i
  simp [conormalMap_apply, conormalFrame]

/-- Real vectors have real entries. -/
theorem exists_ofReal_eq {d : ℕ} {a : Fin d → ℂ} (ha : a ∈ CR.realSubspace d) :
    ∃ b : Fin d → ℝ, a = fun i => (b i : ℂ) :=
  ⟨fun i => (a i).re, (reVector_of_mem ha).symm⟩

/-- The frames are injective. -/
theorem eq_zero_of_conormalMap_eq_zero {σ m : ℝ} {t : Fin 2 → ℝ} {v : Fin 2 → ℂ}
    (h : conormalMap σ m t v = 0) : v = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  rw [conormalMap_apply, Fin.sum_univ_two, Pi.zero_apply] at h0 h1
  set x := (t 0 : ℂ) * v 0 + t 1 * v 1 with hx
  have h2 : x * ((t 0 ^ 2 + t 1 ^ 2 : ℝ) - (σ + Complex.I) * (1 - m * (t 0 ^ 2 + t 1 ^ 2) : ℝ)) =
      0 := by
    push_cast
    linear_combination t 0 * h0 + t 1 * h1 - (σ + Complex.I) * hx
  have hσ : (σ + Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hx0 : x = 0 := by
    refine (mul_eq_zero.1 h2).resolve_right fun h3 => ?_
    have h4 := congrArg Complex.im h3
    have h5 := congrArg Complex.re h3
    simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.re_mul_ofReal, Complex.im_mul_ofReal, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im, Complex.zero_re, Complex.zero_im] at h4 h5
    have h6 : 1 - m * (t 0 ^ 2 + t 1 ^ 2) = 0 := by linarith
    rw [h6, mul_zero, sub_zero] at h5
    rw [h5] at h6
    simp at h6
  have h3 (i : Fin 2) : v i = 0 := by
    have h4 := congrFun h i
    rw [conormalMap_apply, Fin.sum_univ_two, ← hx, hx0] at h4
    simpa [hσ] using h4
  exact funext h3

/-- The real part of a frame at a real vector. -/
theorem re_conormalMap (σ m : ℝ) (t a : Fin 2 → ℝ) (i : Fin 2) :
    (conormalMap σ m t (fun i => (a i : ℂ)) i).re =
      (∑ j, t j * a j) * t i - σ * (a i - m * (∑ j, t j * a j) * t i) := by
  simp [conormalMap_apply, Complex.mul_re, Complex.mul_im]

/-- The imaginary part of a frame at a real vector. -/
theorem im_conormalMap (σ m : ℝ) (t a : Fin 2 → ℝ) (i : Fin 2) :
    (conormalMap σ m t (fun i => (a i : ℂ)) i).im =
      -(a i - m * (∑ j, t j * a j) * t i) := by
  simp [conormalMap_apply, Complex.mul_re, Complex.mul_im]

/-- The images of the real vectors are Lagrangian. -/
theorem standardForm_conormalMap (σ m : ℝ) (t : Fin 2 → ℝ) {a b : Fin 2 → ℂ}
    (ha : a ∈ CR.realSubspace 2) (hb : b ∈ CR.realSubspace 2) :
    Continuation.standardForm 2 (conormalMap σ m t a) (conormalMap σ m t b) = 0 := by
  obtain ⟨a, rfl⟩ := exists_ofReal_eq ha
  obtain ⟨b, rfl⟩ := exists_ofReal_eq hb
  rw [FloerAnalysis.Continuation.standardForm_apply, Fin.sum_univ_two]
  simp only [re_conormalMap, im_conormalMap, Fin.sum_univ_two]
  ring

/-- The number that decides which Lagrangian subspaces of frames are transverse. -/
def endValue (ℓ m : ℝ) (t : Fin 2 → ℝ) : ℝ :=
  ∑ j, t j ^ 2 + ℓ * (1 - m * ∑ j, t j ^ 2)

/-- The condition that the two subspaces at the ends are transverse. -/
theorem eq_zero_of_conormalMap_eq {ℓ m m' : ℝ} {t t' : Fin 2 → ℝ} (hℓ : ℓ ≠ 0)
    (hd : endValue ℓ m t * endValue (-ℓ) m' t' ≠ (∑ j, t j * t' j) ^ 2) {a b : Fin 2 → ℂ}
    (ha : a ∈ CR.realSubspace 2) (hb : b ∈ CR.realSubspace 2)
    (h : conormalMap 0 m t a = conormalMap ℓ m' t' b) : a = 0 := by
  obtain ⟨a, rfl⟩ := exists_ofReal_eq ha
  obtain ⟨b, rfl⟩ := exists_ofReal_eq hb
  have h1 (i : Fin 2) := congrArg Complex.im (congrFun h i)
  have h2 (i : Fin 2) := congrArg Complex.re (congrFun h i)
  simp only [re_conormalMap, im_conormalMap, Fin.sum_univ_two, zero_mul, sub_zero] at h1 h2
  simp only [endValue, Fin.sum_univ_two] at hd
  set x := t 0 * a 0 + t 1 * a 1 with hx
  set y := t' 0 * b 0 + t' 1 * b 1 with hy
  have h3 : (t 0 ^ 2 + t 1 ^ 2 + ℓ * (1 - m * (t 0 ^ 2 + t 1 ^ 2))) * x =
      (t 0 * t' 0 + t 1 * t' 1) * y := by
    linear_combination t 0 * h2 0 + t 1 * h2 1 - ℓ * t 0 * h1 0 - ℓ * t 1 * h1 1 + ℓ * hx
  have h4 : (t' 0 ^ 2 + t' 1 ^ 2 + -ℓ * (1 - m' * (t' 0 ^ 2 + t' 1 ^ 2))) * y =
      (t 0 * t' 0 + t 1 * t' 1) * x := by
    linear_combination - t' 0 * h2 0 - t' 1 * h2 1 - ℓ * hy
  have h5 : x = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hd)
    linear_combination (t' 0 ^ 2 + t' 1 ^ 2 + -ℓ * (1 - m' * (t' 0 ^ 2 + t' 1 ^ 2))) * h3 +
      (t 0 * t' 0 + t 1 * t' 1) * h4
  have h6 : y = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hd)
    linear_combination (t 0 ^ 2 + t 1 ^ 2 + ℓ * (1 - m * (t 0 ^ 2 + t 1 ^ 2))) * h4 +
      (t 0 * t' 0 + t 1 * t' 1) * h3
  refine funext fun i => ?_
  have h7 := h1 i
  have h8 := h2 i
  rw [h5, h6] at h7 h8
  have h9 : b i = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hℓ
    linarith
  have h10 : a i = 0 := by linarith
  rw [h10]
  rfl

/-- The frames depend smoothly on the parameters. -/
theorem contDiffOn_conormalMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X}
    {σ : X → ℝ} {f : X → ℝ × (Fin 2 → ℝ)} (hσ : ContDiffOn ℝ ∞ σ S) (hf : ContDiffOn ℝ ∞ f S) :
    ContDiffOn ℝ ∞ (fun x => conormalMap (σ x) (f x).1 (f x).2) S := by
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun i => ?_
  have h1 : ContDiffOn ℝ ∞ (fun x => (σ x : ℂ)) S := Complex.ofRealCLM.contDiff.comp_contDiffOn hσ
  have h2 : ContDiffOn ℝ ∞ (fun x => ((f x).1 : ℂ)) S :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hf.fst
  have h3 (j : Fin 2) : ContDiffOn ℝ ∞ (fun x => ((f x).2 j : ℂ)) S :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_pi.1 hf.snd j)
  have h4 : ContDiffOn ℝ ∞ (fun x => ∑ j, ((f x).2 j : ℂ) * v j) S :=
    ContDiffOn.sum fun j _ => (h3 j).mul contDiffOn_const
  exact (h4.mul (h3 i)).sub ((h1.add contDiffOn_const).mul
    (contDiffOn_const.sub ((h2.mul h4).mul (h3 i))))

end ScaledHalfPlane

end
