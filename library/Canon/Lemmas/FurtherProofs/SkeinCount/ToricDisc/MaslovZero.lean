/-
The toric brane of ℂ³ has Maslov class zero.
-/
import Canon.Lemmas.BareCurves.MaslovZero
import Canon.Lemmas.BareCurves.VolumePhase
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Chain

/-!
# The phase of the toric brane

The product of the three coordinate forms of `ℂ³` is real on the toric brane.

## Main result

* `SkeinCount.ToricDisc.isMaslovZero_torus`: the toric brane has Maslov class zero.
-/

open BareCurves Manifold
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SkeinCount.ToricDisc

/-- The determinant of three real combinations of three vectors. -/
private theorem exists_complexDet_eq (a b c : Fin 3 → ℝ) (P Q R : Fin 3 → ℂ) :
    ∃ r : ℝ, complexDet (fun k => (a k : ℂ) • P + (b k : ℂ) • Q + (c k : ℂ) • R) =
      r * (P 0 * Q 1 * R 2 - P 0 * Q 2 * R 1 - P 1 * Q 0 * R 2 + P 1 * Q 2 * R 0 +
        P 2 * Q 0 * R 1 - P 2 * Q 1 * R 0) := by
  refine ⟨a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 + a 1 * b 2 * c 0 + a 2 * b 0 * c 1 -
    a 2 * b 1 * c 0, ?_⟩
  rw [complexDet_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The determinant of the tangent vectors of the toric brane is real. -/
private theorem im_complexDet {z w : ℂ} (hz : z * conj z = 1) {r : ℝ} (hr : r ≠ 0)
    (a b c : Fin 3 → ℝ) : (complexDet fun k => ![z * (a k * Complex.I * r +
      (conj w * (b k + c k * Complex.I)).re / r), b k + c k * Complex.I,
        conj (z * (a k * Complex.I * w + (b k + c k * Complex.I)))]).im = 0 := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  have h1 : (fun k => ![z * (a k * Complex.I * r + (conj w * (b k + c k * Complex.I)).re / r),
      b k + c k * Complex.I, conj (z * (a k * Complex.I * w + (b k + c k * Complex.I)))]) =
      fun k => (a k : ℂ) • ![z * Complex.I * r, 0, -(conj z * Complex.I * conj w)] +
        (b k : ℂ) • ![z * w.re / r, 1, conj z] +
          (c k : ℂ) • ![z * w.im / r, Complex.I, -(conj z * Complex.I)] := by
    refine funext fun k => funext fun j => ?_
    fin_cases j
    · simp
      ring
    · simp
    · simp
      ring
  have h2 : conj w = w.re - w.im * Complex.I := by apply Complex.ext <;> simp
  obtain ⟨t, ht⟩ := exists_complexDet_eq a b c
    ![z * Complex.I * r, 0, -(conj z * Complex.I * conj w)] ![z * w.re / r, 1, conj z]
    ![z * w.im / r, Complex.I, -(conj z * Complex.I)]
  refine (congrArg Complex.im ((congrArg complexDet h1).trans (ht.trans (congrArg ((t : ℂ) * ·)
    (?_ : _ = ((2 * r + (w.re ^ 2 + w.im ^ 2) / r : ℝ) : ℂ)))))).trans ?_
  · rw [h2]
    push_cast
    simp
    field_simp
    linear_combination (2 * r ^ 2 + w.re ^ 2 + w.im ^ 2 : ℂ) * hz + z * conj z *
      (w.re * w.im * Complex.I - (2 * r ^ 2 + w.re ^ 2 + w.im ^ 2)) * Complex.I_sq
  · rw [← Complex.ofReal_mul, Complex.ofReal_im]

/-- **The toric brane has Maslov class zero.** -/
theorem isMaslovZero_torus : IsMaslovZero symplectic (acs 0) torus := by
  suffices h : ∃ Ω, IsRealVolumeForm (acs 0) torus Ω from
    h.choose_spec.isMaslovZero isTamed_acs_zero (isLagrangianEmbedding_brane isTube_punctured)
  refine exists_isRealVolumeForm_of_im_eq_zero
    (A := fun _ => .pi ![.fst ℝ ℂ (ℂ × ℂ), (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ)),
      (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))]) (g := fun _ => 1)
    (fun a x ha => ?_) (fun x v => ?_) (fun x w => ?_) contMDiff_const (fun _ => one_ne_zero)
    fun m v => ?_
  · exact (ContinuousLinearMap.contMDiff _).contMDiffAt.comp x
      (((contMDiff_snd_tangentBundle_modelSpace (ℂ × ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ)).contMDiffAt).comp x ha)
  · have h : structureMap 0 x.2.2 v = (Complex.I * v.1, Complex.I * v.2.1, Complex.I * v.2.2) :=
      (structureMap_apply 0 x.2.2 v).trans (by simp)
    refine funext fun j => ?_
    fin_cases j
    exacts [congrArg Prod.fst h, congrArg (fun b => b.2.1) h, congrArg (fun b => b.2.2) h]
  · refine ⟨(w 0, w 1, w 2), funext fun j => ?_⟩
    fin_cases j <;> rfl
  · have h0 := isTube_punctured.horizontal_ne_zero m.1 m.2
    have h1 : (‖horizontal m.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    have h2 (k) := fderiv_braneFormula h0 (div_mul_cancel₀ (horizontal (v k)) h0).symm
    have h3 := im_complexDet (z := horizontal m.1 / ‖horizontal m.1‖) (w := level m.1) (by
        rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, ← pow_two, Complex.ofReal_pow, div_self (pow_ne_zero 2 h1)])
      (r := √(1 + ‖level m.1‖ ^ 2)) (by positivity)
      (fun k => (horizontal (v k) / horizontal m.1).im) (fun k => v k 2)
      fun k => (horizontal (v k) / horizontal m.1).re
    rw [one_mul, ← h3]
    refine congrArg Complex.im (congrArg complexDet (funext fun k => ?_))
    have h4 : threefoldDeriv torus m (v k) = _ :=
      (DFunLike.congr_fun (braneDeriv_eq h0) (v k)).trans (h2 k)
    rw [h4]
    refine funext fun j => ?_
    fin_cases j <;> rfl

end SkeinCount.ToricDisc
