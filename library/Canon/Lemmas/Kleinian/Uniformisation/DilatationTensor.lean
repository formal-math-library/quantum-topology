/-
Complex structures on the tangent planes of the plane and dilatations.
-/
import Canon.Lemmas.Kleinian.Uniformisation.Dilatation
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.WirtingerMap

/-!
# Complex structures in tensor form and dilatations

A real-linear `J` of the plane with `J² = -1` that turns in the positive sense has a dilatation
`μ`, of modulus less than one: a real-linear map intertwines `J` with multiplication by `i` exactly
when its conjugate linear part is `μ` times its complex linear one.  So a map of the plane is
holomorphic for a field of such `J` exactly when it has the dilatation of the field.

## Main definitions

* `Kleinian.Uniformisation.tensorDilatation`: the dilatation `μ` of `J`.

## Main results

* `norm_tensorDilatation_lt_one`, `map_eq_I_mul_iff`, `tensorDilatation_of_intertwine`.
* `isDilatationOn_of_tensor`, `IsDilatationOn.fderiv_tensor`: fields on an open set.
-/

open Complex Filter Set Topology
open StableMappingClass.Moduli FloerAnalysis.Beltrami
open scoped ComplexConjugate ContDiff

noncomputable section

namespace Kleinian.Uniformisation

variable {J J' L : ℂ →L[ℝ] ℂ}

/-- The dilatation of a complex structure of the real plane. -/
def tensorDilatation (J : ℂ →L[ℝ] ℂ) : ℂ := dbarMap J / (I + dzMap J)

/-- The complex linear part of a positive complex structure is `i t` with `t² = 1 + |β|²` and
`t > 0`, where `β` is the conjugate linear part. -/
theorem dzMap_facts (hJ : ∀ v, J (J v) = -v) (hpos : 0 < (J 1).im) :
    (dzMap J).re = 0 ∧ dzMap J ^ 2 + dbarMap J * conj (dbarMap J) = -1 ∧
      ‖dbarMap J‖ < (dzMap J).im ∧ I + dzMap J ≠ 0 := by
  set α := dzMap J
  set β := dbarMap J
  have h : ∀ v, -v = (α ^ 2 + β * conj β) * v + (β * (α + conj α)) * conj v := fun v => by
    rw [← hJ v, map_eq_dz_add_dbar J (J v), map_eq_dz_add_dbar J v, map_add, map_mul, map_mul, Complex.conj_conj]
    ring
  have h1 := h 1
  have h2 := h I
  simp only [map_one, conj_I, mul_one] at h1 h2
  have hA : α ^ 2 + β * conj β = -1 := by
    linear_combination (-1 / 2 : ℂ) * h1 + (I / 2) * h2 +
      ((α ^ 2 + β * conj β - β * (α + conj α) + 1) / 2) * I_mul_I
  have hB : β * (α + conj α) = 0 := by linear_combination -h1 - hA
  have hre : α.re = 0 := by
    rcases mul_eq_zero.1 hB with hβ | hα
    · rw [hβ, zero_mul, add_zero, sq] at hA
      have e1 := congrArg Complex.re hA
      have e2 := congrArg Complex.im hA
      simp at e1 e2
      have e3 : α.re * α.im = 0 := by linarith
      rcases mul_eq_zero.1 e3 with e | e
      · exact e
      · rw [e] at e1; nlinarith
    · have := congrArg Complex.re hα
      simp at this
      linarith
  have ht : α.im ^ 2 = 1 + ‖β‖ ^ 2 := by
    have e1 := congrArg Complex.re hA
    rw [Complex.mul_conj, add_re, ofReal_re, normSq_eq_norm_sq, sq, mul_re, hre] at e1
    simp at e1
    nlinarith
  have hJ1 : (J 1).im = α.im + β.im := by rw [map_eq_dz_add_dbar J 1]; simp [α, β]
  have habs := abs_im_le_norm β
  rw [abs_le] at habs
  have htpos : ‖β‖ < α.im := by nlinarith [norm_nonneg β, sq_nonneg (α.im + ‖β‖)]
  refine ⟨hre, hA, htpos, fun h0 => ?_⟩
  have := congrArg Complex.im h0
  simp at this
  linarith [norm_nonneg β]

/-- The dilatation of a positive complex structure has modulus less than one. -/
theorem norm_tensorDilatation_lt_one (hJ : ∀ v, J (J v) = -v) (hpos : 0 < (J 1).im) :
    ‖tensorDilatation J‖ < 1 := by
  obtain ⟨-, -, ht, hne⟩ := dzMap_facts hJ hpos
  rw [tensorDilatation, norm_div, div_lt_one (norm_pos_iff.2 hne)]
  have h := Complex.im_le_norm (I + dzMap J)
  simp at h
  linarith

/-- A real-linear map intertwines a positive `J` with multiplication by `i` exactly when its
conjugate linear part is the dilatation of `J` times its complex linear part. -/
theorem map_eq_I_mul_iff (hJ : ∀ v, J (J v) = -v) (hpos : 0 < (J 1).im) (L : ℂ →L[ℝ] ℂ) :
    (∀ v, L (J v) = I * L v) ↔ dbarMap L = tensorDilatation J * dzMap L := by
  obtain ⟨hre, hA, -, hne⟩ := dzMap_facts hJ hpos
  set α := dzMap J
  set β := dbarMap J
  set a := dzMap L
  set b := dbarMap L
  have hconj : conj α = -α := by
    apply Complex.ext <;> simp [hre]
  have hexp : ∀ v, L (J v) = (a * α + b * conj β) * v + (a * β - b * α) * conj v := fun v => by
    rw [map_eq_dz_add_dbar L, map_eq_dz_add_dbar J, map_add, map_mul, map_mul, Complex.conj_conj, hconj]
    ring
  rw [tensorDilatation, div_mul_eq_mul_div, eq_div_iff hne]
  constructor
  · intro h
    have e := fun v => (hexp v).symm.trans ((h v).trans (by rw [map_eq_dz_add_dbar L v]))
    have e1 := e 1
    have e2 := e I
    simp only [map_one, conj_I, mul_one] at e1 e2
    linear_combination (-1 / 2 : ℂ) * e1 + (-I / 2) * e2 +
      ((a * α + b * conj β - I * a - (a * β - b * α) + I * b) / 2) * I_mul_I
  · intro h v
    rw [hexp, map_eq_dz_add_dbar L v]
    have h1 : a * α + b * conj β = I * a := by
      refine mul_right_cancel₀ hne ?_
      linear_combination conj β * h + a * hA - a * I_mul_I
    have h2 : a * β - b * α = I * b := by linear_combination -h
    rw [h1, h2]
    ring

/-- If multiplication by `c ≠ 0` carries `J` to `J'`, their dilatations are related as those of an
invariant dilatation. -/
theorem tensorDilatation_of_intertwine {c : ℂ} (hc : c ≠ 0) (h : ∀ v, J' (c * v) = c * J v) :
    tensorDilatation J' * conj c = tensorDilatation J * c := by
  have he : ∀ w, J' w = dzMap J * w + (dbarMap J * (c / conj c)) * conj w := fun w => by
    have := h (w / c)
    rw [mul_div_cancel₀ _ hc] at this
    rw [this, map_eq_dz_add_dbar J, map_div₀]
    have hc' : conj c ≠ 0 := by simpa using hc
    field_simp
  obtain ⟨h1, h2⟩ := dz_dbar_of_eq he
  have hc' : conj c ≠ 0 := by simpa using hc
  rw [tensorDilatation, tensorDilatation, h1, h2]
  field_simp

variable {f : ℂ → ℂ} {z : ℂ} {U : Set ℂ} {Jf : ℂ → ℂ →L[ℝ] ℂ}

/-- A map holomorphic for a field of positive complex structures, with injective derivative, has
the dilatation of the field. -/
theorem isDilatationOn_of_tensor (hf : ContDiffOn ℝ 1 f U)
    (hJ : ∀ z ∈ U, ∀ v, Jf z (Jf z v) = -v) (hpos : ∀ z ∈ U, 0 < (Jf z 1).im)
    (hne : ∀ z ∈ U, fderiv ℝ f z ≠ 0)
    (h : ∀ z ∈ U, ∀ v, fderiv ℝ f z (Jf z v) = I * fderiv ℝ f z v) :
    IsDilatationOn (fun z => tensorDilatation (Jf z)) f U := by
  have he : ∀ z ∈ U, wirtingerBar f z = tensorDilatation (Jf z) * wirtinger f z := fun z hz =>
    (map_eq_I_mul_iff (hJ z hz) (hpos z hz) _).1 (h z hz)
  refine ⟨hf, fun z hz => ?_, he⟩
  have hw : wirtinger f z ≠ 0 := fun h0 => hne z hz (ContinuousLinearMap.ext fun v => by
    rw [fderiv_apply_eq f, he z hz, h0]; simp)
  rw [he z hz, normSq_mul]
  refine mul_lt_of_lt_one_left (normSq_pos.2 hw) ?_
  rw [normSq_eq_norm_sq]
  exact pow_lt_one₀ (norm_nonneg _) (norm_tensorDilatation_lt_one (hJ z hz) (hpos z hz)) two_ne_zero

/-- A map with the dilatation of a field of positive complex structures is holomorphic for it. -/
theorem IsDilatationOn.fderiv_tensor (h : IsDilatationOn (fun z => tensorDilatation (Jf z)) f U)
    (hz : z ∈ U) (hJ : ∀ v, Jf z (Jf z v) = -v) (hpos : 0 < (Jf z 1).im) (v : ℂ) :
    fderiv ℝ f z (Jf z v) = I * fderiv ℝ f z v :=
  (map_eq_I_mul_iff hJ hpos _).2 (h.equation z hz) v

/-- The dilatation of a smooth field of positive complex structures is smooth. -/
theorem contDiffOn_tensorDilatation {n : ℕ∞ω} (hJf : ContDiffOn ℝ n Jf U)
    (hJ : ∀ z ∈ U, ∀ v, Jf z (Jf z v) = -v) (hpos : ∀ z ∈ U, 0 < (Jf z 1).im) :
    ContDiffOn ℝ n (fun z => tensorDilatation (Jf z)) U := by
  have hd : ∀ v : ℂ, ContDiffOn ℝ n (fun z => Jf z v) U := fun v => hJf.clm_apply contDiffOn_const
  exact (((hd 1).add (contDiffOn_const.mul (hd I))).div_const 2).mul
    ((contDiffOn_const.add (((hd 1).sub (contDiffOn_const.mul (hd I))).div_const 2)).inv
      fun z hz => (dzMap_facts (hJ z hz) (hpos z hz)).2.2.2)

end Kleinian.Uniformisation
