/-
Every link of Euclidean 3-space is isotopic to a Morse link.
-/
import Canon.Knot.Morse
import Canon.Lemmas.Knot.Perturbation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Links in Morse position

A generic small vertical perturbation by a first harmonic, `z ↦ z + a cos t + b sin t`, makes a
link of `ℝ³` a Morse link: the pairs `(a, b)` for which the height of some component keeps a
degenerate critical point lie on finitely many differentiable curves of the plane, which have
measure zero.

## Main results

* `Knot.Perturbation.exists_trig_perturbation_morse`: a finite family of functions on the circle
  becomes a family of Morse functions after adding one generic small first harmonic.
* `Knot.Link.exists_isotopic_isMorse`: every link in `ℝ³` is isotopic to a Morse link.
-/

open Real MeasureTheory
open scoped Manifold ContDiff

namespace Knot

namespace Perturbation

/-- The image of a set of parameters under a plane curve that is differentiable at each of them
has measure zero. -/
theorem volume_image_curve_eq_zero {γ : ℝ → ℝ × ℝ} {U : Set ℝ}
    (hγ : ∀ s ∈ U, DifferentiableAt ℝ γ s) : volume (γ '' U) = 0 := by
  have hsub : γ '' U ⊆ (fun p : ℝ × ℝ => γ p.1) '' (U ×ˢ (Set.univ : Set ℝ)) := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(s, 0), ⟨hs, Set.mem_univ _⟩, rfl⟩
  refine measure_mono_null hsub ?_
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun p => (fderiv ℝ γ p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) ?_ ?_
  · intro p hp
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => γ p.1)
        ((fderiv ℝ γ p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      (hγ p.1 hp.1).hasFDerivAt.comp p hasFDerivAt_fst
    exact h2.hasFDerivWithinAt
  · intro p _
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro h
    have h3 : ((0 : ℝ), (1 : ℝ)) ∈ LinearMap.ker
        (((fderiv ℝ γ p.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
          ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
      simp
    rw [h] at h3
    simp at h3

/-- The image of a differentiable curve in the plane has measure zero. -/
theorem volume_range_curve_eq_zero (γ : ℝ → ℝ × ℝ) (hγ : Differentiable ℝ γ) :
    volume (Set.range γ) = 0 := by
  rw [← Set.image_univ]
  exact volume_image_curve_eq_zero fun s _ => hγ s

/-- The first derivative of `t ↦ g t + a cos t + b sin t`. -/
theorem deriv_add_trig (g : ℝ → ℝ) (hg : Differentiable ℝ g) (a b t : ℝ) :
    deriv (fun t => g t + a * cos t + b * sin t) t = deriv g t - a * sin t + b * cos t := by
  have h1 : HasDerivAt (fun t => g t + a * cos t + b * sin t)
      (deriv g t + a * (-sin t) + b * cos t) t :=
    (((hg t).hasDerivAt).add ((hasDerivAt_cos t).const_mul a)).add ((hasDerivAt_sin t).const_mul b)
  rw [h1.deriv]
  ring

/-- The second derivative of `t ↦ g t + a cos t + b sin t`. -/
theorem deriv_deriv_add_trig (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (a b t : ℝ) :
    deriv (deriv (fun t => g t + a * cos t + b * sin t)) t =
      deriv (deriv g) t - a * cos t - b * sin t := by
  have h0 : deriv (fun t => g t + a * cos t + b * sin t) =
      fun t => deriv g t - a * sin t + b * cos t := by
    funext s
    exact deriv_add_trig g hg a b s
  rw [h0]
  have h1 : HasDerivAt (fun t => deriv g t - a * sin t + b * cos t)
      (deriv (deriv g) t - a * cos t + b * (-sin t)) t :=
    (((hg' t).hasDerivAt).sub ((hasDerivAt_sin t).const_mul a)).add
      ((hasDerivAt_cos t).const_mul b)
  rw [h1.deriv]
  ring

/-- **A generic first harmonic makes functions on the circle Morse.**  For countably many
functions `g i` of class `C^3` and every `ε > 0` there are `a`, `b` of absolute value less than
`ε` such that every critical point of every `t ↦ g i t + a cos t + b sin t` is non-degenerate. -/
theorem exists_trig_perturbation_morse {ι : Type*} [Countable ι] (g : ι → ℝ → ℝ)
    (hg : ∀ i, ContDiff ℝ 3 (g i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℝ, |a| < ε ∧ |b| < ε ∧
      ∀ i t, deriv (fun t => g i t + a * cos t + b * sin t) t = 0 →
        deriv (deriv (fun t => g i t + a * cos t + b * sin t)) t ≠ 0 := by
  have hg1 : ∀ i, Differentiable ℝ (g i) := fun i => (hg i).differentiable (by norm_num)
  have hg2c : ∀ i, ContDiff ℝ 2 (deriv (g i)) := by
    intro i
    have h21 : (3 : WithTop ℕ∞) = 2 + 1 := by norm_num
    have h := hg i
    rw [h21] at h
    exact (contDiff_succ_iff_deriv.1 h).2.2
  have hg2 : ∀ i, Differentiable ℝ (deriv (g i)) := fun i =>
    (hg2c i).differentiable (by norm_num)
  have hg3 : ∀ i, Differentiable ℝ (deriv (deriv (g i))) := by
    intro i
    have h21 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
    have h := hg2c i
    rw [h21] at h
    exact ((contDiff_succ_iff_deriv.1 h).2.2).differentiable (by norm_num)
  let γ : ι → ℝ → ℝ × ℝ := fun i t =>
    (deriv (g i) t * sin t + deriv (deriv (g i)) t * cos t,
      -(deriv (g i) t * cos t) + deriv (deriv (g i)) t * sin t)
  have hγ : ∀ i, Differentiable ℝ (γ i) := by
    intro i
    apply Differentiable.prodMk
    · exact ((hg2 i).mul differentiable_sin).add ((hg3 i).mul differentiable_cos)
    · exact (((hg2 i).mul differentiable_cos).neg).add ((hg3 i).mul differentiable_sin)
  have hzero : volume (⋃ i, Set.range (γ i)) = 0 :=
    measure_iUnion_null fun i => volume_range_curve_eq_zero (γ i) (hγ i)
  have hbox : volume (Set.Ioo (-ε) ε ×ˢ Set.Ioo (-ε) ε : Set (ℝ × ℝ)) ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    simp [ENNReal.ofReal_eq_zero, not_le, hε]
  have hne : ¬ (Set.Ioo (-ε) ε ×ˢ Set.Ioo (-ε) ε : Set (ℝ × ℝ)) ⊆ ⋃ i, Set.range (γ i) :=
    fun hsub => hbox (measure_mono_null hsub hzero)
  obtain ⟨⟨a, b⟩, hab, hnot⟩ := Set.not_subset.1 hne
  refine ⟨a, b, abs_lt.2 hab.1, abs_lt.2 hab.2, ?_⟩
  intro i t h1 h2
  rw [deriv_add_trig (g i) (hg1 i)] at h1
  rw [deriv_deriv_add_trig (g i) (hg1 i) (hg2 i)] at h2
  apply hnot
  refine Set.mem_iUnion.2 ⟨i, t, ?_⟩
  have hs := sin_sq_add_cos_sq t
  have e1 : deriv (g i) t = a * sin t - b * cos t := by linarith
  have e2 : deriv (deriv (g i)) t = a * cos t + b * sin t := by linarith
  have ha : deriv (g i) t * sin t + deriv (deriv (g i)) t * cos t = a := by
    rw [e1, e2]
    linear_combination a * hs
  have hb : -(deriv (g i) t * cos t) + deriv (deriv (g i)) t * sin t = b := by
    rw [e1, e2]
    linear_combination b * hs
  exact Prod.ext ha hb

end Perturbation

namespace Link

open Perturbation

variable {n : ℕ}

/-- **Every link is isotopic to a Morse link.**  A link in `ℝ³` can be moved by a smooth isotopy,
an arbitrarily small vertical perturbation, to a link on which the height has only non-degenerate
critical points. -/
theorem exists_isotopic_isMorse
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB L' ∧ L'.IsMorse := by
  obtain ⟨ε, hε, hpert⟩ := L.exists_pos_forall_isotopic_add
  have hheight : ∀ i, ContDiff ℝ 3 (L.height i) := by
    intro i
    have h : ContDiff ℝ ∞ (L.height i) := contDiff_euclidean.1 (L.contDiff i) 2
    exact h.of_le ENat.LEInfty.out
  obtain ⟨a, b, ha, hb, hmorse⟩ := exists_trig_perturbation_morse (fun i => L.height i) hheight
    (half_pos hε)
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he : ‖e‖ = 1 := by simp [e]
  let q : Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun _ t => (a * cos t + b * sin t) • e
  have hq : ∀ i, ContDiff ℝ ∞ (q i) := fun _ =>
    ((contDiff_const.mul contDiff_cos).add (contDiff_const.mul contDiff_sin)).smul contDiff_const
  have hqper : ∀ i, Function.Periodic (q i) (2 * π) := by
    intro i t
    show (a * cos (t + 2 * π) + b * sin (t + 2 * π)) • e = (a * cos t + b * sin t) • e
    rw [cos_add_two_pi, sin_add_two_pi]
  have hq0 : ∀ i t, ‖q i t‖ ≤ ε := by
    intro i t
    show ‖(a * cos t + b * sin t) • e‖ ≤ ε
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    have h1 : |a * cos t| ≤ |a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg a) (abs_cos_le_one t)
    have h2 : |b * sin t| ≤ |b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg b) (abs_sin_le_one t)
    linarith [abs_add_le (a * cos t) (b * sin t)]
  have hq1 : ∀ i t, ‖deriv (q i) t‖ ≤ ε := by
    intro i t
    have hd : HasDerivAt (q i) ((a * (-sin t) + b * cos t) • e) t :=
      (((hasDerivAt_cos t).const_mul a).add ((hasDerivAt_sin t).const_mul b)).smul_const e
    rw [hd.deriv, norm_smul, he, mul_one, Real.norm_eq_abs]
    have h1 : |a * (-sin t)| ≤ |a| := by
      rw [abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg a) (abs_sin_le_one t)
    have h2 : |b * cos t| ≤ |b| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg b) (abs_cos_le_one t)
    linarith [abs_add_le (a * (-sin t)) (b * cos t)]
  obtain ⟨L', hL', hiso⟩ := hpert q hq hqper hq0 hq1
  refine ⟨L', hiso, ?_⟩
  intro i t
  have hh : L'.height i = fun t => L.height i t + a * cos t + b * sin t := by
    funext s
    show L' i s 2 = L i s 2 + a * cos s + b * sin s
    rw [hL' i s]
    simp [q, e, add_assoc]
  rw [hh]
  exact hmorse i t

end Link

end Knot
