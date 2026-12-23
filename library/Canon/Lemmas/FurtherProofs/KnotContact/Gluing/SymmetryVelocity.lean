/-
The velocities of the symmetries of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedDisc

/-!
# The symmetries move discs

The velocities of the affine maps of the half plane and of the scalings of the covectors are
independent along each disc that is no cylinder: if a combination of them is zero, then the
symmetries in its direction keep the disc.

## Main results

* `KnotContact.Gluing.exists_comp_eq_of_symmetryVelocity`: maps on which a velocity is zero.
* `KnotContact.Gluing.eq_zero_of_symmetryVelocity`: the symmetries move discs.
-/

open Set

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc im_affine)

/-- Maps on which the velocities of a symmetry are zero are kept by the symmetry. -/
theorem exists_comp_eq_of_symmetryVelocity {w : ℂ → Phase} {a b c : ℝ}
    (hw : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℝ w z)
    (h₀ : ∀ z : ℂ, 0 < z.im → symmetryVelocity w a b c z = 0) :
    ∃ τ : ℝ, τ ≠ 0 ∧ ∀ z : ℂ, 0 < z.im →
      w ((b * τ : ℝ) + Real.exp a * z) = scaleFibre (Real.exp (-c)) (w z) := by
  obtain ⟨g, hg, hg', hg0, hg1⟩ : ∃ g : ℝ → ℝ, (∀ t, HasDerivAt g (Real.exp (a * t)) t) ∧
      (∀ t, a * g t + 1 = Real.exp (a * t)) ∧ g 0 = 0 ∧ g 1 ≠ 0 := by
    obtain rfl | ha := eq_or_ne a 0
    · exact ⟨id, fun t => by simpa using hasDerivAt_id t, by simp, rfl, one_ne_zero⟩
    · refine ⟨fun t => (Real.exp (a * t) - 1) / a, fun t => ?_, fun t => ?_, by simp, ?_⟩
      · have := (((hasDerivAt_id t).const_mul a).exp.sub_const 1).div_const a
        simpa [mul_div_cancel_right₀ _ ha] using this
      · rw [mul_div_cancel₀ _ ha, sub_add_cancel]
      · exact div_ne_zero (sub_ne_zero.2 (by simpa using ha)) ha
  refine ⟨g 1, hg1, fun z hz => ?_⟩
  let p : ℝ → ℂ := fun t => (b * g t : ℝ) + Real.exp (a * t) * z
  have hp : ∀ t, 0 < (p t).im := fun t =>
    (mul_pos (Real.exp_pos (a * t)) hz).trans_eq (im_affine (b * g t) (Real.exp (a * t)) z).symm
  have hp' : ∀ t, HasDerivAt p (a * p t + b) t := fun t => by
    have h1 := (((hg t).const_mul b).ofReal_comp).add
      ((((hasDerivAt_id t).const_mul a).exp.ofReal_comp).mul_const z)
    refine h1.congr_deriv ?_
    have h2 : (a * g t + 1 : ℂ) = Real.exp (a * t) := by exact_mod_cast hg' t
    simp only [p, id]
    push_cast at h2 ⊢
    linear_combination -(b : ℂ) * h2
  have h1 : ∀ t, HasDerivAt (fun t => scaleFibre (Real.exp (c * t)) (w (p t))) 0 t := fun t => by
    have h2 := (hw _ (hp t)).hasFDerivAt.comp_hasDerivAt t (hp' t)
    have h3 := eq_neg_of_add_eq_zero_left (h₀ _ (hp t))
    rw [h3] at h2
    have h4 := (((hasDerivAt_id t).const_mul c).exp).smul
      ((ContinuousLinearMap.snd ℝ Space Space).hasFDerivAt.comp_hasDerivAt t h2)
    have h5 := ((ContinuousLinearMap.fst ℝ Space Space).hasFDerivAt.comp_hasDerivAt t h2).prodMk h4
    refine h5.congr_deriv (Prod.ext ?_ ?_)
    · simp
    · simp [mul_smul]
  have h2 := is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt)
    (fun t => (h1 t).deriv) 1 0
  have h3 := congrArg (scaleFibre (Real.exp (-c))) h2
  simp only [mul_one, mul_zero, Real.exp_zero, scaleFibre_scaleFibre, ← Real.exp_add,
    neg_add_cancel, p, hg0, Complex.ofReal_zero, Complex.ofReal_one, one_mul, zero_add] at h3
  simpa [scaleFibre] using h3

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ν : Type*} {V : Cylinders ν} {N : Phase → Phase}
  {k n : ℕ} {c : ν} {e : Fin k → ν}

/-- **The symmetries move discs.**  A combination of the velocities of the affine maps and of the
scalings is zero on a disc only if the disc is a cylinder. -/
theorem eq_zero_of_symmetryVelocity (h : IsSetting 𝒯 L R V) {T : Target} (hT : T ∈ 𝒯)
    {b : Fin k → ℝ} {w : ℂ → Phase} (hw : IsEndDisc T L R V b c e w) {a₀ b₀ c₀ : ℝ}
    (hne : c₀ = 0 ∨ (∀ s : ℝ, 0 < s → (T.scale s).IsSame T) ∧
      (k = 1 → ∑ i, V.action (e i) < V.action c))
    (h₀ : ∀ z : ℂ, 0 < z.im → symmetryVelocity w a₀ b₀ c₀ z = 0) : a₀ = 0 ∧ b₀ = 0 ∧ c₀ = 0 := by
  obtain ⟨τ, hτ, h1⟩ := exists_comp_eq_of_symmetryVelocity
    (fun z hz => (hw.contDiffAt hz).differentiableAt (by simp)) h₀
  obtain ⟨h2, h3, h4⟩ := hw.eq_one_of_comp h hT (Real.exp_pos _) (Real.exp_pos _)
    (hne.imp_left fun h => by rw [h, neg_zero, Real.exp_zero]) h1
  exact ⟨(Real.exp_eq_one_iff _).1 h2, (mul_eq_zero.1 h3).resolve_right hτ,
    neg_eq_zero.1 ((Real.exp_eq_one_iff _).1 h4)⟩

end KnotContact.Gluing
