/-
The derivative of a function after half twists.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Box
import Canon.Lemmas.FurtherProofs.ContactClass.TurningForm

/-!
# The derivative of a function after half twists

* `HalfTwist.IsTwist.exists_hasFDerivAt_cutoff`: the derivative of the cut-off.
* `HalfTwist.IsTwistBox.dC_eq`: the derivative of the function in the box.
-/

open Set Function Filter Topology ContactClass
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

namespace IsTwist

variable {m : ℕ} {ε : ℝ} {χ a : ℝ → ℝ} (h : IsTwist m ε χ a)

include h

/-- The cut-off is not negative. -/
theorem cutoff_nonneg (r : ℝ) : 0 ≤ χ r := by
  rw [← h.cutoff_eq_zero (max r 14) (le_max_right _ _)]
  exact h.antitone_cutoff (le_max_left _ _)

/-- The cut-off is at most one. -/
theorem cutoff_le_one (r : ℝ) : χ r ≤ 1 := by
  rw [← h.cutoff_eq_one (min r 5) (min_le_right _ _)]
  exact h.antitone_cutoff (min_le_left _ _)

/-- The derivative of the cut-off as a function of the plane. -/
theorem exists_hasFDerivAt_cutoff (v : ℂ) :
    ∃ c : ℝ, c ≤ 0 ∧ -(1 / 2) < c * ‖v‖ ∧ (c = 0 ∨ 3 ≤ ‖v‖) ∧ (χ ‖v‖ = 0 → c = 0) ∧
      HasFDerivAt (fun z : ℂ => χ ‖z‖) (c • innerSL ℝ v) v := by
  rcases lt_or_ge ‖v‖ 3 with hv | hv
  · refine ⟨0, le_rfl, by norm_num, Or.inl rfl, fun _ => rfl, ?_⟩
    rw [zero_smul]
    refine (hasFDerivAt_const (1 : ℝ) v).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hv] with z hz
    exact h.cutoff_eq_one _ ((le_of_lt hz).trans (by norm_num))
  · have hv0 : 0 < ‖v‖ := by linarith
    refine ⟨deriv χ ‖v‖ / ‖v‖, div_nonpos_of_nonpos_of_nonneg ?_ hv0.le, ?_, Or.inr hv,
      fun h0 => ?_, ?_⟩
    · exact h.antitone_cutoff.deriv_nonpos
    · rw [div_mul_cancel₀ _ hv0.ne']
      exact h.neg_half_lt_deriv _
    · have h1 : IsLocalMin χ ‖v‖ := .of_forall fun r => by
        rw [h0]
        exact h.cutoff_nonneg r
      rw [h1.deriv_eq_zero, zero_div]
    · have h1 := ((hasStrictFDerivAt_norm_sq v).hasFDerivAt.sqrt (by positivity))
      simp only [Real.sqrt_sq (norm_nonneg _)] at h1
      refine (((h.contDiff_cutoff.differentiable (by simp)) ‖v‖).hasDerivAt.comp_hasFDerivAt v
        h1).congr_fderiv ?_
      ext w
      simp
      field_simp

end IsTwist

/-- The derivative of `exp (i t) (v + X κ)` in the direction `q`, up to the factor `exp (i t)`: the
derivative of `κ` is `l`, that of `v` is `z` and that of `X` is `c` times the product with `v`. -/
def twistVelocity (v z κ l : ℂ) (X c : ℝ) (q : ℝ × ℂ) : ℂ :=
  q.1 * (Complex.I * (v + X * κ) + X * l) + (z * q.2 + (c * (conj v * (z * q.2)).re : ℝ) * κ)

/-- The derivative of the cut-off along a line. -/
theorem hasDerivAt_cutoff {χ : ℝ → ℝ} {c : ℝ} {ζ : ℂ}
    (hχ : HasFDerivAt (fun z : ℂ => χ ‖z‖) (c • innerSL ℝ (ζ ^ 2 - 1)) (ζ ^ 2 - 1)) (w : ℂ) :
    HasDerivAt (fun r : ℝ => χ ‖(ζ + r * w) ^ 2 - 1‖) (c * (conj (ζ ^ 2 - 1) * (2 * ζ * w)).re)
      0 := by
  have h2 : HasDerivAt (fun r : ℝ => ζ + r * w) w 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const w).const_add ζ
  have h3 : HasDerivAt (fun r : ℝ => (ζ + r * w) ^ 2 - 1) (2 * ζ * w) 0 := by
    simpa using (h2.pow 2).sub_const 1
  have h := hχ.comp_hasDerivAt_of_eq 0 h3 (by simp)
  rwa [smul_apply, innerSL_apply_apply, Complex.inner, smul_eq_mul, mul_comm (2 * ζ * w)] at h

/-- The derivative of the function after the half twists along a line. -/
theorem hasDerivAt_twistModel {χ a : ℝ → ℝ} {c a' : ℝ} {p : ℝ × ℂ}
    (hχ : HasFDerivAt (fun z : ℂ => χ ‖z‖) (c • innerSL ℝ (p.2 ^ 2 - 1)) (p.2 ^ 2 - 1))
    (ha : HasDerivAt a a' p.1) (q : ℝ × ℂ) :
    HasDerivAt (fun r : ℝ => twistModel χ a (p + r • q))
      (Complex.exp (p.1 * Complex.I) * twistVelocity (p.2 ^ 2 - 1) (2 * p.2)
        (1 - Complex.exp (a p.1 * Complex.I)) (-(a' * Complex.I * Complex.exp (a p.1 * Complex.I)))
        (χ ‖p.2 ^ 2 - 1‖) c q) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => p.1 + r * q.1) q.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const q.1).const_add p.1
  have h2 : HasDerivAt (fun r : ℝ => p.2 + r * q.2) q.2 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const q.2).const_add p.2
  have h3 : HasDerivAt (fun r : ℝ => (p.2 + r * q.2) ^ 2 - 1) (2 * p.2 * q.2) 0 := by
    simpa using (h2.pow 2).sub_const 1
  have h5 := (h1.ofReal_comp.mul_const Complex.I).cexp
  have h6 := ((ha.comp_of_eq 0 h1 (by simp)).ofReal_comp.mul_const Complex.I).cexp.const_sub 1
  have h7 := h5.mul (h3.add ((hasDerivAt_cutoff hχ q.2).ofReal_comp.mul h6))
  refine (h7.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun r => ?_)
  · simp [twistVelocity]
    ring
  · simp [twistModel]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {s F : M → ℂ} {Φ : ℝ × ℂ → M} {ε : ℝ}

/-- The derivative of the function after the half twists in the box. -/
theorem IsTwistBox.dC_eq (hΦ : IsTwistBox o s Φ ε) (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F)
    {χ a : ℝ → ℝ} (hFΦ : ∀ p ∈ box ε, F (Φ p) = twistModel χ a p) {p : ℝ × ℂ} (hp : p ∈ box ε)
    {c a' : ℝ}
    (hχ : HasFDerivAt (fun z : ℂ => χ ‖z‖) (c • innerSL ℝ (p.2 ^ 2 - 1)) (p.2 ^ 2 - 1))
    (ha : HasDerivAt a a' p.1) (q : ℝ × ℂ) :
    dC F (Φ p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p q) =
      Complex.exp (p.1 * Complex.I) * twistVelocity (p.2 ^ 2 - 1) (2 * p.2)
        (1 - Complex.exp (a p.1 * Complex.I)) (-(a' * Complex.I * Complex.exp (a p.1 * Complex.I)))
        (χ ‖p.2 ^ 2 - 1‖) c q := by
  have hd := hF.mdifferentiable (by simp) (Φ p)
  have hd' := (hΦ.isLocalDiffeomorphAt p hp).contMDiffAt.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply p hd hd' q
  rw [mfderiv_eq_fderiv] at h1
  refine h1.symm.trans ?_
  have h2 : HasDerivAt (fun r : ℝ => p + r • q) q 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
  have h3 := (mdifferentiableAt_iff_differentiableAt.1
    (hd.comp p hd')).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
  refine h3.unique ((hasDerivAt_twistModel hχ ha q).congr_of_eventuallyEq ?_)
  filter_upwards [h2.continuousAt.eventually ((isOpen_box ε).mem_nhds (by simpa using hp))]
    with r hr
  exact hFΦ _ hr

end FurtherProofs.ContactClass.HalfTwist
