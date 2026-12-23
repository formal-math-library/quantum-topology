/-
Bounds for the four-form of a connection on a vector space, and for the three-form of two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointForm

/-!
# Bounds for the four-form of a connection

The four-form of a smooth connection on a vector space, and the three-form for two of them, are
smooth, bounded by continuous functions times the lengths of the arguments, and compatible with
translations.

## Main results

* `FurtherProofs.InstantonKnot.exists_abs_pointForm_le`,
  `FurtherProofs.InstantonKnot.exists_abs_pointTransgression_le`: the bounds.
* `FurtherProofs.InstantonKnot.pointTransgression_comp_add_right`: translations.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {θ θ' a : P → P →L[ℝ] ℍ[ℝ]}

/-- The curvature is continuous. -/
theorem continuous_localCurvature (hθ : ContDiff ℝ 1 θ) (s t : P) :
    Continuous fun p => localCurvature θ univ p s t := by
  have h1 := hθ.continuous_fderiv (by simp)
  have h2 := hθ.continuous
  simp only [localCurvature, fderivWithin_univ]
  fun_prop

/-- The four-form is continuous. -/
theorem continuous_pointForm (hθ : ContDiff ℝ 1 θ) (s t u v : P) :
    Continuous fun p => pointForm θ p s t u v := by
  have h := continuous_localCurvature hθ
  exact (((h s t).inner (h u v)).sub ((h s u).inner (h t v))).add ((h s v).inner (h t u))

/-- A bound for the curvature. -/
theorem exists_norm_localCurvature_le (hθ : ContDiff ℝ 1 θ) : ∃ N : P → ℝ, Continuous N ∧
    (∀ p, 0 ≤ N p) ∧ ∀ p s t, ‖localCurvature θ univ p s t‖ ≤ N p * (‖s‖ * ‖t‖) := by
  refine ⟨fun p => 2 * ‖fderiv ℝ θ p‖ + 2 * ‖θ p‖ ^ 2, ?_, fun p => by positivity, fun p s t => ?_⟩
  · have h1 := hθ.continuous_fderiv (by simp)
    have h2 := hθ.continuous
    fun_prop
  · have h1 (s t : P) : ‖fderiv ℝ θ p s t‖ ≤ ‖fderiv ℝ θ p‖ * (‖s‖ * ‖t‖) := by
      rw [← mul_assoc]
      exact (fderiv ℝ θ p).le_opNorm₂ s t
    have h2 (s t : P) : ‖θ p s * θ p t‖ ≤ ‖θ p‖ ^ 2 * (‖s‖ * ‖t‖) := by
      rw [norm_mul]
      calc _ ≤ ‖θ p‖ * ‖s‖ * (‖θ p‖ * ‖t‖) := by
            gcongr <;> exact (θ p).le_opNorm _
        _ = _ := by ring
    rw [localCurvature, fderivWithin_univ]
    have h3 := norm_add_le (fderiv ℝ θ p s t - fderiv ℝ θ p t s) (θ p s * θ p t - θ p t * θ p s)
    have h4 := norm_sub_le (fderiv ℝ θ p s t) (fderiv ℝ θ p t s)
    have h5 := norm_sub_le (θ p s * θ p t) (θ p t * θ p s)
    have h6 := h1 t s
    have h7 := h2 t s
    rw [mul_comm ‖t‖] at h6 h7
    linarith [h1 s t, h2 s t]

/-- **A bound for the four-form.** -/
theorem exists_abs_pointForm_le (hθ : ContDiff ℝ 1 θ) : ∃ N : P → ℝ, Continuous N ∧
    ∀ p s t u v, |pointForm θ p s t u v| ≤ N p * (‖s‖ * ‖t‖ * ‖u‖ * ‖v‖) := by
  obtain ⟨N, h1, h2, h3⟩ := exists_norm_localCurvature_le hθ
  refine ⟨fun p => 3 * N p ^ 2, by fun_prop, fun p s t u v => ?_⟩
  have h (s t u v : P) : |⟪localCurvature θ univ p s t, localCurvature θ univ p u v⟫| ≤
      N p ^ 2 * (‖s‖ * ‖t‖ * ‖u‖ * ‖v‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ N p * (‖s‖ * ‖t‖) * (N p * (‖u‖ * ‖v‖)) := by
          have := h2 p
          gcongr <;> exact h3 _ _ _
      _ = _ := by ring
  have e1 := h s t u v
  have e2 := h s u t v
  have e3 := h s v t u
  rw [show ‖s‖ * ‖u‖ * ‖t‖ * ‖v‖ = ‖s‖ * ‖t‖ * ‖u‖ * ‖v‖ by ring] at e2
  rw [show ‖s‖ * ‖v‖ * ‖t‖ * ‖u‖ = ‖s‖ * ‖t‖ * ‖u‖ * ‖v‖ by ring] at e3
  rw [abs_le] at e1 e2 e3 ⊢
  constructor <;> rw [pointForm] <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

private theorem exists_abs_curvatureProduct_le (hθ : ContDiff ℝ 1 θ) (ha : Continuous a) :
    ∃ N : P → ℝ, Continuous N ∧
      ∀ p s t u, |curvatureProduct θ a p s t u| ≤ N p * (‖s‖ * ‖t‖ * ‖u‖) := by
  obtain ⟨N, h1, h2, h3⟩ := exists_norm_localCurvature_le hθ
  refine ⟨fun p => 3 * (‖a p‖ * N p), by fun_prop, fun p s t u => ?_⟩
  have h (s t u : P) : |⟪a p s, localCurvature θ univ p t u⟫| ≤
      ‖a p‖ * N p * (‖s‖ * ‖t‖ * ‖u‖) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc _ ≤ ‖a p‖ * ‖s‖ * (N p * (‖t‖ * ‖u‖)) := by
          gcongr
          exacts [(a p).le_opNorm _, h3 _ _ _]
      _ = _ := by ring
  have e1 := h s t u
  have e2 := h t s u
  have e3 := h u s t
  rw [show ‖t‖ * ‖s‖ * ‖u‖ = ‖s‖ * ‖t‖ * ‖u‖ by ring] at e2
  rw [show ‖u‖ * ‖s‖ * ‖t‖ = ‖s‖ * ‖t‖ * ‖u‖ by ring] at e3
  rw [abs_le] at e1 e2 e3 ⊢
  constructor <;> rw [curvatureProduct] <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- **A bound for the three-form.** -/
theorem exists_abs_pointTransgression_le (hθ : ContDiff ℝ 1 θ) (hθ' : ContDiff ℝ 1 θ') :
    ∃ N : P → ℝ, Continuous N ∧
      ∀ p s t u, |pointTransgression θ θ' p s t u| ≤ N p * (‖s‖ * ‖t‖ * ‖u‖) := by
  have ha : Continuous (θ' - θ) := hθ'.continuous.sub hθ.continuous
  have hm : ContDiff ℝ 1 ((1 / 2 : ℝ) • (θ + θ')) := (hθ.add hθ').const_smul (1 / 2 : ℝ)
  obtain ⟨N₁, c1, h1⟩ := exists_abs_curvatureProduct_le hθ ha
  obtain ⟨N₂, c2, h2⟩ := exists_abs_curvatureProduct_le hm ha
  obtain ⟨N₃, c3, h3⟩ := exists_abs_curvatureProduct_le hθ' ha
  refine ⟨fun p => 1 / 6 * (N₁ p + 4 * N₂ p + N₃ p), by fun_prop, fun p s t u => ?_⟩
  have e1 := abs_le.1 (h1 p s t u)
  have e2 := abs_le.1 (h2 p s t u)
  have e3 := abs_le.1 (h3 p s t u)
  rw [pointTransgression, abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]

/-- The three-form is differentiable. -/
theorem differentiable_pointTransgression (hθ : ContDiff ℝ 2 θ) (hθ' : ContDiff ℝ 2 θ')
    (s t u : P) : Differentiable ℝ fun p => pointTransgression θ θ' p s t u := fun p => by
  have ha : DifferentiableAt ℝ (θ' - θ) p := (hθ'.sub hθ).differentiable (by simp) p
  have hm : ContDiff ℝ 2 ((1 / 2 : ℝ) • (θ + θ')) := (hθ.add hθ').const_smul (1 / 2 : ℝ)
  exact (((differentiableAt_curvatureProduct hθ.contDiffAt ha s t u).add
    ((differentiableAt_curvatureProduct hm.contDiffAt ha s t u).const_mul 4)).add
      (differentiableAt_curvatureProduct hθ'.contDiffAt ha s t u)).const_mul (1 / 6)

/-- The curvature of a translated connection. -/
theorem localCurvature_comp_add_right (c p s t : P) :
    localCurvature (fun q => θ (q + c)) univ p s t = localCurvature θ univ (p + c) s t := by
  simp only [localCurvature, fderivWithin_univ, fderiv_comp_add_right]

/-- **The three-form of translated connections.** -/
theorem pointTransgression_comp_add_right (c p s t u : P) :
    pointTransgression (fun q => θ (q + c)) (fun q => θ' (q + c)) p s t u =
      pointTransgression θ θ' (p + c) s t u := by
  have h : (1 / 2 : ℝ) • ((fun q => θ (q + c)) + fun q => θ' (q + c)) =
    fun q => ((1 / 2 : ℝ) • (θ + θ')) (q + c) := rfl
  simp only [pointTransgression, curvatureProduct, h, localCurvature_comp_add_right]
  rfl

end FurtherProofs.InstantonKnot
