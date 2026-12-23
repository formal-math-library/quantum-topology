/-
The loop of clutching maps of singular bundle data is not null-homotopic in `SO(3)`.
-/
import Canon.Lemmas.InstantonFloer.KleinSection
import Mathlib.Analysis.Complex.Circle

/-!
# The clutching loop is not null-homotopic

The loop `θ ↦ ρ(e^{iθ})` of clutching maps of singular bundle data lifts to the unit quaternions
as `θ ↦ cos (θ/2) j + sin (θ/2) k`, which changes sign over the circle.  So it does not extend to
a continuous map of the disc, or of the plane, into `SO(3)`: an `SO(3)` bundle over the two-sphere
glued from two discs by this loop has non-zero second Stiefel–Whitney class.

## Main results

* `InstantonFloer.not_exists_continuous_eq_clutchingMap`: no continuous map of the plane into
  `SO(3)` agrees with the clutching map on the unit circle.
-/

open Metric
open scoped Quaternion

noncomputable section

namespace InstantonFloer

/-- The unit quaternion `cos (θ/2) j + sin (θ/2) k` over the clutching map at `e^{iθ}`. -/
def clutchingLift (θ : ℝ) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨⟨0, 0, Real.cos (θ / 2), Real.sin (θ / 2)⟩, mem_sphere_zero_iff_norm.2
    (norm_eq_one_of_coordinates _ (by simp))⟩

/-- The imaginary quaternion in the plane of `j` and `k` conjugates `i` and `j` to these. -/
theorem conj_imaginary_jk (a b : ℝ) :
    (⟨0, 0, a, b⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ * star (⟨0, 0, a, b⟩ : ℍ[ℝ]) =
        ⟨0, -(a ^ 2 + b ^ 2), 0, 0⟩ ∧
      (⟨0, 0, a, b⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ * star (⟨0, 0, a, b⟩ : ℍ[ℝ]) =
        ⟨0, 0, a ^ 2 - b ^ 2, 2 * a * b⟩ := by
  constructor <;> ext <;> simp [QuaternionAlgebra.mk_mul_mk] <;> ring

/-- The lift of the clutching loop is continuous. -/
theorem continuous_clutchingLift : Continuous clutchingLift :=
  (continuous_imaginary continuous_const (Real.continuous_cos.comp (continuous_id.div_const 2))
    (Real.continuous_sin.comp (continuous_id.div_const 2))).subtype_mk _

/-- The lift changes sign after one turn. -/
theorem clutchingLift_two_pi : clutchingLift (2 * Real.pi) = -clutchingLift 0 := by
  apply Subtype.ext
  change (⟨0, 0, Real.cos (2 * Real.pi / 2), Real.sin (2 * Real.pi / 2)⟩ : ℍ[ℝ]) =
    -⟨0, 0, Real.cos (0 / 2), Real.sin (0 / 2)⟩
  ext <;> simp

/-- The first two columns of the clutching map at `e^{iθ}` are the pair of the lift. -/
theorem colPair_clutchingMap_exp (θ : ℝ) :
    colPair (clutchingMap (Complex.exp (θ * Complex.I))) = Quaternion.adPair (clutchingLift θ) := by
  have hne : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hc : Real.cos (Complex.exp (θ * Complex.I)).arg = Real.cos θ := by
    rw [Complex.cos_arg hne, Complex.norm_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_re, div_one]
  have hs : Real.sin (Complex.exp (θ * Complex.I)).arg = Real.sin θ := by
    rw [Complex.sin_arg, Complex.norm_exp_ofReal_mul_I, Complex.exp_ofReal_mul_I_im, div_one]
  have h : θ = 2 * (θ / 2) := by ring
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [h]
    exact Real.cos_two_mul' _
  have hsin : Real.sin θ = 2 * Real.cos (θ / 2) * Real.sin (θ / 2) := by
    conv_lhs => rw [h]
    rw [Real.sin_two_mul]
    ring
  obtain ⟨h1, h2⟩ := conj_imaginary_jk (Real.cos (θ / 2)) (Real.sin (θ / 2))
  have hq : Quaternion.adPair (clutchingLift θ) =
      (⟨0, -(Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2), 0, 0⟩,
        ⟨0, 0, Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2,
          2 * Real.cos (θ / 2) * Real.sin (θ / 2)⟩) := Prod.ext h1 h2
  rw [hq, Real.cos_sq_add_sin_sq]
  simp [colPair, clutchingMap, hc, hs, hcos, hsin]

/-- No continuous map of the plane into `SO(3)` agrees with the clutching map on the unit
circle: the clutching loop is not null-homotopic. -/
theorem not_exists_continuous_eq_clutchingMap :
    ¬ ∃ c : ℂ → SO3, Continuous c ∧ ∀ z : ℂ, ‖z‖ = 1 → c z = clutchingMap z := by
  rintro ⟨c, hc, hcz⟩
  let F : C(ℂ, Quaternion.ImPairs) :=
    ⟨fun z => ⟨colPair (c z), colPair_mem _⟩, (continuous_colPair.comp hc).subtype_mk _⟩
  obtain ⟨p₀, hp₀⟩ := Quaternion.exists_adPair_eq (colPair_mem (c 1))
  obtain ⟨t, ⟨-, ht⟩, -⟩ := Quaternion.isCoveringMap_adPairCover.existsUnique_continuousMap_lifts
    F 1 p₀ (Subtype.ext hp₀)
  have htc : ∀ θ : ℝ, Quaternion.adPair (t (Complex.exp (θ * Complex.I))) =
      Quaternion.adPair (clutchingLift θ) := fun θ =>
    (congrArg Subtype.val (congrFun ht _)).trans
      ((congrArg colPair (hcz _ (Complex.norm_exp_ofReal_mul_I θ))).trans
        (colPair_clutchingMap_exp θ))
  have hturn : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hzero : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  have hcont : Continuous fun θ : ℝ => t (Complex.exp (θ * Complex.I)) := by fun_prop
  have h0 : clutchingLift 0 ≠ -clutchingLift 0 := fun h => by
    have : Real.cos (0 / 2) = -Real.cos (0 / 2) :=
      congrArg (fun q : sphere (0 : ℍ[ℝ]) 1 => (q : ℍ[ℝ]).imJ) h
    norm_num at this
  rcases Quaternion.adPair_eq_iff.1 (htc 0) with h | h
  · have h' := congrFun (Quaternion.isCoveringMap_adPairCover.eq_of_comp_eq hcont
      continuous_clutchingLift (funext fun θ => Subtype.ext (htc θ)) 0 h.symm) (2 * Real.pi)
    rw [hturn, ← hzero] at h'
    exact h0 (h.trans (h'.trans clutchingLift_two_pi))
  · have h' := congrFun (Quaternion.isCoveringMap_adPairCover.eq_of_comp_eq hcont
      (continuous_neg.comp continuous_clutchingLift) (funext fun θ => Subtype.ext
        ((htc θ).trans (Quaternion.adPair_neg _).symm)) 0 (by simp [h])) (2 * Real.pi)
    rw [hturn, ← hzero] at h'
    simp only [Function.comp_apply, clutchingLift_two_pi, neg_neg] at h'
    exact h0 (h.trans (congrArg Neg.neg h'))

end InstantonFloer

end
