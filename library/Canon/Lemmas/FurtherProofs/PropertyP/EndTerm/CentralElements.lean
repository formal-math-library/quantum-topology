import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Quaternion

/-!
# Quaternions that commute with all others are real

* `FurtherProofs.PropertyP.eq_coe_re_of_commute`: a quaternion which commutes with all others is
  real.
-/

open scoped Quaternion
open Set Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A quaternion which commutes with all others is real. -/
theorem eq_coe_re_of_commute {x : ℍ[ℝ]} (h : ∀ y : ℍ[ℝ], Commute x y) : x = (x.re : ℍ[ℝ]) := by
  obtain ⟨u, hu⟩ : ∃ u : ℍ[ℝ], u.re = 0 ∧ u.imI = 1 ∧ u.imJ = 0 ∧ u.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℍ[ℝ], v.re = 0 ∧ v.imI = 0 ∧ v.imJ = 1 ∧ v.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have h1 : (x * u).imJ = (u * x).imJ := by rw [(h u).eq]
  have h2 : (x * u).imK = (u * x).imK := by rw [(h u).eq]
  have h3 : (x * v).imK = (v * x).imK := by rw [(h v).eq]
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, hu, hv] at h1 h2 h3
  ext <;> simp <;> linarith

end FurtherProofs.PropertyP
