/-
Twisted functions are given by their values on a part of the manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic

/-!
# Twisted functions on a part

If the translates of a part cover the manifold, then a twisted function is given by its values on
this part, and it is smooth if it is smooth there.

## Main results

* `FurtherProofs.PropertyP.IsTwist.exists_isTwisted_eqOn`: the function.
* `FurtherProofs.PropertyP.IsTwisted.contMDiff_of_part`: it is smooth.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {U : Set M} (ht : IsTwist e q) (hU : ∀ x : M, ∃ g : G, g • x ∈ U)
include ht hU

/-- **Twisted functions are given by their values on a part** whose translates cover the
manifold. -/
theorem IsTwist.exists_isTwisted_eqOn {v : M → ℍ[ℝ]}
    (hv : ∀ g : G, ∀ x ∈ U, g • x ∈ U → v (g • x) = q g * v x * (q g)⁻¹) :
    ∃ w : M → ℍ[ℝ], IsTwisted q w ∧ EqOn w v U := by
  have h0 : ∀ g, q g ≠ 0 := fun g => norm_ne_zero_iff.1 (by simp [ht.norm_eq_one g])
  have hmul : ∀ (g h : G) (a : ℍ[ℝ]),
      q (g * h) * a * (q (g * h))⁻¹ = q g * (q h * a * (q h)⁻¹) * (q g)⁻¹ := fun g h a => by
    rcases ht.mul g h with h1 | h1 <;> rw [h1]
    · simp only [mul_inv_rev, mul_assoc]
    · simp only [inv_neg, mul_inv_rev, neg_mul, mul_neg, neg_neg, mul_assoc]
  have hone : ∀ a : ℍ[ℝ], q 1 * a * (q 1)⁻¹ = a := fun a => by
    have h1 := hmul 1 1 a
    rw [mul_one] at h1
    have h2 := mul_left_cancel₀ (h0 1) (mul_right_cancel₀ (inv_ne_zero (h0 1)) h1)
    exact h2.symm
  choose g hg using hU
  let w : M → ℍ[ℝ] := fun x => q (g x)⁻¹ * v (g x • x) * (q (g x)⁻¹)⁻¹
  have hw : ∀ x (h : G), h • x ∈ U → w x = q h⁻¹ * v (h • x) * (q h⁻¹)⁻¹ := fun x h hx => by
    have h1 := hv (h * (g x)⁻¹) (g x • x) (hg x) (by rwa [mul_smul, inv_smul_smul])
    rw [mul_smul, inv_smul_smul] at h1
    rw [h1, ← hmul, ← mul_assoc, inv_mul_cancel, one_mul]
  refine ⟨w, fun a x => ?_, fun x hx => ?_⟩
  · have h1 := hw x (g (a • x) * a) (by rw [mul_smul]; exact hg _)
    rw [h1, ← hmul, mul_inv_rev, mul_inv_cancel_left, mul_smul]
  · have h1 := hw x 1 (by rwa [one_smul])
    rw [h1, inv_one, hone, one_smul]

/-- **Twisted functions are smooth** if they are on a part whose translates cover the manifold. -/
theorem IsTwisted.contMDiff_of_part {w : M → ℍ[ℝ]} (hw : IsTwisted q w)
    (h : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w := fun x => by
  obtain ⟨g, hg⟩ := hU x
  have h0 : q g ≠ 0 := norm_ne_zero_iff.1 (by simp [ht.norm_eq_one g])
  have h1 : w = fun y => (q g)⁻¹ * w (g • y) * q g := funext fun y => by
    rw [hw g y]
    simp only [mul_assoc, inv_mul_cancel₀ h0, inv_mul_cancel_left₀ h0, mul_one]
  rw [h1]
  have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => w (g • y)) x :=
    (h _ hg).comp x (ht.contMDiff_smul g x)
  exact (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g)⁻¹ (q g)).contMDiff.contMDiffAt.comp x h2

end FurtherProofs.PropertyP
