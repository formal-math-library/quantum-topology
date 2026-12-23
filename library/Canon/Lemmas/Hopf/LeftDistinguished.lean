/-
The distinguished group-like elements of left and of right integrals.
-/
import Canon.Hopf.Modulus
import Canon.Lemmas.Hopf.IntegralField

/-!
# The two distinguished group-like elements

The antipode exchanges the left and the right integrals on a Hopf algebra of finite dimension, and
turns the coproduct round.  So it takes the distinguished group-like element of left integrals to
that of right integrals.  In the dual algebra both describe how the linear forms multiply the
integrals from the other side; for right integrals this is Radford's definition.

## Main results

* `Hopf.isLeftDistinguishedGroupLike_iff_antipode`: the two elements are inverse to each other.
* `Hopf.isRightDistinguishedGroupLike_iff_convMul`,
  `Hopf.isLeftDistinguishedGroupLike_iff_convMul`: the elements by the dual algebra.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- The antipode turns one hit action into the other. -/
theorem antipode_hitRight_comp (φ : H →ₗ[k] k) (x : H) :
    antipode k (hitRight k (φ ∘ₗ antipode k) x) = hitLeft k φ (antipode k x) := by
  have h := comul_antipode_eq_sum (ℛ k x).index (ℛ k x).left (ℛ k x).right (ℛ k x).eq.symm
  rw [hitLeft, LinearMap.comp_apply, LinearMap.comp_apply, h, hitRight, LinearMap.comp_apply,
    LinearMap.comp_apply, ← (ℛ k x).eq]
  simp

/-- The antipode turns one hit action into the other. -/
theorem antipode_hitLeft_comp (φ : H →ₗ[k] k) (x : H) :
    antipode k (hitLeft k (φ ∘ₗ antipode k) x) = hitRight k φ (antipode k x) := by
  have h := comul_antipode_eq_sum (ℛ k x).index (ℛ k x).left (ℛ k x).right (ℛ k x).eq.symm
  rw [hitRight, LinearMap.comp_apply, LinearMap.comp_apply, h, hitLeft, LinearMap.comp_apply,
    LinearMap.comp_apply, ← (ℛ k x).eq]
  simp

/-- The square of the antipode fixes a group-like element. -/
theorem antipode_antipode_of_isGroupLikeElem {g : H} (hg : IsGroupLikeElem k g) :
    antipode k (antipode k g) = g := by
  rw [← one_mul (antipode k (antipode k g)), ← hg.mul_antipode_cancel, mul_assoc,
    hg.antipode.mul_antipode_cancel, mul_one]

/-- In a finite-dimensional Hopf algebra `a` is the distinguished group-like element of the left
integrals exactly when its inverse `S a` is that of the right integrals, Radford's element. -/
theorem isLeftDistinguishedGroupLike_iff_antipode [FiniteDimensional k H] (a : H) :
    IsLeftDistinguishedGroupLike k a ↔ IsRightDistinguishedGroupLike k (antipode k a) := by
  have hS := antipode_injective k H
  constructor
  · rintro ⟨ha, ψ, h0, hψ, h⟩
    refine ⟨ha.antipode, ψ ∘ₗ antipode k, fun e => h0 (comp_antipode_injective (by simpa using e)),
      isRightIntegralOn_comp_antipode_iff.2 hψ, fun x => hS ?_⟩
    rw [antipode_hitLeft_comp, h, map_smul, antipode_antipode_of_isGroupLikeElem ha]
    rfl
  · rintro ⟨ha, φ, h0, hφ, h⟩
    have haa : antipode k (antipode k a) = a := hS (antipode_antipode_of_isGroupLikeElem ha)
    refine ⟨haa ▸ ha.antipode, φ ∘ₗ antipode k,
      fun e => h0 (comp_antipode_injective (by simpa using e)),
      isLeftIntegralOn_comp_antipode_iff.2 hφ, fun x => hS ?_⟩
    rw [antipode_hitRight_comp, h, map_smul]
    rfl

section DualAlgebra

variable {A : Type*} [Ring A] [Bialgebra k A]

/-- The product of the dual algebra by the left hit action: `(ψ * φ) x = ψ (φ ⇀ x)`. -/
theorem toConv_mul_toConv_apply (ψ φ : A →ₗ[k] k) (x : A) :
    (toConv ψ * toConv φ) x = ψ (hitLeft k φ x) := by
  rw [(ℛ k x).convMul_apply, hitLeft, LinearMap.comp_apply, LinearMap.comp_apply, ← (ℛ k x).eq]
  simp [mul_comm]

/-- The product of the dual algebra by the right hit action: `(φ * ψ) x = ψ (x ↼ φ)`. -/
theorem toConv_mul_toConv_apply' (φ ψ : A →ₗ[k] k) (x : A) :
    (toConv φ * toConv ψ) x = ψ (hitRight k φ x) := by
  rw [(ℛ k x).convMul_apply, hitRight, LinearMap.comp_apply, LinearMap.comp_apply, ← (ℛ k x).eq]
  simp

/-- **Radford's definition.** The element `g` is the distinguished group-like element of the right
integrals exactly when it is group-like and some non-zero right integral `φ` of the dual algebra,
`φ * ψ = ψ 1 • φ`, satisfies `ψ * φ = ψ g • φ` for all linear forms `ψ`. -/
theorem isRightDistinguishedGroupLike_iff_convMul (g : A) :
    IsRightDistinguishedGroupLike k g ↔ IsGroupLikeElem k g ∧
      ∃ φ : A →ₗ[k] k, φ ≠ 0 ∧ (∀ ψ : A →ₗ[k] k, toConv φ * toConv ψ = ψ 1 • toConv φ) ∧
        ∀ ψ : A →ₗ[k] k, toConv ψ * toConv φ = ψ g • toConv φ := by
  refine and_congr_right fun _ => exists_congr fun φ => and_congr_right fun _ =>
    and_congr (isRightIntegralOn_iff_convMul φ) ⟨fun h ψ => ?_, fun h x => ?_⟩
  · ext x
    rw [toConv_mul_toConv_apply, h, map_smul, smul_eq_mul, mul_comm]
    rfl
  · refine Module.eval_apply_injective k (LinearMap.ext fun ψ => ?_)
    refine (toConv_mul_toConv_apply ψ φ x).symm.trans ((congrArg (fun f => f x) (h ψ)).trans ?_)
    simp [mul_comm]

/-- The element `g` is the distinguished group-like element of the left integrals exactly when it
is group-like and some non-zero left integral `φ` of the dual algebra, `ψ * φ = ψ 1 • φ`, satisfies
`φ * ψ = ψ g • φ` for all linear forms `ψ`. -/
theorem isLeftDistinguishedGroupLike_iff_convMul (g : A) :
    IsLeftDistinguishedGroupLike k g ↔ IsGroupLikeElem k g ∧
      ∃ φ : A →ₗ[k] k, φ ≠ 0 ∧ (∀ ψ : A →ₗ[k] k, toConv ψ * toConv φ = ψ 1 • toConv φ) ∧
        ∀ ψ : A →ₗ[k] k, toConv φ * toConv ψ = ψ g • toConv φ := by
  refine and_congr_right fun _ => exists_congr fun φ => and_congr_right fun _ =>
    and_congr (isLeftIntegralOn_iff_convMul φ) ⟨fun h ψ => ?_, fun h x => ?_⟩
  · ext x
    rw [toConv_mul_toConv_apply', h, map_smul, smul_eq_mul, mul_comm]
    rfl
  · refine Module.eval_apply_injective k (LinearMap.ext fun ψ => ?_)
    refine (toConv_mul_toConv_apply' φ ψ x).symm.trans ((congrArg (fun f => f x) (h ψ)).trans ?_)
    simp [mul_comm]

end DualAlgebra

end Hopf
