import Canon.NumberTheory.ModularForms.RealWeightCuspForm
import Mathlib.NumberTheory.ModularForms.Basic

/-!
# Cusp forms of real weight whose weight is an integer

With the trivial multiplier and an integer as the weight, the cusp forms of real weight on a
subgroup of finite index of `SL(2, ℤ)` are Mathlib's cusp forms.

## Main results

* `ModularForm.isCuspFormOfRealWeight_intCast_iff`
-/

open UpperHalfPlane Filter Topology
open scoped MatrixGroups

namespace ModularForm

variable {k : ℤ} {Γ : Subgroup SL(2, ℤ)} {f : ℍ → ℂ}

theorem slash_eq_iff_forall_smul {γ : SL(2, ℤ)} {g : ℍ → ℂ} :
    f ∣[k] γ = g ↔ ∀ τ : ℍ, f (γ • τ) = denom γ τ ^ k * g τ := by
  refine funext_iff.trans (forall_congr' fun τ ↦ ?_)
  rw [SL_slash_apply, zpow_neg, mul_inv_eq_iff_eq_mul₀ (zpow_ne_zero k (denom_ne_zero _ τ)),
    mul_comm]

/-- With the multiplier `1` and an integral weight, `ModularForm.IsCuspFormOfRealWeight` says that
the group has finite index and that the function is a cusp form in Mathlib's sense. -/
theorem isCuspFormOfRealWeight_intCast_iff :
    IsCuspFormOfRealWeight k Γ 1 f ↔
      Γ.FiniteIndex ∧ ∃ F : CuspForm (Γ : Subgroup (GL (Fin 2) ℝ)) k, ⇑F = f := by
  have hz (γ : SL(2, ℤ)) : Tendsto (fun τ : ℍ ↦ denom γ τ ^ (-((k : ℝ) : ℂ)) * f (γ • τ))
      atImInfty (𝓝 0) ↔ IsZeroAtImInfty (f ∣[k] γ) := by
    refine tendsto_congr fun τ ↦ ?_
    rw [SL_slash_apply, mul_comm, Complex.ofReal_intCast, ← Int.cast_neg, Complex.cpow_intCast]
  have ht : (∀ (γ : Γ) (τ : ℍ), f ((γ : SL(2, ℤ)) • τ) =
      (1 : Γ → Circle) γ * denom (γ : SL(2, ℤ)) τ ^ ((k : ℝ) : ℂ) * f τ) ↔
        ∀ γ ∈ (Γ : Subgroup (GL (Fin 2) ℝ)), f ∣[k] γ = f := by
    simp only [Subgroup.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine Subtype.forall.trans (forall₂_congr fun γ _ ↦ ?_)
    refine .trans ?_ slash_eq_iff_forall_smul.symm
    simp
  constructor
  · intro h
    have := h.finiteIndex
    exact ⟨this, ⟨⟨f, ht.1 h.transform⟩, h.mdifferentiable, fun hc ↦
      (OnePoint.isZeroAt_iff_forall_SL2Z
        ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).1 hc)).2 fun γ _ ↦
          (hz γ).1 (h.zero_at_cusps γ)⟩, rfl⟩
  · rintro ⟨h, F, rfl⟩
    exact ⟨h, F.holo', ht.2 F.slash_action_eq', fun γ ↦ (hz γ).2 (F.zero_at_cusps'
      ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).2 (isCusp_SL2Z_iff'.2 ⟨γ, rfl⟩)) _ rfl)⟩

end ModularForm
