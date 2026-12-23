/-
On a closed surface the homology class of a loop is read off the maps to the circle.
-/
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Homology classes of loops on a closed surface

The first homology of a closed surface of genus `g` is free of rank `2 g`, and the classes of
maps to the circle form a group of the same rank that pairs with it.  Hence a homology class on
which all maps to the circle vanish is zero.

## Main results

* `AddCommGroup.eq_zero_of_forall_pairing_eq_zero`: a pairing of two groups of the same finite
  rank, the second free, with no left kernel has no right kernel.
-/

open Set

noncomputable section

namespace FurtherProofs.RationalSurgery

/-- A pairing `H × A → ℤ` without left kernel, where `A` is free of rank `r` and `H` has rank at
least `r`, has no right kernel either. -/
theorem AddCommGroup.eq_zero_of_forall_pairing_eq_zero {A H : Type*} [AddCommGroup A]
    [AddCommGroup H] {r : ℕ} (e : A ≃+ (Fin r → ℤ)) (B : H →+ A →+ ℤ)
    (hB : ∀ h, (∀ a, B h a = 0) → h = 0) (hr : r ≤ Module.finrank ℤ H) {a : A}
    (ha : ∀ h, B h a = 0) : a = 0 := by
  classical
  let Ψ : H →ₗ[ℤ] (Fin r → ℤ) := LinearMap.pi fun j =>
    ((AddMonoidHom.eval (e.symm (Pi.single j 1))).comp B).toIntLinearMap
  have key : ∀ h c, B h (e.symm c) = ∑ j, c j * Ψ h j := fun h c => by
    conv_lhs => rw [pi_eq_sum_univ' c]
    simp only [map_sum, map_zsmul, smul_eq_mul]
    rfl
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    refine hB h fun x => ?_
    rw [← e.symm_apply_apply x, key, hh]
    simp
  let L : (Fin r → ℤ) →ₗ[ℤ] ℤ := Fintype.linearCombination ℤ (e a)
  have hle : LinearMap.range Ψ ≤ LinearMap.ker L := by
    rintro _ ⟨h, rfl⟩
    have h1 := key h (e a)
    rw [e.symm_apply_apply, ha h] at h1
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply, h1]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul, mul_comm]
  have h1 : r ≤ Module.finrank ℤ (LinearMap.ker L) :=
    (hr.trans (LinearMap.finrank_range_of_inj hΨ).ge).trans (Submodule.finrank_mono hle)
  have h2 := (LinearMap.ker L).finrank_quotient_add_finrank
  rw [Module.finrank_pi, Fintype.card_fin, L.quotKerEquivRange.finrank_eq] at h2
  have h3 : LinearMap.range L = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  apply e.injective
  rw [map_zero]
  funext j
  have h4 : L (Pi.single j 1) ∈ LinearMap.range L := ⟨_, rfl⟩
  rw [h3, Submodule.mem_bot, Fintype.linearCombination_apply_single, one_smul] at h4
  exact h4

end FurtherProofs.RationalSurgery
