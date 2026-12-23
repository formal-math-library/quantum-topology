import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.Yangian
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Infinite-dimensional evaluation modules of the Yangian of `𝔰𝔩₂`

The Yangian of `𝔰𝔩₂` acts on a space with one basis vector `e k` for each integer, so that `e 0` is
killed by the raising generators and generates the Verma module of `𝔰𝔩₂` of highest weight `m`.

## Main results

* `Published2.Links.Yangian.exists_slTwo_algHom`.
-/

namespace Published2.Links.Yangian

open Finsupp QuantumGroup QuantumGroup.Yangian

/-- The Yangian of `𝔰𝔩₂` acts on vectors `e k` with `x⁻_r e k = (a - ħ k) ^ r e (k + 1)`, so that
all `x⁺_r` kill `e 0` and `ξ_r` multiplies it by `a ^ r m`. -/
theorem exists_slTwo_algHom (ħ a m : ℂ) :
    ∃ ρ : Yangian CartanDatum.slTwo ħ →ₐ[ℂ] Module.End ℂ (ℤ →₀ ℂ), ∀ i r,
      (∀ k : ℤ, ρ (x CartanDatum.slTwo ħ false i r) (single k 1) =
        (a - ħ * k) ^ r • single (k + 1) 1) ∧
      ρ (x CartanDatum.slTwo ħ true i r) (single 0 1) = 0 ∧
      ρ (xi CartanDatum.slTwo ħ i r) (single 0 1) = (a ^ r * m) • single 0 1 := by
  let low (r : ℕ) : Module.End ℂ (ℤ →₀ ℂ) :=
    linearCombination ℂ fun k : ℤ => (a - ħ * k) ^ r • single (k + 1) 1
  let up (r : ℕ) : Module.End ℂ (ℤ →₀ ℂ) :=
    linearCombination ℂ fun k : ℤ => ((a - ħ * (k - 1)) ^ r * (k * (m - k + 1))) • single (k - 1) 1
  let diag (r : ℕ) : Module.End ℂ (ℤ →₀ ℂ) :=
    linearCombination ℂ fun k : ℤ => ((a - ħ * k) ^ r * ((k + 1) * (m - k)) -
      (a - ħ * (k - 1)) ^ r * (k * (m - k + 1))) • single k 1
  have hlow : ∀ r (k : ℤ), low r (single k 1) = (a - ħ * k) ^ r • single (k + 1) 1 :=
    fun r k => by simp [low]
  have hup : ∀ r (k : ℤ), up r (single k 1) =
      ((a - ħ * (k - 1)) ^ r * (k * (m - k + 1))) • single (k - 1) 1 := fun r k => by simp [up]
  have hdiag : ∀ r (k : ℤ), diag r (single k 1) = ((a - ħ * k) ^ r * ((k + 1) * (m - k)) -
      (a - ħ * (k - 1)) ^ r * (k * (m - k + 1))) • single k 1 := fun r k => by simp [diag]
  let val : Gen (Fin 1) → Module.End ℂ (ℤ →₀ ℂ)
    | .x true _ r => up r
    | .x false _ r => low r
    | .xi _ r => diag r
  have hp : ∀ i j : Fin 1, CartanDatum.slTwo.pairing i j = 2 := by decide
  have hval : ∀ g, FreeAlgebra.lift ℂ val (free g) = val g := FreeAlgebra.lift_ι_apply val
  have hrel : ∀ ⦃p q⦄, Rel CartanDatum.slTwo ħ p q →
      FreeAlgebra.lift ℂ val p = FreeAlgebra.lift ℂ val q := by
    intro p q hpq
    refine lhom_ext' fun k => LinearMap.ext_ring ?_
    cases hpq with
    | serre e i j hij => exact absurd (Subsingleton.elim i j) hij
    | xPlus_xMinus_of_ne i j hij => exact absurd (Subsingleton.elim i j) hij
    | xi_xi i j r s =>
      simp only [Ring.lie_def, map_sub, map_mul, map_smul, map_zero, hval, val,
        LinearMap.comp_apply, lsingle_apply, LinearMap.sub_apply, Module.End.mul_apply,
        LinearMap.zero_apply, hdiag]
      module
    | xPlus_xMinus i r s =>
      simp only [Ring.lie_def, map_sub, map_mul, map_smul, hval, val, LinearMap.comp_apply,
        lsingle_apply, LinearMap.sub_apply, Module.End.mul_apply, hdiag, hlow, hup,
        add_sub_cancel_right, sub_add_cancel]
      push_cast
      module
    | xi_zero_x e i j s =>
      cases e <;>
      · simp only [Ring.lie_def, map_sub, map_mul, map_smul, hval, val, LinearMap.comp_apply,
          lsingle_apply, LinearMap.sub_apply, Module.End.mul_apply, hdiag, hlow, hup, hp, sgn,
          LinearMap.smul_apply]
        push_cast
        module
    | xi_x e i j r s =>
      cases e <;>
      · simp only [Ring.lie_def, map_sub, map_mul, map_smul, map_add, hval, val,
          LinearMap.comp_apply, lsingle_apply, LinearMap.sub_apply, LinearMap.add_apply,
          Module.End.mul_apply, hdiag, hlow, hup, hp, sgn, LinearMap.smul_apply]
        push_cast
        module
    | x_x e i j r s =>
      cases e <;>
      · simp only [Ring.lie_def, map_sub, map_mul, map_smul, map_add, hval, val,
          LinearMap.comp_apply, lsingle_apply, LinearMap.sub_apply, LinearMap.add_apply,
          Module.End.mul_apply, hlow, hup, hp, sgn, LinearMap.smul_apply]
        push_cast
        module
  refine ⟨RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ val, hrel⟩, fun i r => ?_⟩
  have h : ∀ g, RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ val, hrel⟩
      (RingQuot.mkAlgHom ℂ (Rel CartanDatum.slTwo ħ) (free g)) = val g := fun g =>
    (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ hrel _).trans (hval g)
  simp only [x, xi, h, val]
  exact ⟨hlow r, by simp [hup], by simp [hdiag]⟩

end Published2.Links.Yangian
