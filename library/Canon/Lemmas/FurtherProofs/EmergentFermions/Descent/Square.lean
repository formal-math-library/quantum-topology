/-
The Pontryagin square of the twist, with values of order four, is a natural cocycle.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.NaturalPhases
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.Universal
import Canon.Lemmas.StatementNotions.Supercohomology.Square

/-!
# The Pontryagin square of the twist as a natural cocycle

A function of bits on the pairs of elements of a set has a twist, and the Pontryagin square of the
twist is a cocycle modulo four. Its multiples by a number of order four are the phases of a cocycle
that depends on the function alone.

## Main definitions

* `FurtherProofs.EmergentFermions.squareCocycle`: the natural cocycle.

## Main statements

* `FurtherProofs.EmergentFermions.exists_naturalCocycle_square`: its phases on a group.
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

/-- The natural cocycle whose phases are powers of the Pontryagin square of the twist. -/
noncomputable def squareCocycle (k : ZMod 8) : NaturalCocycle where
  val γ := (zeroWith γ).change (zeroWith γ).parity (zeroWith γ).fermion
    (fun a b c d e => k * squareRoot (twist γ) a b c d e)
    (fun _ => (zeroWith γ).coboundary_fermion _ _ _ _ _)
    fun v => by linear_combination k * squareRoot_coboundary (twist_closed γ) v
  parity_eq _ := rfl
  val_comp _ _ := rfl
  val_translate p γ := by
    refine Supersimplex.ext rfl rfl rfl ?_
    funext a b c d e
    exact congrArg (fun t => 1 * root (k * squareRoot t a b c d e)) (twist_add γ p)

/-- The Pontryagin square of the twist in terms of group elements. -/
theorem squareRoot_eq_bitSquare {G : Type} [Group G] (b : G → ZMod 2) (g₀ g₁ g₂ g₃ g₄ : G) :
    squareRoot (twist fun g h : G => b (g * h⁻¹)) g₀ g₁ g₂ g₃ g₄ =
      2 * (bitSquare b (g₀ * g₁⁻¹) (g₁ * g₂⁻¹) (g₂ * g₃⁻¹) (g₃ * g₄⁻¹) : ℤ) := by
  simp only [squareRoot, twist, bitSquare, bitBockstein, bitHalf, bitTwist, mul_assoc,
    inv_mul_cancel_left]
  generalize b (g₀ * g₁⁻¹) = x1
  generalize b (g₀ * g₂⁻¹) = x2
  generalize b (g₀ * g₃⁻¹) = x3
  generalize b (g₀ * g₄⁻¹) = x4
  generalize b (g₁ * g₂⁻¹) = x5
  generalize b (g₁ * g₃⁻¹) = x6
  generalize b (g₁ * g₄⁻¹) = x7
  generalize b (g₂ * g₃⁻¹) = x8
  generalize b (g₂ * g₄⁻¹) = x9
  generalize b (g₃ * g₄⁻¹) = x0
  revert x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  unfold lift
  decide +kernel

/-- The Pontryagin square of the twist, multiplied by an element of order four, is the phase of a
natural cocycle. -/
theorem exists_naturalCocycle_square {v : Additive ℂˣ} (hv : 4 • v = 0) :
    ∃ Φ : NaturalCocycle, ∀ {G : Type} [Group G] (b : G → ZMod 2),
      let x := Φ.val fun g h : G => b (g * h⁻¹)
      x.majorana = 0 ∧ x.fermion = 0 ∧ ∀ g₀ g₁ g₂ g₃ g₄ : G,
        Additive.ofMul (x.phase g₀ g₁ g₂ g₃ g₄) =
          bitSquare b (g₀ * g₁⁻¹) (g₁ * g₂⁻¹) (g₂ * g₃⁻¹) (g₃ * g₄⁻¹) • v := by
  have h2 : imaginaryUnit ^ (2 : ℤ) = -1 := by exact_mod_cast imaginaryUnit_sq
  have h4 : imaginaryUnit ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = 2 * 2 from rfl, zpow_mul, h2]
    norm_num
  obtain ⟨l, rfl⟩ := NaturalCocycle.exists_nsmul_eq (u := v) (v := .ofMul imaginaryUnit)
    (by exact_mod_cast hv) (congrArg Additive.ofMul h4) fun h => by
      have h := congrArg (fun u : Additive ℂˣ => (u.toMul : ℂ)) h
      change ((imaginaryUnit ^ (2 : ℤ) : ℂˣ) : ℂ) = ((1 : ℂˣ) : ℂ) at h
      rw [h2] at h
      norm_num at h
  refine ⟨squareCocycle l, fun {G} _ b => ⟨rfl, rfl, fun g₀ g₁ g₂ g₃ g₄ => ?_⟩⟩
  change Additive.ofMul
    (1 * root (l * squareRoot (twist fun g h => b (g * h⁻¹)) g₀ g₁ g₂ g₃ g₄)) = _
  rw [squareRoot_eq_bitSquare, one_mul]
  generalize bitSquare b _ _ _ _ = N
  rw [show (l : ZMod 8) * (2 * (N : ℤ)) = ((2 * (N * l) : ℤ) : ZMod 8) by push_cast; ring,
    ← eighthRoot_zpow, zpow_mul, show eighthRoot ^ (2 : ℤ) = imaginaryUnit by
      exact_mod_cast eighthRoot_sq, ofMul_zpow, mul_smul, natCast_zsmul]

end FurtherProofs.EmergentFermions
