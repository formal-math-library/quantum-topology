/-
Eichler transvections move one vector to another of the same square and parity.
-/
import Canon.Lemmas.HandleCalculus.Forms.CharacteristicTransvection

/-!
# Eichler transvections between vectors of equal square

Let `u`, `w` be a hyperbolic pair in a lattice, and `v`, `v + 2e` two vectors of the same square
orthogonal to it, such that `e` has even square and each pairs to `2` with a vector of even
square orthogonal to the pair (for primitive characteristic vectors of square `0` such vectors
exist).  Then three Eichler transvections carry `v` to `v + 2e`, through `v - 2u` and
`v + 2e - 2u`.

## Main results

* `HandleCalculus.eichler_eichler_eichler_eq`: the three transvections.
-/

namespace HandleCalculus

variable {V : Type*} [AddCommGroup V] {B : LinearMap.BilinForm ℤ V} {u w v e x y : V} {k l m : ℤ}

/-- Three Eichler transvections, along `u` by `x`, along `w` by `-e` and along `u` by `-y`, carry
`v` to `v + 2e`, when `v` and `v + 2e` are orthogonal to the hyperbolic pair `u`, `w`, have the
same square and pair to `2` with `x`, respectively `y`. -/
theorem eichler_eichler_eichler_eq (hB : B.IsSymm) (hu : B u u = 0) (hw : B w w = 0)
    (huw : B u w = 1) (hvu : B v u = 0) (hvw : B v w = 0) (hxu : B x u = 0)
    (hx : B x x = 2 * k) (hvx : B v x = 2) (hew : B (-e) w = 0) (he : B (-e) (-e) = 2 * m)
    (heu : B e u = 0) (hsq : B (v + (2 : ℤ) • e) (v + (2 : ℤ) • e) = B v v)
    (hyu : B (-y) u = 0) (hy : B (-y) (-y) = 2 * l) (hvy : B (v + (2 : ℤ) • e) y = 2) :
    eichler B hB hu hyu hy (eichler B hB hw hew he (eichler B hB hu hxu hx v)) =
      v + (2 : ℤ) • e := by
  have hue : B u e = 0 := by rw [hB.eq]; exact heu
  have hve : B v e = -(2 * m) := by
    simp [hB.eq e v] at hsq he ⊢
    omega
  have h₁ : eichler B hB hu hxu hx v = v - (2 : ℤ) • u := by simp [hvu, hvx]
  have h₂ : eichler B hB hw hew he (v - (2 : ℤ) • u) = v + (2 : ℤ) • e - (2 : ℤ) • u := by
    simp [hvw, huw, hue, hve]
    module
  have h₃ : eichler B hB hu hyu hy (v + (2 : ℤ) • e - (2 : ℤ) • u) = v + (2 : ℤ) • e := by
    have huy : B u y = 0 := by
      have : B y u = 0 := by simpa using hyu
      rw [hB.eq]; exact this
    simp at hvy
    simp [hvu, heu, hu, huy]
    rw [show -B v y + -(2 * B e y) = -2 by omega]
    module
  rw [h₁, h₂, h₃]

end HandleCalculus
