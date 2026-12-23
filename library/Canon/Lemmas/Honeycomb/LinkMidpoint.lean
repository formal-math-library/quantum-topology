import Canon.Honeycomb.LinkEquiv
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Module

/-!
# The effective spins are the midpoints of the links

The effective spins of the honeycomb model are the points of a lattice with the basis `n₁`, `n₂`.
The square lattice with the basis `n₁ - n₂`, `n₁ + n₂` has them as the midpoints of its links.

## Main result

* `Honeycomb.linkEquiv_eq_iff_midpoint`
-/

namespace Honeycomb

/-- The link `(i, j, t)` carries the spin `(i + j, 2 j + t)`. -/
theorem linkEquiv_intCast (L : ℕ) (i j : ℤ) (t : Fin 2) :
    linkEquiv L ((i + j : ℤ), (2 * j + t.val : ℤ)) = ((i : ZMod L), (j : ZMod L), t) := by
  rw [← Equiv.eq_symm_apply]
  change _ = ((i : ZMod L) + (j : ZMod L),
    ((2 * ((j : ZMod L).cast : ℤ) + t.val : ℤ) : ZMod (2 * L)))
  refine Prod.ext (Int.cast_add i j) ((ZMod.intCast_eq_intCast_iff _ _ _).2 ?_)
  have h : (j : ℤ) ≡ j % L [ZMOD L] := (Int.mod_modEq j L).symm
  rw [ZMod.coe_intCast]
  push_cast
  exact (h.mul_left' (c := 2)).add_right _

/-- **The effective spins are the midpoints of the links.**  Let the square lattice with the basis
`m₁ = n₁ - n₂`, `m₂ = n₁ + n₂` have a vertex at the origin, and let the effective spin `(0, 0)` be
the midpoint of the link from there to `m₁`; the others are its translates by the lattice with the
basis `n₁`, `n₂`, the spin `(a, c)` by `a m₁ + c n₂`.  Then `linkEquiv` sends a spin to the link
whose midpoint it is, read modulo the periods `L m₁` and `L m₂`. -/
theorem linkEquiv_eq_iff_midpoint {V : Type*} [AddCommGroup V] [Module ℝ V] {n₁ n₂ : V}
    (hn : LinearIndependent ℝ ![n₁, n₂]) (L : ℕ) (a c : ℤ) (x y : ZMod L) (t : Fin 2) :
    linkEquiv L (a, c) = (x, y, t) ↔ ∃ i j : ℤ, (i : ZMod L) = x ∧ (j : ZMod L) = y ∧
      midpoint ℝ 0 (n₁ - n₂) + (a • (n₁ - n₂) + c • n₂) =
        midpoint ℝ (i • (n₁ - n₂) + j • (n₁ + n₂))
          (i • (n₁ - n₂) + j • (n₁ + n₂) + ![n₁ - n₂, n₁ + n₂] t) := by
  have key (i j : ℤ) : midpoint ℝ 0 (n₁ - n₂) + (a • (n₁ - n₂) + c • n₂) =
      midpoint ℝ (i • (n₁ - n₂) + j • (n₁ + n₂))
        (i • (n₁ - n₂) + j • (n₁ + n₂) + ![n₁ - n₂, n₁ + n₂] t) ↔
      a = i + j ∧ c = 2 * j + t.val := by
    have e : midpoint ℝ 0 (n₁ - n₂) + (a • (n₁ - n₂) + c • n₂) -
        midpoint ℝ (i • (n₁ - n₂) + j • (n₁ + n₂))
          (i • (n₁ - n₂) + j • (n₁ + n₂) + ![n₁ - n₂, n₁ + n₂] t) =
        ((a - i - j : ℤ) : ℝ) • n₁ + ((c - a + i - j - t.val : ℤ) : ℝ) • n₂ := by
      simp only [midpoint_eq_smul_add, invOf_eq_inv, ← Int.cast_smul_eq_zsmul ℝ]
      fin_cases t
      · simp
        module
      · simp
        module
    rw [← sub_eq_zero, e]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hn _ _ h
      norm_cast at h1 h2
      omega
    · rintro ⟨rfl, rfl⟩
      have h1 : i + j - i - j = 0 := by ring
      have h2 : 2 * j + t.val - (i + j) + i - j - t.val = 0 := by ring
      rw [h1, h2]
      simp
  simp only [key]
  constructor
  · intro h
    have ht : (Fin.ofNat 2 (c % 2).toNat).val = c % 2 := by
      rw [Fin.val_ofNat]
      omega
    have h' := linkEquiv_intCast L (a - c / 2) (c / 2) (Fin.ofNat 2 (c % 2).toNat)
    rw [ht, Int.mul_ediv_add_emod, sub_add_cancel, h] at h'
    obtain ⟨h1, h2, h3⟩ := (Prod.mk.injEq _ _ _ _).mp h' |>.imp_right (Prod.mk.injEq _ _ _ _).mp
    exact ⟨_, _, h1.symm, h2.symm, by ring, by rw [h3, ht, Int.mul_ediv_add_emod]⟩
  · rintro ⟨i, j, rfl, rfl, rfl, rfl⟩
    exact linkEquiv_intCast L i j t

end Honeycomb
