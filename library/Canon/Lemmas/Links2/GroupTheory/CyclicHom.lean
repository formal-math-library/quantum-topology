import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Homomorphisms from a finite cyclic group

An element `g` of a group with `g ^ n = 1` defines a homomorphism from the cyclic group of order `n`
that carries the generator to `g`.
-/

namespace Published2

variable {M : Type*} [Group M]

/-- The homomorphism from the cyclic group of order `n` that carries the generator to `g`. -/
def cyclicHom (n : ℕ) (g : M) (h : g ^ n = 1) : Multiplicative (ZMod n) →* M :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift n ⟨zmultiplesHom (Additive M) (Additive.ofMul g), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, h, ofMul_one]⟩)

@[simp]
theorem cyclicHom_ofAdd_one (n : ℕ) (g : M) (h : g ^ n = 1) :
    cyclicHom n g h (Multiplicative.ofAdd 1) = g := by
  have h1 := ZMod.lift_coe n ⟨zmultiplesHom (Additive M) (Additive.ofMul g), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, h, ofMul_one]⟩ 1
  rw [Int.cast_one] at h1
  change Additive.toMul (ZMod.lift n _ 1) = g
  rw [h1]
  simp

end Published2
