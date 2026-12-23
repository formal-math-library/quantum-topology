/-
The sign 3-cocycle of the group with two elements, with values in the circle.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.ZMod.Basic

/-!
# The sign cocycle of the group with two elements

* `groupCohomology.signCocycle`: the 3-cocycle on the group with two elements, with values in
  the circle, that is `-1` at the triple of generators and `1` at every other triple. It is
  not a coboundary: its class generates `H³(ℤ/2; 𝕋)`.
* `groupCohomology.mulCocycles₃.ofCircle ω hω`: a 3-cocycle with values in the circle, as a
  3-cocycle with values in the units of `ℂ`.
-/

namespace groupCohomology

/-- A 3-cocycle with values in the circle, as a 3-cocycle with values in the units of
`ℂ`. -/
noncomputable def mulCocycles₃.ofCircle {G : Type*} [Group G] (ω : G → G → G → Circle)
    (hω : IsMulCocycle₃B ω) : mulCocycles₃ G ℂˣ :=
  ⟨fun x y z => Circle.toUnits (ω x y z), mem_mulCocycles₃.2 fun x y z w => by
    rw [← map_mul, ← map_mul, ← map_mul, hω x y z w]⟩

theorem mulCocycles₃.ofCircle_apply {G : Type*} [Group G] (ω : G → G → G → Circle)
    (hω : IsMulCocycle₃B ω) (x y z : G) :
    (mulCocycles₃.ofCircle ω hω).1 x y z = Circle.toUnits (ω x y z) := rfl

theorem mulCocycles₃.coe_ofCircle_apply {G : Type*} [Group G] (ω : G → G → G → Circle)
    (hω : IsMulCocycle₃B ω) (x y z : G) :
    ((mulCocycles₃.ofCircle ω hω).1 x y z : ℂ) = ω x y z := rfl

/-- The 3-cocycle on the group with two elements with values in the circle that is `-1` at
the triple of generators and `1` at every other triple. -/
noncomputable def signCocycle (a b c : Multiplicative (ZMod 2)) : Circle :=
  (-1) ^ (a.toAdd.val * b.toAdd.val * c.toAdd.val)

/-- A power of `-1` in the circle depends on the parity of the exponent only. -/
theorem neg_one_pow_circle (n : ℕ) : (-1 : Circle) ^ n = (-1) ^ (n % 2) := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, Nat.even_iff.1 h, pow_zero]
  · rw [h.neg_one_pow, Nat.odd_iff.1 h, pow_one]

theorem isMulCocycle₃_signCocycle : IsMulCocycle₃B signCocycle := by
  intro a b c d
  simp only [signCocycle, ← pow_add]
  rw [neg_one_pow_circle,
    neg_one_pow_circle (a.toAdd.val * b.toAdd.val * c.toAdd.val + _ + _)]
  congr 1
  revert a b c d
  decide

/-- The sign cocycle is `-1` at the triple of generators. -/
theorem signCocycle_gen :
    signCocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      -1 := by
  simp [signCocycle, ZMod.val_one]

/-- The sign cocycle is `1` when its second argument is the identity. -/
theorem signCocycle_one_mid (a c : Multiplicative (ZMod 2)) : signCocycle a 1 c = 1 := by
  simp [signCocycle]

end groupCohomology
