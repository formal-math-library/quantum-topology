import Canon.GroupCohomology.Cocycle3
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.Abel

/-!
# Explicit 3-cocycles

* `groupCohomology.isMulCocycle₃_pair c d`: for two functions `c d : G → M` the function
  `(g, h, m) ↦ c h * (c (g * h))⁻¹ * (d (h * m) * (d h)⁻¹)` is a 3-cocycle (it is the
  coboundary of the 2-cochain `(g, h) ↦ c g * d h`).
* `groupCohomology.CocycleExamples.twisted`: such a cocycle on the group with two elements
  with values in the units of `ZMod 5`, whose values are computed by `decide`. It is neither
  normalized nor equal to its inverse.
* `groupCohomology.CocycleExamples.signed`: the normalized cocycle on the group with two
  elements whose value is `-1` at the triple of generators and `1` at every other triple.
-/

namespace groupCohomology

section Pair

variable {G M : Type*} [Group G] [CommGroup M]

/-- For two functions `c d : G → M`, the function
`(g, h, m) ↦ c h * (c (g * h))⁻¹ * (d (h * m) * (d h)⁻¹)` is a 3-cocycle. -/
theorem isMulCocycle₃_pair (c d : G → M) :
    IsMulCocycle₃B fun g h m => c h * (c (g * h))⁻¹ * (d (h * m) * (d h)⁻¹) := by
  intro g₁ g₂ g₃ g₄
  simp only [mul_assoc g₁, mul_assoc g₂]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

end Pair

namespace CocycleExamples

/-- The generator of the group with two elements. -/
def gen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

theorem two_mul_three : (2 : ZMod 5) * 3 = 1 := by decide

theorem three_mul_two : (3 : ZMod 5) * 2 = 1 := by decide

/-- The unit `2` of `ZMod 5`; it has order four and its inverse is `3`. -/
def two : (ZMod 5)ˣ := ⟨2, 3, two_mul_three, three_mul_two⟩

/-- The function on the group with two elements with the values `1` at the identity and `2`
at the generator. -/
def weight (g : Multiplicative (ZMod 2)) : (ZMod 5)ˣ := if g = 1 then 1 else two

/-- The function `(g, h, m) ↦ c h * (c (g * h))⁻¹ * (c (h * m) * (c h)⁻¹)` for `c = weight`. -/
def twistedFun (g h m : Multiplicative (ZMod 2)) : (ZMod 5)ˣ :=
  weight h * (weight (g * h))⁻¹ * (weight (h * m) * (weight h)⁻¹)

theorem twistedFun_isMulCocycle₃ : IsMulCocycle₃B twistedFun :=
  isMulCocycle₃_pair weight weight

/-- A 3-cocycle on the group with two elements, with values in the units of `ZMod 5`, that is
neither normalized nor equal to its inverse. -/
def twisted : mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  ⟨twistedFun, twistedFun_isMulCocycle₃⟩

/-- The function on triples of elements of the group with two elements whose value is `-1` at
`(gen, gen, gen)` and `1` at every other triple. -/
def signedFun (g h m : Multiplicative (ZMod 2)) : (ZMod 5)ˣ :=
  if g = gen ∧ h = gen ∧ m = gen then -1 else 1

theorem signedFun_isMulCocycle₃ : IsMulCocycle₃B signedFun := by
  unfold IsMulCocycle₃B
  decide

/-- A normalized 3-cocycle on the group with two elements, with values in the units of `ZMod 5`:
its value is `-1` at `(gen, gen, gen)` and `1` at every other triple. -/
def signed : mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 5)ˣ :=
  ⟨signedFun, signedFun_isMulCocycle₃⟩

end CocycleExamples

end groupCohomology
