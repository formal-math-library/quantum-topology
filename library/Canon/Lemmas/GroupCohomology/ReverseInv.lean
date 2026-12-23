/-
The reversed inverse of a 3-cocycle of a commutative group.
-/
import Canon.Lemmas.GroupCohomology.SignCocycle

/-!
# The reversed inverse of a 3-cocycle of a commutative group

For a 3-cocycle `ω` of a commutative group, the function `(x, y, z) ↦ ω (z, y, x)⁻¹` is again a
3-cocycle.  The graded vector spaces twisted by it have the Dijkgraaf–Witten state sum of `ω`
as their state sum.

* `groupCohomology.IsMulCocycle₃B.inv_reverse`: the reversed inverse of a 3-cocycle of a
  commutative group is a 3-cocycle.
* `groupCohomology.mulCocycles₃.reverseInv ω hω`: it, with values in the units of `ℂ`, for a
  3-cocycle `ω` with values in the circle.

No declaration of this file is a notion of a source.
-/

namespace groupCohomology

variable {G : Type*} [CommGroup G] {M : Type*} [CommGroup M]

/-- On a commutative group, the function `(x, y, z) ↦ ω (z, y, x)⁻¹` is a 3-cocycle when `ω`
is one. -/
theorem IsMulCocycle₃B.inv_reverse {ω : G → G → G → M} (h : IsMulCocycle₃B ω) :
    IsMulCocycle₃B fun x y z => (ω z y x)⁻¹ := by
  intro g₁ g₂ g₃ g₄
  have h' := h g₄ g₃ g₂ g₁
  rw [mul_comm g₄ g₃, mul_comm g₂ g₁, mul_comm g₃ g₂] at h'
  change (ω g₄ g₃ (g₁ * g₂))⁻¹ * (ω (g₃ * g₄) g₂ g₁)⁻¹ =
    (ω g₃ g₂ g₁)⁻¹ * (ω g₄ (g₂ * g₃) g₁)⁻¹ * (ω g₄ g₃ g₂)⁻¹
  rw [← mul_inv, ← mul_inv, ← mul_inv, inv_inj, mul_comm, h', mul_comm (ω g₄ g₃ g₂),
    mul_assoc, mul_comm (ω g₄ g₃ g₂), ← mul_assoc, mul_comm (ω g₄ (g₂ * g₃) g₁)]

/-- The 3-cocycle `(x, y, z) ↦ ω (z, y, x)⁻¹` of a commutative group, with values in the units of
`ℂ`, for a 3-cocycle `ω` with values in the circle. -/
noncomputable def mulCocycles₃.reverseInv (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω) :
    mulCocycles₃ G ℂˣ :=
  mulCocycles₃.ofCircle (fun x y z => (ω z y x)⁻¹) hω.inv_reverse

/-- The values of the reversed inverse, as complex numbers. -/
theorem mulCocycles₃.coe_reverseInv_apply (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω)
    (x y z : G) : ((mulCocycles₃.reverseInv ω hω).1 x y z : ℂ) = ((ω z y x)⁻¹ : Circle) :=
  rfl

/-- The inverses of the values of the reversed inverse are the values of the cocycle at the
reversed triple. -/
theorem mulCocycles₃.coe_inv_reverseInv_apply (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω)
    (x y z : G) : ((((mulCocycles₃.reverseInv ω hω).1 x y z)⁻¹ : ℂˣ) : ℂ) = ω z y x := by
  change (((Circle.toUnits ((ω z y x)⁻¹))⁻¹ : ℂˣ) : ℂ) = ω z y x
  rw [← map_inv, inv_inv]
  rfl

/-- The reversed inverse of the trivial cocycle is the trivial cocycle. -/
theorem mulCocycles₃.reverseInv_one :
    mulCocycles₃.reverseInv (1 : G → G → G → Circle) isMulCocycle₃_one = 1 := by
  refine Subtype.ext (funext fun x => funext fun y => funext fun z => ?_)
  change Circle.toUnits ((1 : Circle)⁻¹) = (1 : ℂˣ)
  rw [inv_one, map_one]

end groupCohomology
