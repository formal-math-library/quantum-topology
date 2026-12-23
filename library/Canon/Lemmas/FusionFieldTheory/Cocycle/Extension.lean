/-
A 3-cocycle with finite values becomes a coboundary on a finite extension of the group.
-/
import Canon.GroupCohomology.Cocycle3
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-!
# The extension that trivialises a 3-cocycle

Let `ω` be a 3-cocycle on a group `G` with values in an abelian group `A` with trivial action. The
functions `w : G → A` up to constants, each represented by the one with `w 1 = 1`, form a
`G`-module in which `θ g h : x ↦ ω x g h` is a 2-cocycle. It gives an extension of `G` on which
the pullback of `ω` is the coboundary of an explicit 2-cochain. The extension is finite when `G`
and `A` are finite.

* `FusionFieldTheory.CocycleExtension h`: the extension.
* `FusionFieldTheory.CocycleExtension.proj h`: the projection to `G`, which is surjective.
* `FusionFieldTheory.CocycleExtension.cochain`: the 2-cochain with coboundary the pullback.
-/

namespace FusionFieldTheory

open groupCohomology

variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A}

/-- The extension of `G` by the functions from `G` to `A` up to constants that the 3-cocycle `ω`
gives: an element has a degree and a function that takes the value `1` at `1`. -/
@[ext]
structure CocycleExtension (h : IsMulCocycle₃B ω) where
  /-- The function, standing for its class up to constants. -/
  fn : G → A
  /-- The degree. -/
  deg : G
  /-- The function represents its class by the value `1` at `1`. -/
  fn_one : fn 1 = 1

namespace CocycleExtension

variable {h : IsMulCocycle₃B ω}

/-- The product: the function `x ↦ u x * v (x * g) * ω x g g'`, divided by its value at `1`. -/
instance : Mul (CocycleExtension h) where
  mul e f :=
    { fn := fun x => e.fn x * f.fn (x * e.deg) * ω x e.deg f.deg *
        (f.fn e.deg * ω 1 e.deg f.deg)⁻¹
      deg := e.deg * f.deg
      fn_one := by
        rw [e.fn_one, one_mul, one_mul, mul_inv_cancel] }

/-- The identity: the function `x ↦ (ω x 1 1)⁻¹` in degree one. -/
instance : One (CocycleExtension h) where
  one :=
    { fn := fun x => (ω x 1 1)⁻¹
      deg := 1
      fn_one := by rw [h.map_one_one_one, inv_one] }

/-- The inverse. -/
instance : Inv (CocycleExtension h) where
  inv f :=
    { fn := fun x => (ω x 1 1)⁻¹ * (f.fn f.deg⁻¹ * ω 1 f.deg⁻¹ f.deg) *
        (f.fn (x * f.deg⁻¹) * ω x f.deg⁻¹ f.deg)⁻¹
      deg := f.deg⁻¹
      fn_one := by rw [h.map_one_one_one, inv_one, one_mul, one_mul, mul_inv_cancel] }

/-- The degree of a product is the product of the degrees. -/
theorem deg_mul (e f : CocycleExtension h) : (e * f).deg = e.deg * f.deg := rfl

/-- The degree of the identity is one. -/
theorem deg_one : (1 : CocycleExtension h).deg = 1 := rfl

/-- The value of the function of a product. -/
theorem fn_mul (e f : CocycleExtension h) (x : G) :
    (e * f).fn x =
      e.fn x * f.fn (x * e.deg) * ω x e.deg f.deg * (f.fn e.deg * ω 1 e.deg f.deg)⁻¹ :=
  rfl

/-- The cocycle equation at `(1, g, g', g'')`, with the common factor removed. -/
theorem omega_one_mul (h : IsMulCocycle₃B ω) (a b c : G) :
    ω 1 a (b * c) = ω 1 a b * ω 1 (a * b) c := by
  have h₀ := h 1 a b c
  rw [one_mul, mul_comm (ω a b c)] at h₀
  exact mul_right_cancel h₀

/-- The product is associative, by the cocycle equation at `(x, g, g', g'')` and
`(1, g, g', g'')`. -/
theorem mul_assoc' (a b c : CocycleExtension h) : a * b * c = a * (b * c) := by
  ext x
  · simp only [fn_mul, deg_mul, mul_assoc x a.deg b.deg]
    have h₁ := h x a.deg b.deg c.deg
    rw [eq_mul_inv_of_mul_eq h₁, omega_one_mul h]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · exact mul_assoc _ _ _

/-- The identity is a left unit. -/
theorem one_mul' (a : CocycleExtension h) : 1 * a = a := by
  ext x
  · rw [fn_mul, deg_one, mul_one, a.fn_one, one_mul, h.map_one_mid x a.deg]
    change (ω x 1 1)⁻¹ * a.fn x * (ω x 1 1 * ω 1 1 a.deg) * (ω 1 1 a.deg)⁻¹ = a.fn x
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · exact one_mul _

/-- The inverse is a left inverse. -/
theorem inv_mul_cancel' (a : CocycleExtension h) : a⁻¹ * a = 1 := by
  ext x
  · rw [fn_mul]
    change (ω x 1 1)⁻¹ * (a.fn a.deg⁻¹ * ω 1 a.deg⁻¹ a.deg) *
        (a.fn (x * a.deg⁻¹) * ω x a.deg⁻¹ a.deg)⁻¹ * a.fn (x * a.deg⁻¹) * ω x a.deg⁻¹ a.deg *
        (a.fn a.deg⁻¹ * ω 1 a.deg⁻¹ a.deg)⁻¹ = (ω x 1 1)⁻¹
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · exact inv_mul_cancel _

/-- The extension is a group. -/
instance : Group (CocycleExtension h) :=
  Group.ofLeftAxioms mul_assoc' one_mul' inv_mul_cancel'

/-- The extension of a finite group by finitely many values is finite. -/
instance [Finite G] [Finite A] : Finite (CocycleExtension h) :=
  Finite.of_injective (fun e : CocycleExtension h => (e.fn, e.deg)) fun e f hef => by
    ext x
    · exact congrFun (congrArg Prod.fst hef) x
    · exact congrArg Prod.snd hef

variable (h) in
/-- The projection of the extension to `G`. -/
def proj : CocycleExtension h →* G :=
  MonoidHom.mk' deg deg_mul

/-- The projection is surjective. -/
theorem proj_surjective : Function.Surjective (proj h) := fun g => ⟨⟨fun _ => 1, g, rfl⟩, rfl⟩

/-- The 2-cochain on the extension: the constant divided out in a product. -/
def cochain (e f : CocycleExtension h) : A := f.fn e.deg * ω 1 e.deg f.deg

/-- The pullback of `ω` to the extension is the coboundary of `cochain`. -/
theorem cocycle_mul_cochain (a b c : CocycleExtension h) :
    ω (proj h a) (proj h b) (proj h c) * cochain a b * cochain (a * b) c =
      cochain b c * cochain a (b * c) := by
  simp only [cochain, fn_mul, deg_mul, proj, MonoidHom.mk'_apply]
  rw [omega_one_mul h]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

end CocycleExtension

end FusionFieldTheory
