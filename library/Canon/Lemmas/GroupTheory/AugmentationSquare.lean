/-
The square of the augmentation ideal of a group ring, and homomorphisms to the integers.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel

/-!
# The square of the augmentation ideal and homomorphisms to the integers

Let `R` be a ring, `G` a group and `χ` a homomorphism from `G` to the integers. The additive map
`δ : R[G] → R` with `δ (a g) = a * χ g` satisfies `δ (x * y) = δ x * ε y + ε x * δ y`, where `ε` is
the augmentation. Hence `δ` vanishes on the square of the augmentation ideal, and if `g - 1` lies
in that square then `χ g` is zero in `R`.

The augmentation enters as any ring homomorphism `ε : R[G] →+* R` with `ε (a g) = a`.

* `MonoidAlgebra.characterSum χ`: the additive map `δ`.
* `MonoidAlgebra.characterSum_mul`: the product rule.
* `MonoidAlgebra.characterSum_eq_zero_of_mem_sq`: `δ` vanishes on the square of the kernel of
  `ε`.
* `MonoidAlgebra.intCast_eq_zero_of_of_sub_one_mem_sq`: if `g - 1` lies in that square, then
  `χ g` is zero in `R`.
-/

namespace MonoidAlgebra

variable {R G : Type*} [Ring R] [Group G]

/-- The additive map `R[G] → R` that sends `a g` to `a * χ g`, for a homomorphism `χ` from `G` to
the integers. -/
noncomputable def characterSum (χ : G →* Multiplicative ℤ) : MonoidAlgebra R G →+ R :=
  liftNC (AddMonoidHom.id R) fun g => ((Multiplicative.toAdd (χ g) : ℤ) : R)

/-- The value of `characterSum χ` on `a g`. -/
theorem characterSum_single (χ : G →* Multiplicative ℤ) (g : G) (a : R) :
    characterSum χ (single g a) = a * ((Multiplicative.toAdd (χ g) : ℤ) : R) :=
  liftNC_single _ _ _ _

/-- The product rule for `characterSum χ`, with respect to a ring homomorphism `ε` with
`ε (a g) = a`. -/
theorem characterSum_mul (ε : MonoidAlgebra R G →+* R) (hε : ∀ g a, ε (single g a) = a)
    (χ : G →* Multiplicative ℤ) (x y : MonoidAlgebra R G) :
    characterSum χ (x * y) = characterSum χ x * ε y + ε x * characterSum χ y := by
  induction x using induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, map_add, add_mul, add_mul]; abel
  | single g a =>
    induction y using induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add, map_add, mul_add, mul_add]; abel
    | single h b =>
      rw [single_mul_single, characterSum_single, characterSum_single, characterSum_single, hε, hε,
        map_mul, toAdd_mul, Int.cast_add, mul_add, mul_assoc a _ b,
        ((Int.cast_commute (Multiplicative.toAdd (χ g)) b)).eq, mul_assoc, mul_assoc]

/-- `characterSum χ` vanishes on the square of the kernel of a ring homomorphism `ε` with
`ε (a g) = a`. -/
theorem characterSum_eq_zero_of_mem_sq (ε : MonoidAlgebra R G →+* R)
    (hε : ∀ g a, ε (single g a) = a) (χ : G →* Multiplicative ℤ) {x : MonoidAlgebra R G}
    (hx : x ∈ RingHom.ker ε ^ 2) : characterSum χ x = 0 := by
  rw [Ideal.IsTwoSided.pow_succ, Submodule.pow_one] at hx
  refine Submodule.mul_induction_on hx (fun r hr s hs => ?_) fun a b ha hb => ?_
  · rw [characterSum_mul ε hε, (RingHom.mem_ker).1 hr, (RingHom.mem_ker).1 hs,
      mul_zero, zero_mul, add_zero]
  · rw [map_add, ha, hb, add_zero]

/-- If `g - 1` lies in the square of the kernel of a ring homomorphism `ε` with `ε (a g) = a`,
then every homomorphism from `G` to the integers takes at `g` a value that is zero in `R`. -/
theorem intCast_eq_zero_of_of_sub_one_mem_sq (ε : MonoidAlgebra R G →+* R)
    (hε : ∀ g a, ε (single g a) = a) (χ : G →* Multiplicative ℤ) {g : G}
    (h : of R G g - 1 ∈ RingHom.ker ε ^ 2) : ((Multiplicative.toAdd (χ g) : ℤ) : R) = 0 := by
  have h1 := characterSum_eq_zero_of_mem_sq ε hε χ h
  rw [map_sub, of_apply, one_def, characterSum_single, characterSum_single, map_one, toAdd_one,
    Int.cast_zero, mul_zero, sub_zero, one_mul] at h1
  exact h1

end MonoidAlgebra
