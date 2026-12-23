/-
The group of the integral polynomials of degree two and the shifts of the variable.
-/
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Ring

/-!
# Quadratic polynomials and shifts

The shifts `s ↦ s + n` act on the integral polynomials of degree at most two.  The semidirect
product is a torsion-free group of nilpotency class three.

## Main definitions and results

* `QuadraticShift`: the group.
* `QuadraticShift.lowerCentralSeries_eq_bot`: its class.
-/

/-- The integral polynomials `a s² + b s + c` of degree at most two with the shifts `s ↦ s + n`:
quadruples of integers with the multiplication `(n, f) * (n', f') = (n + n', f + f'(s + n))`. -/
@[ext] structure QuadraticShift where
  /-- The shift. -/
  n : ℤ
  /-- The quadratic coefficient. -/
  a : ℤ
  /-- The linear coefficient. -/
  b : ℤ
  /-- The constant coefficient. -/
  c : ℤ

namespace QuadraticShift

instance instMul : Mul QuadraticShift :=
  ⟨fun x y => ⟨x.n + y.n, x.a + y.a, x.b + y.b + 2 * x.n * y.a,
    x.c + y.c + x.n * y.b + x.n ^ 2 * y.a⟩⟩

instance instOne : One QuadraticShift := ⟨⟨0, 0, 0, 0⟩⟩

instance instInv : Inv QuadraticShift :=
  ⟨fun x => ⟨-x.n, -x.a, 2 * x.n * x.a - x.b, x.n * x.b - x.n ^ 2 * x.a - x.c⟩⟩

theorem mul_def (x y : QuadraticShift) : x * y = ⟨x.n + y.n, x.a + y.a, x.b + y.b + 2 * x.n * y.a,
    x.c + y.c + x.n * y.b + x.n ^ 2 * y.a⟩ := rfl

theorem one_def : (1 : QuadraticShift) = ⟨0, 0, 0, 0⟩ := rfl

theorem inv_def (x : QuadraticShift) :
    x⁻¹ = ⟨-x.n, -x.a, 2 * x.n * x.a - x.b, x.n * x.b - x.n ^ 2 * x.a - x.c⟩ := rfl

instance instGroup : Group QuadraticShift :=
  Group.ofLeftAxioms (fun x y z => by ext <;> simp only [mul_def] <;> ring)
    (fun x => by ext <;> simp [mul_def, one_def])
    fun x => by ext <;> simp only [mul_def, one_def, inv_def] <;> ring

open scoped commutatorElement

/-- The group has class three. -/
theorem lowerCentralSeries_eq_bot : (⊤ : Subgroup QuadraticShift).lowerCentralSeries 3 = ⊥ := by
  let f : QuadraticShift →* Multiplicative (ℤ × ℤ) :=
    { toFun := fun x => .ofAdd (x.n, x.a), map_one' := rfl, map_mul' := fun x y => rfl }
  refine Subgroup.lowerCentralSeries_succ_eq_bot ⊤ ?_
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
  intro x hx y _
  have h1 : f x = 1 := Abelianization.commutator_subset_ker f hx
  have hn : x.n = 0 := congrArg (fun z : Multiplicative (ℤ × ℤ) => z.toAdd.1) h1
  have ha : x.a = 0 := congrArg (fun z : Multiplicative (ℤ × ℤ) => z.toAdd.2) h1
  refine Subgroup.mem_center_iff.2 fun z => ?_
  simp only [commutatorElement_def]
  ext <;> simp only [mul_def, inv_def, hn, ha] <;> ring

end QuadraticShift
