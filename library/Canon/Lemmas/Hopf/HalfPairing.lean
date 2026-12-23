/-
A bilinear form on the algebra of the Klein four-group that is multiplicative on one side only.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# A form multiplicative on one side

On the algebra of `ℤˣ × ℤˣ` over `ℚ` the form `Hopf.halfPairing` takes at group elements `a`,
`b` the value `1` when `a = 1` and the first coordinate of `b` otherwise.  It is multiplicative
in `b` and not in `a`.
-/

open TensorProduct Coalgebra

noncomputable section

namespace Hopf

/-- The value of the form at two group elements. -/
def halfValue (a b : ℤˣ × ℤˣ) : ℚ :=
  if a = 1 then 1 else ((b.1 : ℤ) : ℚ)

/-- The form on the group algebra. -/
def halfPairing :
    MonoidAlgebra ℚ (ℤˣ × ℤˣ) →ₗ[ℚ] MonoidAlgebra ℚ (ℤˣ × ℤˣ) →ₗ[ℚ] ℚ :=
  (MonoidAlgebra.basis _ ℚ).constr ℚ fun a => (MonoidAlgebra.basis _ ℚ).constr ℚ (halfValue a)

/-- The form at group elements. -/
theorem halfPairing_single (a b : ℤˣ × ℤˣ) :
    halfPairing (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1) = halfValue a b := by
  rw [halfPairing, ← MonoidAlgebra.basis_apply, ← MonoidAlgebra.basis_apply,
    Module.Basis.constr_basis, Module.Basis.constr_basis]

/-- The value is multiplicative in the second element. -/
theorem halfValue_mul (a b c : ℤˣ × ℤˣ) :
    halfValue a (b * c) = halfValue a b * halfValue a c := by
  unfold halfValue
  split <;> simp

/-- The value at the unit, on either side. -/
theorem halfValue_one (a : ℤˣ × ℤˣ) : halfValue a 1 = 1 ∧ halfValue 1 a = 1 := by
  simp [halfValue]

/-- A linear identity on the group algebra may be checked on group elements. -/
theorem groupAlgebra_ext {M : Type*} [AddCommGroup M] [Module ℚ M]
    {f g : MonoidAlgebra ℚ (ℤˣ × ℤˣ) →ₗ[ℚ] M}
    (h : ∀ a, f (MonoidAlgebra.single a 1) = g (MonoidAlgebra.single a 1))
    (x : MonoidAlgebra ℚ (ℤˣ × ℤˣ)) : f x = g x :=
  LinearMap.congr_fun ((MonoidAlgebra.basis _ ℚ).ext fun a => by
    rw [MonoidAlgebra.basis_apply]; exact h a) x

/-- The law of a doublet for products on the second side holds. -/
theorem halfPairing_mul_right (x b c : MonoidAlgebra ℚ (ℤˣ × ℤˣ)) :
    halfPairing x (b * c) = LinearMap.mul' ℚ ℚ
      (TensorProduct.map (halfPairing.flip c) (halfPairing.flip b) (comul (R := ℚ) x)) := by
  refine groupAlgebra_ext (f := halfPairing.flip (b * c))
    (g := LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (halfPairing.flip c) (halfPairing.flip b) ∘ₗ
      comul) (fun a => ?_) x
  have e : halfPairing (MonoidAlgebra.single a 1) (b * c) =
      halfPairing (MonoidAlgebra.single a 1) b * halfPairing (MonoidAlgebra.single a 1) c := by
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [add_mul, map_add, hb, hb']
    | single g r =>
      induction c using MonoidAlgebra.induction_linear with
      | zero => simp
      | add c c' hc hc' => simp only [mul_add, map_add, hc, hc']
      | single g' r' =>
        rw [MonoidAlgebra.single_mul_single]
        have v : ∀ (g : ℤˣ × ℤˣ) (r : ℚ), halfPairing (MonoidAlgebra.single a 1)
            (MonoidAlgebra.single g r) = r * halfValue a g := fun g r => by
          rw [← mul_one r, ← smul_eq_mul r 1, ← MonoidAlgebra.smul_single, map_smul,
            halfPairing_single, smul_eq_mul, smul_eq_mul, mul_one]
        rw [v, v, v, halfValue_mul]
        ring
  simp only [LinearMap.flip_apply, LinearMap.comp_apply,
    (MonoidAlgebra.isGroupLikeElem_single_one a).comul_eq_tmul_self, TensorProduct.map_tmul,
    LinearMap.mul'_apply, e]
  ring

/-- The flipped form satisfies the law for products on the first side. -/
theorem flip_halfPairing_mul_left (x y b : MonoidAlgebra ℚ (ℤˣ × ℤˣ)) :
    halfPairing.flip (x * y) b = LinearMap.mul' ℚ ℚ
      (TensorProduct.map (halfPairing.flip x) (halfPairing.flip y) (comul (R := ℚ) b)) := by
  rw [LinearMap.flip_apply, mul_comm x y]
  exact halfPairing_mul_right b y x

/-- The laws of the units hold. -/
theorem halfPairing_one (x : MonoidAlgebra ℚ (ℤˣ × ℤˣ)) :
    halfPairing x 1 = counit x ∧ halfPairing 1 x = counit x := by
  constructor
  · refine groupAlgebra_ext (f := halfPairing.flip 1) (g := counit) (fun a => ?_) x
    rw [LinearMap.flip_apply, MonoidAlgebra.one_def, halfPairing_single,
      MonoidAlgebra.counit_single]
    simp [(halfValue_one a).1]
  · refine groupAlgebra_ext (f := halfPairing 1) (g := counit) (fun a => ?_) x
    rw [MonoidAlgebra.one_def, halfPairing_single, MonoidAlgebra.counit_single]
    simp [(halfValue_one a).2]

/-- Multiplicativity fails on the first side: at `a = (-1, 1)`, `a' = (1, -1)`, `b = (-1, 1)`. -/
theorem halfPairing_mul_ne :
    halfPairing (MonoidAlgebra.single (-1, 1) 1 * MonoidAlgebra.single (1, -1) 1)
        (MonoidAlgebra.single (-1, 1) 1) ≠
      halfPairing (MonoidAlgebra.single (-1, 1) 1) (MonoidAlgebra.single (-1, 1) 1) *
        halfPairing (MonoidAlgebra.single (1, -1) 1) (MonoidAlgebra.single (-1, 1) 1) := by
  rw [MonoidAlgebra.single_mul_single, one_mul, halfPairing_single, halfPairing_single,
    halfPairing_single]
  simp [halfValue, Prod.ext_iff]
  norm_num

end Hopf
