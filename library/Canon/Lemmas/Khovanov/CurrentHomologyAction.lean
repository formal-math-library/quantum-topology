/-
The exterior current algebra of sl2 acting on the homology of the differential.
-/
import Canon.Lemmas.Khovanov.CurrentOperators
import Canon.Lemmas.Homology.StableEnd
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The action of `sl₂(∧)` on homology

Endomorphisms of a module with `KhovanovB.CurrentRelations` give a linear map
`KhovanovB.CurrentRelations.homologyAction` from pairs `(a, b)` of elements of `sl₂`, standing for
`a ⊗ 1 + b ⊗ ω`, to the endomorphisms of `ker d₀ / range d₀`, by the operators
`KhovanovB.CurrentRelations.pairOperator`.  It respects the brackets of `sl₂ ⊗ R[ω]/(ω²)`: two
odd elements anticommute on homology.
-/

namespace KhovanovB

namespace CurrentRelations

open LieAlgebra DifferentialModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {e f h d₀ dMinus leeZero leePlus : Module.End R M}

/-- A matrix in `sl₂` has opposite diagonal entries. -/
theorem sl_diag (a : ↥(SpecialLinear.sl (Fin 2) R)) : a.1 1 1 = -a.1 0 0 := by
  have h := LinearMap.mem_ker.1 a.2
  rw [Matrix.traceLinearMap_apply, Matrix.trace_fin_two] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The operator of `a ⊗ 1 + b ⊗ ω`. -/
def pairOperator (e f h dMinus leePlus : Module.End R M) :
    ↥(SpecialLinear.sl (Fin 2) R) × ↥(SpecialLinear.sl (Fin 2) R) →ₗ[R] Module.End R M :=
  LinearMap.coprod ((combination h e f).comp (SpecialLinear.sl (Fin 2) R).toSubmodule.subtype)
    ((combination (vZero e dMinus) leePlus dMinus).comp
      (SpecialLinear.sl (Fin 2) R).toSubmodule.subtype)

/-- The operator of a pair is the sum of an even and an odd combination. -/
theorem pairOperator_apply
    (x : ↥(SpecialLinear.sl (Fin 2) R) × ↥(SpecialLinear.sl (Fin 2) R)) :
    pairOperator e f h dMinus leePlus x =
      combination h e f x.1.1 + combination (vZero e dMinus) leePlus dMinus x.2.1 :=
  rfl

variable (r : CurrentRelations e f h d₀ dMinus leeZero leePlus)
include r

/-- The operator of every pair keeps cycles and boundaries of `d₀`. -/
theorem pairOperator_mem
    (x : ↥(SpecialLinear.sl (Fin 2) R) × ↥(SpecialLinear.sl (Fin 2) R)) :
    pairOperator e f h dMinus leePlus x ∈ stableEnd d₀ := by
  rw [pairOperator_apply]
  refine add_mem (mem_stableEnd d₀ (c := 1) isUnit_one ?_) (mem_stableEnd d₀ (c := -1)
    isUnit_one.neg ?_)
  · rw [one_smul]
    exact (r.even_d₀ _).eq
  · rw [neg_one_smul]
    exact r.odd_d₀ _

/-- **The action on homology.** -/
def homologyAction :
    ↥(SpecialLinear.sl (Fin 2) R) × ↥(SpecialLinear.sl (Fin 2) R) →ₗ[R]
      Module.End R (LinearMap.ker d₀ ⧸ (LinearMap.range d₀).submoduleOf (LinearMap.ker d₀)) :=
  (onHomology d₀).toLinearMap.comp
    ((pairOperator e f h dMinus leePlus).codRestrict (stableEnd d₀).toSubmodule r.pairOperator_mem)

/-- The class of a cycle goes to the class of its image. -/
theorem homologyAction_mk (x : ↥(SpecialLinear.sl (Fin 2) R) × ↥(SpecialLinear.sl (Fin 2) R))
    (z : LinearMap.ker d₀) :
    r.homologyAction x (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨pairOperator e f h dMinus leePlus x z, (r.pairOperator_mem x).1 z.2⟩ :=
  rfl

/-- The value of the action as the image of the operator in the homology. -/
theorem homologyAction_apply
    (x : ↥(SpecialLinear.sl (Fin 2) R) × ↥(SpecialLinear.sl (Fin 2) R)) :
    r.homologyAction x =
      onHomology d₀ ⟨pairOperator e f h dMinus leePlus x, r.pairOperator_mem x⟩ :=
  rfl

/-- Two even elements act by the bracket of the Lie algebra. -/
theorem homologyAction_even_even (a c : ↥(SpecialLinear.sl (Fin 2) R)) :
    r.homologyAction (⁅a, c⁆, 0) = r.homologyAction (a, 0) * r.homologyAction (c, 0) -
      r.homologyAction (c, 0) * r.homologyAction (a, 0) := by
  simp only [homologyAction_apply]
  rw [← map_mul, ← map_mul, ← map_sub]
  refine congrArg _ (Subtype.ext ?_)
  simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, pairOperator_apply,
    ZeroMemClass.coe_zero, map_zero, add_zero, SpecialLinear.sl_bracket]
  exact r.even_even (sl_diag a) (sl_diag c)

/-- An even and an odd element act by the bracket of the Lie algebra, times `ω`. -/
theorem homologyAction_even_odd (a c : ↥(SpecialLinear.sl (Fin 2) R)) :
    r.homologyAction (0, ⁅a, c⁆) = r.homologyAction (a, 0) * r.homologyAction (0, c) -
      r.homologyAction (0, c) * r.homologyAction (a, 0) := by
  simp only [homologyAction_apply]
  rw [← map_mul, ← map_mul, ← map_sub]
  refine congrArg _ (Subtype.ext ?_)
  simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, pairOperator_apply,
    ZeroMemClass.coe_zero, map_zero, add_zero, zero_add, SpecialLinear.sl_bracket]
  exact r.even_odd (sl_diag a) (sl_diag c)

/-- An odd and an even element act by the bracket of the Lie algebra, times `ω`. -/
theorem homologyAction_odd_even (a c : ↥(SpecialLinear.sl (Fin 2) R)) :
    r.homologyAction (0, ⁅c, a⁆) = r.homologyAction (0, c) * r.homologyAction (a, 0) -
      r.homologyAction (a, 0) * r.homologyAction (0, c) := by
  rw [← neg_sub (r.homologyAction (a, 0) * r.homologyAction (0, c)),
    ← r.homologyAction_even_odd a c, ← map_neg, ← lie_skew, Prod.neg_mk, neg_zero]

/-- **Two odd elements anticommute on homology**, where two is not a zero divisor. -/
theorem homologyAction_odd_odd (htwo : ∀ T : Module.End R M, T + T = 0 → T = 0)
    (a c : ↥(SpecialLinear.sl (Fin 2) R)) :
    r.homologyAction (0, a) * r.homologyAction (0, c) +
      r.homologyAction (0, c) * r.homologyAction (0, a) = 0 := by
  simp only [homologyAction_apply]
  rw [← map_mul, ← map_mul, ← map_add]
  refine onHomology_eq_zero_of_homotopic d₀ _
    (-(2 * (a.1 0 0 * c.1 0 0) + a.1 0 1 * c.1 1 0 + a.1 1 0 * c.1 0 1) • leeZero) ?_
  simp only [AddMemClass.coe_add, MulMemClass.coe_mul, pairOperator_apply,
    ZeroMemClass.coe_zero, map_zero, zero_add]
  rw [r.odd_odd htwo, smul_mul_assoc, mul_smul_comm, smul_add]

omit r in
/-- If `e`, `f`, `h` keep and `dMinus`, `leePlus` exchange the two parts of a grading of the
chains by parity, an element of parity `i` shifts the parts by `i`. -/
theorem pairOperator_shift (P : ZMod 2 → Submodule R M)
    (heven : ∀ T ∈ [e, f, h], ∀ a, ∀ v ∈ P a, T v ∈ P a)
    (hodd : ∀ T ∈ [dMinus, leePlus], ∀ a, ∀ v ∈ P a, T v ∈ P (a + 1))
    (u : ↥(SpecialLinear.sl (Fin 2) R)) (a : ZMod 2) (v : M) (hv : v ∈ P a) :
    pairOperator e f h dMinus leePlus (u, 0) v ∈ P a ∧
      pairOperator e f h dMinus leePlus (0, u) v ∈ P (a + 1) := by
  have he := heven e (by simp); have hf := heven f (by simp); have hh := heven h (by simp)
  have hm := hodd dMinus (by simp); have hp := hodd leePlus (by simp)
  have h0 : vZero e dMinus v ∈ P (a + 1) := by
    simp only [vZero, LinearMap.sub_apply, Module.End.mul_apply]
    exact sub_mem (he _ _ (hm a v hv)) (hm a _ (he a v hv))
  simp only [pairOperator_apply, ZeroMemClass.coe_zero, map_zero, add_zero, zero_add,
    combination_apply, LinearMap.add_apply, LinearMap.smul_apply]
  exact ⟨add_mem (add_mem (Submodule.smul_mem _ _ (hh a v hv)) (Submodule.smul_mem _ _ (he a v hv)))
      (Submodule.smul_mem _ _ (hf a v hv)),
    add_mem (add_mem (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ (hp a v hv)))
      (Submodule.smul_mem _ _ (hm a v hv))⟩

end CurrentRelations

end KhovanovB
