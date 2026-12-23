import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# The first order thickening of an algebra along the diagonal

The square-zero extension of an algebra by its differentials receives the algebra twice: as
constants and by `a ↦ a + da`.  Differentials, and with them the thickening and both inclusions,
are functorial.

## Main definitions

* `RankOne.differentialMap`, `RankOne.FirstOrder`, `RankOne.secondInclusion`,
  `RankOne.firstOrderMap`

## Main results

* `RankOne.finiteType_firstOrder`, `RankOne.exp_eq_one_add`
-/

universe u

open KaehlerDifferential TrivSqZeroExt

noncomputable section

namespace RankOne

variable {k : Type u} [CommRing k] {A B C : Type u} [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B] [CommRing C] [Algebra k C]

/-- The map on differentials along a map of algebras. -/
def differentialMap (φ : A →ₐ[k] B) : Ω[A⁄k] →+ Ω[B⁄k] :=
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  (KaehlerDifferential.map k k A B).toAddMonoidHom

/-- On exact differentials. -/
theorem differentialMap_D (φ : A →ₐ[k] B) (a : A) :
    differentialMap φ (D k A a) = D k B (φ a) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  exact KaehlerDifferential.map_D k k A B a

/-- It is semilinear. -/
theorem differentialMap_smul (φ : A →ₐ[k] B) (a : A) (w : Ω[A⁄k]) :
    differentialMap φ (a • w) = φ a • differentialMap φ w := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  change KaehlerDifferential.map k k A B (a • w) = _
  rw [LinearMap.map_smul, ← algebraMap_smul B]
  rfl

/-- It respects composition. -/
theorem differentialMap_comp (φ : A →ₐ[k] B) (ψ : B →ₐ[k] C) (w : Ω[A⁄k]) :
    differentialMap ψ (differentialMap φ w) = differentialMap (ψ.comp φ) w := by
  have hw : w ∈ Submodule.span A (Set.range (D k A)) := by
    rw [span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a, rfl⟩ := hw
    rw [differentialMap_D, differentialMap_D, differentialMap_D, AlgHom.comp_apply]
  | zero => simp only [map_zero]
  | add w w' _ _ hw hw' => simp only [map_add, hw, hw']
  | smul a w _ hw =>
    rw [differentialMap_smul, differentialMap_smul, differentialMap_smul, hw, AlgHom.comp_apply]

/-- The differentials as a module over the opposite algebra. -/
@[implicit_reducible]
def differentialsOpposite (A : Type u) [CommRing A] [Algebra k A] : Module Aᵐᵒᵖ Ω[A⁄k] :=
  Module.compHom _ ((RingHom.id A).fromOpposite mul_comm)

attribute [local instance] differentialsOpposite

/-- The actions on both sides agree. -/
theorem isCentralScalar_differentials (A : Type u) [CommRing A] [Algebra k A] :
    IsCentralScalar A Ω[A⁄k] :=
  ⟨fun _ _ => rfl⟩

/-- The constants act alike on both sides. -/
theorem isScalarTower_differentials (A : Type u) [CommRing A] [Algebra k A] :
    IsScalarTower k Aᵐᵒᵖ Ω[A⁄k] :=
  ⟨fun c a w => smul_assoc c a.unop w⟩

attribute [local instance] isCentralScalar_differentials isScalarTower_differentials

variable (k A) in
/-- The first order thickening. -/
abbrev FirstOrder : Type u := TrivSqZeroExt A Ω[A⁄k]

variable (k A) in
/-- The constants in the thickening. -/
abbrev firstInclusion : A →ₐ[k] FirstOrder k A := inlAlgHom k A Ω[A⁄k]

variable (k A) in
/-- The inclusion `a ↦ a + da`. -/
def secondInclusion : A →ₐ[k] FirstOrder k A where
  toFun a := inl a + inr (D k A a)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' a b := TrivSqZeroExt.ext (by simp) (by simp [Derivation.leibniz, op_smul_eq_smul])
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' a b := TrivSqZeroExt.ext (by simp) (by simp [add_add_add_comm])
  commutes' c := TrivSqZeroExt.ext (by simp [algebraMap_eq_inl'])
    (by simp [algebraMap_eq_inl'])

/-- The second inclusion at an element. -/
theorem secondInclusion_apply (a : A) :
    secondInclusion k A a = inl a + inr (D k A a) :=
  rfl

/-- The map of thickenings along a map of algebras. -/
def firstOrderMap (φ : A →ₐ[k] B) : FirstOrder k A →ₐ[k] FirstOrder k B where
  toFun z := inl (φ z.fst) + inr (differentialMap φ z.snd)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' z w := TrivSqZeroExt.ext (by simp)
    (by simp [differentialMap_smul, op_smul_eq_smul])
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' z w := TrivSqZeroExt.ext (by simp) (by simp)
  commutes' c := TrivSqZeroExt.ext (by simp [algebraMap_eq_inl'])
    (by simp [algebraMap_eq_inl'])

/-- The differential part of the map of thickenings. -/
theorem snd_firstOrderMap (φ : A →ₐ[k] B) (z : FirstOrder k A) :
    (firstOrderMap φ z).snd = differentialMap φ z.snd := by
  simp [firstOrderMap]

/-- The constants are natural. -/
theorem firstOrderMap_firstInclusion (φ : A →ₐ[k] B) (a : A) :
    firstOrderMap φ (firstInclusion k A a) = firstInclusion k B (φ a) :=
  TrivSqZeroExt.ext (by simp [firstOrderMap]) (by simp [firstOrderMap])

/-- The second inclusion is natural. -/
theorem firstOrderMap_secondInclusion (φ : A →ₐ[k] B) (a : A) :
    firstOrderMap φ (secondInclusion k A a) = secondInclusion k B (φ a) :=
  TrivSqZeroExt.ext (by simp [firstOrderMap, secondInclusion_apply])
    (by simp [firstOrderMap, secondInclusion_apply, differentialMap_D])

/-- The thickening of an algebra of finite type is of finite type. -/
theorem finiteType_firstOrder [Algebra.FiniteType k A] :
    Algebra.FiniteType k (FirstOrder k A) := by
  have : Module.Finite A (FirstOrder k A) :=
    inferInstanceAs (Module.Finite A (A × Ω[A⁄k]))
  exact Algebra.FiniteType.trans (S := A) inferInstance
    (Module.Finite.finiteType (R := A) (FirstOrder k A))

/-- The exponential of an element of square zero. -/
theorem exp_eq_one_add {R : Type*} [Ring R] [Module ℚ R] {a : R} (h : a ^ 2 = 0) :
    IsNilpotent.exp a = 1 + a := by
  rw [IsNilpotent.exp_eq_sum h, Finset.sum_range_succ, Finset.sum_range_one]
  simp

end RankOne

end
