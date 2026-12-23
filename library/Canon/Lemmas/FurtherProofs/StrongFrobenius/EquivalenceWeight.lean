/-
Integral weights and tensor equivalences.
-/
import Canon.Lemmas.FurtherProofs.StrongFrobenius.ModuleAlgebra
import Canon.Lemmas.TensorCat.Equivalence.Integral
import Canon.Lemmas.TensorCat.GroupTheoretical.CentralAlgebra
import Canon.Lemmas.TensorCat.RightModule.Separable

/-!
# Integral weights and tensor equivalences

The right modules over a separable algebra `B` of a fusion category `C` are a semisimple module
category, and the weight of the regular module is the dimension of `B` (`moduleWeight_regular`).  So
`FPdim(C)² / FPdim(B)` is an algebraic integer for each separable connected algebra `B` of a fusion
category with integral weights (`HasIntegralWeights.isIntegral_sq_div_FPdim`), and a fusion category
that is tensor equivalent to one with integral weights has integral weights
(`HasIntegralWeights.of_isTensorEquivalent`).
-/

namespace FurtherProofs.StrongFrobenius

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction Module TensorCat

open scoped Obj

universe w v u v₁ u₁

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- The weight of the regular module over an algebra of a fusion category is the dimension of the
algebra. -/
theorem moduleWeight_regular {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] (B : C)
    [MonObj B] : moduleWeight k C (RightMod.regular B) (RightMod.regular B) = FPdim B := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k, moduleWeight, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun x _ => by
    rw [RightMod.finrank_actionObj_regular_hom, mul_comm]

variable {k} in
/-- In a fusion category `C` with integral weights, `FPdim(C)² / FPdim(B)` is an algebraic integer
for each separable connected algebra `B`. -/
theorem HasIntegralWeights.isIntegral_sq_div_FPdim {C : Type max u v} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] (h : HasIntegralWeights k C)
    {B : C} [MonObj B] (hB : IsSeparableAlgebra B) (hB1 : finrank k (𝟙_ C ⟶ B) = 1) :
    _root_.IsIntegral ℤ (FPdimCat k C ^ 2 / FPdim B) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := RightMod.actionLinear k B
  have := RightMod.isFiniteAbelian_of_isSeparableAlgebra k hB
  have := RightMod.isSemisimple_of_isSeparableAlgebra k hB
  have hfin : Finite (SimpleClass (RightMod B)) := SimpleClass.finite_of_isFiniteAbelian k _
  rw [← moduleWeight_regular k B]
  exact h (RightMod B) (RightMod.regular B) (RightMod.simple_regular hB1)

variable {k} in
/-- A fusion category that is tensor equivalent to one with integral weights has integral
weights. -/
theorem HasIntegralWeights.of_isTensorEquivalent [CharZero k] {C : Type max u v} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] (h : HasIntegralWeights k C)
    {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
    (e : IsTensorEquivalent k D C) : HasIntegralWeights k D := by
  refine hasIntegralWeights_of_forall_algebra k fun B hB hB1 => ?_
  have hdim := e.FPdimCat_eq
  obtain ⟨F, _, hF, _⟩ := e
  have := hF.additive
  have := hF.linear
  rw [hdim, ← FrobeniusPerron.FPdim_map_obj k k F B.X]
  refine h.isIntegral_sq_div_FPdim (GroupTheoretical.isSeparableAlgebra_obj F B.X hB) ?_
  rw [← hB1, (Linear.homCongr k (Functor.Monoidal.εIso F) (Iso.refl (F.obj B.X))).finrank_eq]
  exact (LinearEquiv.ofBijective (F.mapLinearMap k)
    ⟨F.map_injective, F.map_surjective⟩).finrank_eq.symm

end FurtherProofs.StrongFrobenius
