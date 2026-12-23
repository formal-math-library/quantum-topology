/-
The values of the endomorphisms of the unit are the finite-dimensional vector spaces.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.EndValues
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The finite-dimensional spaces are values of endomorphisms of the unit

The category of the unit has finite sums, so `x ↦ x ⊕ ⋯ ⊕ x` (`n` summands) is an endomorphism of
the unit; its value `Hom(1, 1 ⊕ ⋯ ⊕ 1)` is `kⁿ`.  Conversely every object is a summand of such
a sum, so every value is finite-dimensional.

* `HandleCalculus.CompletedTensor.CompletedSymMonBicat.essImage_endValues_iff`: a space is
  isomorphic to the value of an endomorphism of the unit exactly if it is finite-dimensional.
-/

universe u

open CategoryTheory Bicategory Limits MonoidalCategory

noncomputable section

namespace HandleCalculus.CompletedTensor.CompletedSymMonBicat

variable {k : Type u} [Field k] (V : CompletedSymMonBicat k)

/-- The functor `x ↦ x ⊕ ⋯ ⊕ x` of the unit category, with `n` summands. -/
def copiesFunctor (n : ℕ) : Ob V.unitOb ⥤ Ob V.unitOb where
  obj x := ⨁ fun _ : Fin n => x
  map f := biproduct.map fun _ => f

/-- Summing copies is additive. -/
instance copiesFunctor_additive (n : ℕ) : (V.copiesFunctor n).Additive where
  map_add {_ _ f g} := by
    apply biproduct.hom_ext
    intro j
    simp [copiesFunctor]
    erw [Preadditive.add_comp, biproduct.map_π, biproduct.map_π]

/-- Summing copies is linear. -/
instance copiesFunctor_linear (n : ℕ) : (V.copiesFunctor n).Linear k where
  map_smul f r := by
    apply biproduct.hom_ext
    intro j
    simp [copiesFunctor]
    erw [Linear.smul_comp, biproduct.map_π]

/-- The endomorphism of the unit that sums `n` copies. -/
def copies (n : ℕ) : EndMonoidal V.unitOb :=
  homMk (V.copiesFunctor n)

variable (hk : Function.Bijective fun a : k => a • 𝟙 V.unitObj)

/-- The value of the sum of `n` copies is `kⁿ`: a morphism is its list of coordinates. -/
def copiesValue (n : ℕ) :
    (V.unitObj ⟶ ⨁ fun _ : Fin n => V.unitObj) ≃ₗ[k] (Fin n → k) where
  toFun a i := (V.endValuesOne hk).symm (a ≫ biproduct.π _ i)
  map_add' a b := funext fun i => by simp [Preadditive.add_comp]
  map_smul' r a := funext fun i => by simp [Linear.smul_comp]
  invFun c := biproduct.lift fun i => V.endValuesOne hk (c i)
  left_inv a := by
    apply biproduct.hom_ext
    intro j
    simp
  right_inv c := funext fun i => by simp

include hk in
/-- Every finite-dimensional space is isomorphic to the value of an endomorphism of the unit. -/
theorem essImage_endValues_of_finite (W : ModuleCat.{u} k) (hW : Module.Finite k W) :
    V.endValues.essImage W :=
  ⟨V.copies (Module.finrank k W),
    ⟨((V.copiesValue hk (Module.finrank k W)).trans
      (Module.finBasis k W).equivFun.symm).toModuleIso⟩⟩

include hk in
/-- The morphisms out of `1` form a finite-dimensional space. -/
theorem finite_hom_unitObj (z : Ob V.unitOb) : Module.Finite k (V.unitObj ⟶ z) := by
  obtain ⟨n, into, back, hs⟩ := V.unitObj_generates z
  classical
  refine ⟨⟨(Finset.univ.image back), eq_top_iff.2 fun a _ => ?_⟩⟩
  choose c hc using fun i => hk.2 (a ≫ into i)
  have ha : a = ∑ i, c i • back i := by
    conv_lhs => rw [← Category.comp_id a, ← hs, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Category.assoc, ← hc, Linear.smul_comp, Category.id_comp]
  rw [ha]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

include hk in
/-- The spaces isomorphic to values of endomorphisms of the unit are the finite-dimensional
ones. -/
theorem essImage_endValues_iff (W : ModuleCat.{u} k) :
    V.endValues.essImage W ↔ Module.Finite k W :=
  ⟨fun ⟨F, ⟨e⟩⟩ =>
    have : Module.Finite k (V.endValues.obj F) :=
      V.finite_hom_unitObj hk ((linFunctor F).obj V.unitObj)
    Module.Finite.equiv e.toLinearEquiv,
    V.essImage_endValues_of_finite hk W⟩

end HandleCalculus.CompletedTensor.CompletedSymMonBicat

end
