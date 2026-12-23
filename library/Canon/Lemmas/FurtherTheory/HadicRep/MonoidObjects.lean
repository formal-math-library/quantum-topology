/-
Algebras with an action of the h-adic quantum group are monoid objects.
-/
import Mathlib.Algebra.Ring.Ext
import Canon.Lemmas.FurtherTheory.HadicRep.Mon

/-!
# Algebras in the category of representations are its monoid objects

An algebra in a monoidal category is an object with a product and a unit that satisfy the
associative and the unit law. For locally finite representations of the h-adic quantum group these
are the algebras of `FurtherTheory.HadicRepAlgebra`: an associative algebra over `ℂ⟦X⟧` with an
action that is locally finite and for which the product and the unit are morphisms.

* `FurtherTheory.HadicRepAlgebra.bijective_toMon`: **algebras are monoid objects.**
-/

open PowerSeries CategoryTheory MonoidalCategory MonObj TensorProduct QuantumGroup

noncomputable section

namespace FurtherTheory.HadicRepAlgebra

universe u₁ u₂

variable {𝔥 : Type u₁} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type u₂} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- Algebra structures with the same scalars over equal rings are equal. -/
theorem algebra_heq {R A : Type*} [CommSemiring R] {r r' : Ring A} (h : r = r')
    {a : @Algebra R A _ r.toSemiring} {a' : @Algebra R A _ r'.toSemiring}
    (ha : ∀ s, @algebraMap R A _ _ a s = @algebraMap R A _ _ a' s) : HEq a a' := by
  subst h
  exact heq_of_eq (Algebra.algebra_ext a a' ha)

/-- **Algebras in the category of representations** of the h-adic quantum group are the monoid
objects of this monoidal category: every monoid object comes from exactly one algebra. -/
theorem bijective_toMon :
    Function.Bijective (toMon : HadicRepAlgebra.{u₁, u₂, 0} Λ B α → Mon (HadicRep Λ B α)) := by
  refine ⟨fun X Y h => ?_, fun M => ⟨ofMon M, ?_⟩⟩
  · have left (Z : HadicRepAlgebra.{u₁, u₂, 0} Λ B α) : ofMon (toMon Z) = Z := by
      cases Z with | @mk A r a op h₁ h₂ h₃
      have hr : (toMon ⟨A, op, h₁, h₂, h₃⟩).X.monRing = r := Ring.ext rfl rfl
      unfold ofMon
      congr 1
      · exact algebra_heq (A := A) hr fun s => (congrArg (s • ·) (map_one (algebraMap ℂ⟦X⟧ A))).trans
          (Algebra.algebraMap_eq_smul_one s).symm
      all_goals exact proof_irrel_heq _ _
    rw [← left X, h, left]
  · exact congrArg (@Mon.mk _ _ _ M.X) (MonObj.ext _ _ (HadicRep.Hom.ext (mul'_ofMon M)))

end FurtherTheory.HadicRepAlgebra
