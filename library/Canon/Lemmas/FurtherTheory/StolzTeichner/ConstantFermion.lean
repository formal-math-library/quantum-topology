import Canon.Lemmas.FurtherTheory.StolzTeichner.CircleAlgebra
import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedValue
import Canon.Lemmas.FurtherTheory.StolzTeichner.CoreSpinors
import Canon.Lemmas.FurtherTheory.StolzTeichner.FermionVacuum
import Canon.Lemmas.FurtherTheory.StolzTeichner.PointCircle

/-!
# The constant twist is not fermionic

In the algebra that a fermionic twist gives to the circle the spinors `exp (2πikx) θ` satisfy the
canonical anticommutation relations.  The algebra of a constant twist has no odd elements except
zero.

## Main results

* `FurtherTheory.FermionicPowers.IsConstant.isEmpty_fermion`: constant twists are not fermionic.
-/

open TopologicalSpace Set
open scoped Manifold

noncomputable section

universe u

namespace FurtherTheory

open CSManifold ModuleSheaf Bordism.Over

open SuperCylinder

variable {T : Twist.{0} 𝓘(ℝ, Unit) Unit}

namespace FermionicPowers.IsConstant

/-- The algebras of a constant twist over the point have only even elements. -/
theorem parity_eq {T : Twist.{u} 𝓘(ℝ, Unit) Unit} (hT : IsConstant T) {S : CSManifold.{u}}
    (hS : S.IsPoint) {A₀ A₁ : Collar.OverPoint S} (B : Bordism.Over A₀ A₁)
    (x : (T.obj B).sections ⊤) : (T.obj B).parity ⊤ x = x := by
  obtain ⟨e, he, -⟩ := hT
  let := S.functionsTopology ⊤
  obtain ⟨r, rfl⟩ := ((he B).2 ⊤).surjective x
  refine ((T.obj B).parity_smul _ _ _).trans ?_
  rw [hS.parity_eq, ← (T.obj B).restrict_parity, (he B).1, pow_zero, one_smul]

/-- The unit of the algebra of a constant twist is not zero. -/
theorem one_ne_zero {T : Twist.{u} 𝓘(ℝ, Unit) Unit} (hT : IsConstant T) {S : CSManifold.{u}}
    [Nonempty S.space] (A : Collar.OverPoint S) : T.one A ≠ 0 := by
  intro h
  obtain ⟨e, he, -⟩ := hT
  let := S.functionsTopology ⊤
  have h₀ : ∀ x, x = (0 : (T.obj (refl A)).sections ⊤) := fun x => by
    refine (T.one_glue (.reflRight (refl A)) rfl ⊤ x).symm.trans ?_
    rw [h, map_zero, map_zero, LinearMap.zero_apply]
  have := nontrivial_functions (S := S) (U := ⊤) (x := Classical.arbitrary _) trivial
  exact _root_.one_ne_zero (((he (refl A)).2 ⊤).injective ((h₀ _).trans (h₀ _).symm) :
    (1 : S.functions ⊤) = 0)

/-- A constant twist is not fermionic. -/
theorem isEmpty_fermion (hT : IsConstant T) : IsEmpty (Fermion T) := by
  refine ⟨fun F => ?_⟩
  have : Nonempty (superDomain 0 0 ⊤).space := ⟨⟨0, trivial⟩⟩
  exact hT.one_ne_zero pointCircle <|
    (F.isFockModule_vacuum isPoint_superDomain (B := refl pointCircle) rfl).1.2.1.one_eq_zero
      (hT.parity_eq isPoint_superDomain _)

end FermionicPowers.IsConstant

end FurtherTheory

end
