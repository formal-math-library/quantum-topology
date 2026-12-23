/-
The group with two elements translating the functions on its points.
-/
import Canon.Lemmas.Hamiltonian.Level
import Canon.Lemmas.Hamiltonian.PlaneGroup
import Mathlib.Data.ZMod.Basic

/-!
# Translations of two points

A finite group has no tangent vectors, so its translations of the functions on its points are
Hamiltonian for the zero bracket with comoment map zero.

## Main definitions

* `HamiltonianWitness.translation`: the translations for the group with two elements.
* `HamiltonianWitness.twoOut`: an action on the functions on two points as a morphism out of the
  unit.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup

namespace HamiltonianWitness

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

/-- The constant group with two elements. -/
abbrev two : ComplexAlgebraicGroup := constantGroup (Multiplicative (ZMod 2))

/-- The functions on the two points. -/
abbrev functionsTwo : Type := Multiplicative (ZMod 2) → ℂ

/-- The constant group has no tangent vectors. -/
theorem toForm_two_eq_zero (ξ : two.LieAlg) (a : two.functions) :
    PointDerivation.toForm ℂ two.functions ξ a = 0 := by
  have he : ∀ e : two.functions, e * e = e → PointDerivation.toForm ℂ two.functions ξ e = 0 := by
    intro e he
    have h1 := PointDerivation.toForm_mul ξ e e
    have hc := congrArg (Coalgebra.counit (R := ℂ) (A := two.functions)) he
    rw [Bialgebra.counit_mul] at hc
    rw [he] at h1
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hc with h | h <;> rw [h] at h1
    · simpa using h1
    · simpa using h1
  let δ₀ : two.functions := (Pi.single 1 1 : functionsTwo)
  let δ₁ : two.functions := (Pi.single (Multiplicative.ofAdd 1) 1 : functionsTwo)
  let a' : functionsTwo := a
  have ha : a = a' 1 • δ₀ + a' (Multiplicative.ofAdd 1) • δ₁ := by
    refine funext (fun g : Multiplicative (ZMod 2) => ?_)
    change a' g = a' 1 * (Pi.single 1 1 : functionsTwo) g +
      a' (Multiplicative.ofAdd 1) * (Pi.single (Multiplicative.ofAdd 1) 1 : functionsTwo) g
    obtain rfl | rfl : g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide)]; simp
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide)]; simp
  rw [ha, map_add, map_smul, map_smul, he δ₀, he δ₁]
  · simp
  · refine funext (fun g : Multiplicative (ZMod 2) => ?_)
    change (Pi.single (Multiplicative.ofAdd 1) 1 : functionsTwo) g *
      (Pi.single (Multiplicative.ofAdd 1) 1 : functionsTwo) g =
      (Pi.single (Multiplicative.ofAdd 1) 1 : functionsTwo) g
    rcases eq_or_ne g (Multiplicative.ofAdd 1) with rfl | hg
    · simp
    · simp [hg]
  · refine funext (fun g : Multiplicative (ZMod 2) => ?_)
    change (Pi.single 1 1 : functionsTwo) g * (Pi.single 1 1 : functionsTwo) g =
      (Pi.single 1 1 : functionsTwo) g
    rcases eq_or_ne g 1 with rfl | hg
    · simp
    · simp [hg]

/-- Functions with the zero bracket. -/
abbrev functionsBracket := PoissonPlane.zeroBracket ℂ two.functions

/-- The translations of the functions on the two points. -/
def translation : HamiltonianAction functionsBracket two where
  coaction := RightComodule.self ℂ two.functions
  coact_one := Bialgebra.comul_one
  coact_mul := Bialgebra.comul_mul
  act_bracket g a b := by simp [PoissonPlane.zeroBracket_apply]
  comoment := 0
  comoment_lie ξ η := by simp
  comoment_adjoint g ξ := by simp
  bracket_comoment ξ a := by
    rw [show PointDerivation.toForm ℂ two.functions ξ = 0 from LinearMap.ext (toForm_two_eq_zero ξ)]
    simp [RightComodule.formAction_apply]

/-- A morphism out of the unit from one action on the functions. -/
def twoOut (a : HamiltonianAction functionsBracket two) :
    HamiltonianAlgebra (Sum.elim noGroup fun _ : Unit ↦ two) :=
  outgoing a

end HamiltonianWitness

end
