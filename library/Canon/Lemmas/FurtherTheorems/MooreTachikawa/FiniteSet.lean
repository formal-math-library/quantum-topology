/-
Finite sets as symplectic varieties.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Nondegenerate
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.FiniteGroup
import Canon.Lemmas.Poisson.PlaneBracket

/-!
# Finite sets with an action of a finite group

A finite set is a symplectic variety of dimension zero, on which a finite group acts by
permutations.

## Main definitions

* `FurtherTheorems.MooreTachikawa.permAction`: the Hamiltonian action on the functions.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianWitness
open GarsideBaxter.MooreTachikawa (IsHolonomic)
open PoissonPlane (zeroBracket)

namespace FurtherTheorems.MooreTachikawa

/-- A permutation of a set moves the functions on it. -/
def permFunctions (S : Type) : Equiv.Perm S →* ((S → ℂ) ≃ₐ[ℂ] (S → ℂ)) where
  toFun e := AlgEquiv.ofAlgHom (AlgHom.pi fun s ↦ Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (e⁻¹ s))
    (AlgHom.pi fun s ↦ Pi.evalAlgHom ℂ (fun _ ↦ ℂ) (e s))
    (AlgHom.ext fun f ↦ funext fun s ↦ congrArg f (e.apply_symm_apply s))
    (AlgHom.ext fun f ↦ funext fun s ↦ congrArg f (e.symm_apply_apply s))
  map_one' := rfl
  map_mul' e e' := AlgEquiv.ext fun f ↦ funext fun s ↦ by
    show f ((e * e')⁻¹ s) = f (e'⁻¹ (e⁻¹ s))
    rw [mul_inv_rev, Equiv.Perm.mul_apply]

variable {Γ S : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ]

/-- The Hamiltonian action of a finite group on the functions on a set. -/
def permAction (ρ : Γ →* Equiv.Perm S) : HamiltonianAction (zeroBracket ℂ (S → ℂ)) (constantGroup Γ) :=
  finiteAction ((permFunctions S).comp ρ) fun _ _ _ ↦ map_zero _

theorem permAction_act (ρ : Γ →* Equiv.Perm S) (g : Γ) (f : S → ℂ) (s : S) :
    (permAction ρ).act (constantPoint g) f s = f ((ρ g)⁻¹ s) :=
  congrFun (finiteAction_act _ _ g f) s

/-- A finite set is holonomic. -/
theorem isHolonomic_set (S : Type) [Finite S] : IsHolonomic (zeroBracket ℂ (S → ℂ)) := by
  classical
  have := Fintype.ofFinite S
  intro K _ _ _ φ δ hδ hker
  have h0 : δ = 0 := LinearMap.pi_ext' fun s ↦ LinearMap.ext_ring ?_
  · rw [h0]
    exact zero_mem _
  · have hs : (Pi.single s 1 : S → ℂ) * Pi.single s 1 = Pi.single s 1 := by
      rw [← Pi.single_mul, one_mul]
    have h := hδ (Pi.single s 1) (Pi.single s 1)
    have hφ := congrArg φ hs
    rw [hs] at h
    rw [map_mul] at hφ
    rcases IsIdempotentElem.iff_eq_zero_or_one.1 hφ with h' | h' <;> rw [h'] at h <;>
      simpa using h

/-- A finite set is a holomorphic symplectic variety. -/
theorem isHolomorphicSymplecticVariety_set (S : Type) [Finite S] :
    (zeroBracket ℂ (S → ℂ)).IsHolomorphicSymplecticVariety :=
  (isHolonomic_set S).isHolomorphicSymplecticVariety

end FurtherTheorems.MooreTachikawa
