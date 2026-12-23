/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Regular functions on schemes

A function on a scheme is regular if it is a zero divisor in no stalk. Regular functions stay
regular along flat maps and can be cancelled.

## Main definitions

* `AlgebraicGeometry.Scheme.IsRegularFunction`: the regular functions.
-/

universe u

open CategoryTheory
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme

variable {X X' : Scheme.{u}}

/-- A function is regular if it is a zero divisor in no stalk. -/
def IsRegularFunction (f : Γ(X, ⊤)) : Prop :=
  ∀ x : X, X.presheaf.germ ⊤ x trivial f ∈ (X.presheaf.stalk x)⁰

/-- Flat algebras keep elements that are no zero divisors. -/
theorem _root_.RingHom.Flat.map_mem_nonZeroDivisors {R S : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} (hφ : φ.Flat) {r : R} (hr : r ∈ R⁰) : φ r ∈ S⁰ := by
  algebraize [φ]
  refine mem_nonZeroDivisors_iff_right.2 fun s hs => ?_
  refine Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) hr ?_
  change r • s = r • 0
  rw [smul_zero, Algebra.smul_def, mul_comm]
  exact hs

variable {f : Γ(X, ⊤)}

/-- **Regular functions stay regular along flat maps.** -/
theorem IsRegularFunction.appTop (hf : IsRegularFunction f) (g : X' ⟶ X) [Flat g] :
    IsRegularFunction (g.appTop f) := fun x => by
  have h := (Flat.stalkMap g x).map_mem_nonZeroDivisors (hf (g x))
  exact (congrArg (· ∈ (X'.presheaf.stalk x)⁰)
    (Scheme.Hom.germ_stalkMap_apply g ⊤ x trivial f)).mp h

/-- Regular functions are no zero divisors. -/
theorem IsRegularFunction.mem_nonZeroDivisors (hf : IsRegularFunction f) : f ∈ Γ(X, ⊤)⁰ := by
  refine mem_nonZeroDivisors_iff_right.2 fun a ha => ?_
  refine TopCat.Presheaf.section_ext X.sheaf ⊤ a 0 fun x hx => ?_
  have h := map_mul (X.presheaf.germ ⊤ x hx).hom a f
  rw [ha, map_zero] at h
  exact (mem_nonZeroDivisors_iff_right.1 (hf x) _ h.symm).trans (map_zero _).symm

/-- On an affine scheme a function that is no zero divisor is regular. -/
theorem isRegularFunction_of_isAffine [IsAffine X] (hf : f ∈ Γ(X, ⊤)⁰) :
    IsRegularFunction f := fun x => by
  let := X.presheaf.algebra_section_stalk (U := ⊤) ⟨x, trivial⟩
  have := (isAffineOpen_top X).isLocalization_stalk ⟨x, trivial⟩
  have := IsLocalization.flat (R := Γ(X, ⊤)) (X.presheaf.stalk x)
    ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl
  exact (RingHom.flat_algebraMap_iff.2 this).map_mem_nonZeroDivisors hf

/-- A function is regular if it is so near each point. -/
theorem isRegularFunction_of_exists (h : ∀ x : X, ∃ (U : Scheme.{u}) (g : U ⟶ X),
    IsOpenImmersion g ∧ x ∈ Set.range g ∧ IsRegularFunction (g.appTop f)) :
    IsRegularFunction f := fun x => by
  obtain ⟨U, g, hg, ⟨y, rfl⟩, h⟩ := h x
  refine mem_nonZeroDivisors_iff_right.2 fun a ha => ?_
  have h1 := (Scheme.Hom.germ_stalkMap_apply g ⊤ y trivial f)
  have h2 := congrArg (g.stalkMap y) ha
  rw [map_mul, map_zero, h1] at h2
  have h3 := mem_nonZeroDivisors_iff_right.1 (h y) _ h2
  exact (ConcreteCategory.bijective_of_isIso (g.stalkMap y)).1 (h3.trans (map_zero _).symm)

end AlgebraicGeometry.Scheme
