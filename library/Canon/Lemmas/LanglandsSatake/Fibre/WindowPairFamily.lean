/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyRetraction
import Canon.Lemmas.LanglandsSatake.Fibre.ProductFactorFibre
import Canon.Lemmas.LanglandsSatake.Fibre.WindowObjectSlices

/-!
# The family of a product on the lattices of a level times the line

On the lattices of level `b` times the line, the multiplication of the family reaches the family of
a product from the window times the line and the window of level zero; its slices are along the
projection followed by the inverse of the lattice of a graph of level zero, and along the
projection.  These form the family of a product over the slices of the family of its first factor.

## Main definitions

* `LanglandsSatake.familyMultiplication`, `LanglandsSatake.latticeRetraction`
* `LanglandsSatake.windowPairFamily`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian MonoidalCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
open scoped Polynomial TensorProduct
open Polynomial (X)

namespace LanglandsSatake

attribute [local instance] SheafOfModules.isGrothendieckAbelian smooth_graphAmbient
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver MatrixRealisation.smooth_latticeAmbient
  smooth_line

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.Smooth k k[X]] {H : Type u}
  [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (a b : ℕ)

/-- The multiplication of the family, on the products of the system. -/
abbrev familyMultiplication :
    ((smoothExternalSystem k).tensor.obj (familyLine ρ a b)).obj (windowSpace ρ 0 a) ⟶
      latticeLine ρ b :=
  ⟨familyMult ρ a b (X : k[X]), smooth_familyMult ρ a b (X : k[X])⟩

/-- The retraction of the lattices of a level times the line onto the window of level zero. -/
abbrev latticeRetraction : (latticeLine (k := k) ρ b).toOver ⟶ (windowSpace ρ 0 b).toOver :=
  (prod.fst : ρ.latticeAmbient b k ⨯ baseOver k k[X] ⟶ _) ≫ inverseLattice ρ b

/-- A function of the line on the lattices times the line. -/
abbrev latticeParameter (r : k[X]) : Γ((latticeLine (k := k) ρ b).toOver.left, ⊤) :=
  parameterFunction (ρ.latticeAmbient b k) r

variable [∀ {P Q : SmoothSpace k} (A : P.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).obj A)]
  [∀ {P Q : SmoothSpace k} (B : Q.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).flip.obj B)]
  {Nsys : AssociatorSystem (smoothExternalSystem k)} {U : PointProducts Nsys}
  {C : Type*} [Category C] [MonoidalCategory C] {F : C ⥤ ModuleCat.{u} k}
  {obj : C → ∀ a b, (windowSpace ρ a b).Modules}
  {mult : PairingWindows.MultFamily (smoothExternalSystem k) (windowSpace ρ)} {A B : C}
  (D : PairingWindows.ObjectSlices (k := k) U F obj A a b)
  [(sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X]))).Additive]
  [(sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X]))).Linear k]
  [PreservesFiniteLimits (sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X])))]
  [PreservesFiniteColimits (sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X])))]

set_option synthInstance.maxHeartbeats 100000 in
-- the category of modules on a product with the space of the family is found through the system
/-- **The family of a product on the lattices of a level times the line**, with the slices of the
family of its first factor on the window times the line. -/
def windowPairFamily {L : (latticeLine (k := k) ρ b).Modules} {N₁ : (latticeSpace (k := k) ρ b).Modules}
    (L₁ : FactorFibre.{u, u} k (structureModule (latticeLine (k := k) ρ b).toOver) L
      (structureModule (latticeSpace (k := k) ρ b).toOver) N₁)
    (γ : Ext.{u} (structureModule (latticeLine (k := k) ρ b).toOver)
      ((sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X]))).obj
        (((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ 0 b))).obj U.O)) 1)
    (hγ : ∀ n, Function.Bijective (gysinClass
      (sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X]))) γ
        (N := obj (A ⊗ B) 0 b) (m := n) rfl))
    (g : ((smoothExternalSystem k).tensor.obj D.T).obj (windowSpace ρ 0 a) ⟶ latticeLine ρ b)
    (θ : sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X])) ⋙
        (smoothPullbackSystem k).pull g ⟶
      (smoothPullbackSystem k).pull (mult 0 a b) ⋙ D.G₀ ⋙ D.C₀)
    (Ψ : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull g).obj L)
      ((((smoothExternalSystem k).ext D.T (windowSpace ρ 0 a)).obj D.family).obj (obj B 0 a)) n)
    (κ : F.obj A ⊗[k] F.obj B ≃ₗ[k]
      ∀ n, Ext.{u} (structureModule (latticeSpace (k := k) ρ b).toOver) N₁ n) :
    PairingWindows.PairFamilySlices mult D B where
  space₀ := latticeLine ρ b
  space₁ := latticeSpace ρ b
  unit := structureModule (latticeLine (k := k) ρ b).toOver
  family := L
  unit₁ := structureModule (latticeSpace (k := k) ρ b).toOver
  module₁ := N₁
  fibre₁ := L₁
  push := sliceImage (latticeRetraction ρ b) (latticeParameter ρ b (X : k[X]))
  γ := γ
  gysin_bijective := hγ
  map := g
  θ := θ
  moved := Ψ
  kunneth := κ

end LanglandsSatake

end
