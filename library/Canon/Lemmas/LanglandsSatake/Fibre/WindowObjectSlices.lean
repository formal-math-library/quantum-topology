/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.ConvolutionWindows
import Canon.Lemmas.LanglandsSatake.Fibre.WindowFactorData
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSliceData
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSliceExchanges

/-!
# The slices of the family of an object on a window

On the window from `a` to `b` times the line, with the retractions of the translation, the family
of an object has slices at the origin and at a point `t`; with the cuts of their products with the
window of level zero these form the slices of the family of an object.

## Main definitions

* `LanglandsSatake.familyLine`, `LanglandsSatake.latticeLine`, `LanglandsSatake.latticeSpace`
* `LanglandsSatake.windowRetraction`, `LanglandsSatake.windowParameter`
* `LanglandsSatake.windowObjectSlices`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
open scoped Polynomial
open Polynomial (X)

namespace LanglandsSatake

attribute [local instance] SheafOfModules.isGrothendieckAbelian smooth_graphAmbient
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver MatrixRealisation.smooth_latticeAmbient
  smooth_line

variable {k : Type u} [Field k] [CharZero k] [Algebra.Smooth k k[X]] {H : Type u}
  [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (a b : ℕ) (c : k) (r : k[X])

/-- The window times the line. -/
abbrev familyLine : SmoothSpace k :=
  ⟨graphAmbient ρ a b ⨯ baseOver k k[X], smooth_graphAmbient_baseOver ρ a b⟩

/-- The lattices of a level times the line. -/
abbrev latticeLine : SmoothSpace k :=
  ⟨ρ.latticeAmbient b k ⨯ baseOver k k[X], smooth_latticeAmbient_baseOver ρ b⟩

/-- The lattices of a level. -/
abbrev latticeSpace : SmoothSpace k :=
  ⟨ρ.latticeAmbient b k, MatrixRealisation.smooth_latticeAmbient ρ b k⟩

/-- The retraction of the translation onto the slice at `c`. -/
abbrev windowRetraction : (familyLine ρ a b).toOver ⟶ (windowSpace ρ a b).toOver :=
  sliceRetraction (familyShiftIso ρ a b (X : k[X]) :
    graphAmbient ρ a b ⨯ baseOver k k[X] ≅ graphAmbient ρ a b ⨯ baseOver k k[X])
      (Polynomial.aeval c)

/-- A function of the line on the window times the line. -/
abbrev windowParameter : Γ((familyLine (k := k) ρ a b).toOver.left, ⊤) :=
  parameterFunction (graphAmbient ρ a b) r

variable [IsAlgClosed k]
  [∀ {P Q : SmoothSpace k} (A : P.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).obj A)]
  [∀ {P Q : SmoothSpace k} (B : Q.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).flip.obj B)]
variable {Nsys : AssociatorSystem (smoothExternalSystem k)} (U : PointProducts Nsys)
  {C : Type*} [Category C] {F : C ⥤ ModuleCat.{u} k}
  {obj : C → ∀ a b, (windowSpace ρ a b).Modules} {A : C} (t : k)
  [(sliceImage (windowRetraction ρ a b 0) (windowParameter ρ a b X)).Additive]
  [PreservesFiniteLimits (sliceImage (windowRetraction ρ a b 0) (windowParameter ρ a b X))]
  [PreservesFiniteColimits (sliceImage (windowRetraction ρ a b 0) (windowParameter ρ a b X))]
  [(sliceImage (windowRetraction ρ a b 0) (windowParameter ρ a b X)).Linear k]
  [(sliceImage (windowRetraction ρ a b t) (windowParameter ρ a b (X - Polynomial.C t))).Additive]
  [PreservesFiniteLimits (sliceImage (windowRetraction ρ a b t) (windowParameter ρ a b (X - Polynomial.C t)))]
  [PreservesFiniteColimits (sliceImage (windowRetraction ρ a b t) (windowParameter ρ a b (X - Polynomial.C t)))]
  [(sliceImage (windowRetraction ρ a b t) (windowParameter ρ a b (X - Polynomial.C t))).Linear k]

set_option maxHeartbeats 400000 in
-- the exactness of the slices of pairs is read in the system of smooth spaces
/-- **The slices of the family of an object on a window**, at the origin and at the point `t`. -/
def windowObjectSlices {K : (familyLine ρ a b).Modules} {M : (windowSpace ρ a b).Modules}
    (θ₀ : (cutTarget (windowParameter ρ a b X)).obj K ≅
      (sliceImage (windowRetraction ρ a b 0) (windowParameter ρ a b X)).obj (obj A a b))
    (hγ₀ : ∀ m, Function.Bijective (gysinClass (sliceImage (windowRetraction ρ a b 0) (windowParameter ρ a b X))
      (sliceClass (windowRetraction ρ a b 0) (windowParameter ρ a b X)) (N := obj A a b) (m := m) rfl))
    (θ₁ : (cutTarget (windowParameter ρ a b (X - Polynomial.C t))).obj K ≅
      (sliceImage (windowRetraction ρ a b t) (windowParameter ρ a b (X - Polynomial.C t))).obj M)
    (hγ₁ : ∀ m, Function.Bijective (gysinClass (sliceImage (windowRetraction ρ a b t) (windowParameter ρ a b (X - Polynomial.C t)))
      (sliceClass (windowRetraction ρ a b t) (windowParameter ρ a b (X - Polynomial.C t))) (N := M) (m := m) rfl))
    (hcut : ∀ n, Function.Bijective fun x : Ext.{u} (structureModule (familyLine ρ a b).toOver) K n =>
        x.comp (cut (windowParameter ρ a b (X - Polynomial.C t)) K) rfl)
    (e : structureModule (windowSpace ρ a b).toOver ≅
      ((smoothPullbackSystem k).pull (U.terminal.from (windowSpace ρ a b))).obj U.O)
    (source : F.obj A →ₗ[k] ∀ n, Ext.{u} (structureModule (windowSpace ρ a b).toOver) M n) :
    PairingWindows.ObjectSlices (k := k) U F obj A a b :=
  have : Smooth (windowRetraction ρ a b (0 : k)).left := smooth_windowRetraction ρ a b (X : k[X]) _
  have : Smooth (windowRetraction ρ a b t).left := smooth_windowRetraction ρ a b (X : k[X]) _
  have h₀ := exact_systemPairSlice ρ a b (X : k[X]) (X : k[X]) (Polynomial.aeval (0 : k))
  have h₁ := exact_systemPairSlice ρ a b (X : k[X]) (X - Polynomial.C t : k[X]) (Polynomial.aeval t)
  { T := familyLine ρ a b
    T₁ := windowSpace ρ a b
    unit := structureModule (familyLine ρ a b).toOver
    family := K
    unit₁ := structureModule (windowSpace ρ a b).toOver
    module₁ := M
    fibre₀ := (sliceFactorFibre (windowRetraction ρ a b 0) (windowParameter ρ a b X) θ₀ hγ₀).ofUnitIso e
    fibre₁ := (sliceFactorFibre (windowRetraction ρ a b t) (windowParameter ρ a b (X - Polynomial.C t)) θ₁ hγ₁).ofUnitIso (Iso.refl _)
    surjective₁ := fun n => surjective_comp_ofUnitIso_sliceFactorFibre_cls (windowRetraction ρ a b t)
      (windowParameter ρ a b (X - Polynomial.C t)) θ₁ hγ₁ (Iso.refl _) n (hcut n)
    source := source
    G₀ := modulePullback (systemPairMap (windowRetraction ρ a b 0) (windowSpace ρ 0 a))
    G₁ := modulePullback (systemPairMap (windowRetraction ρ a b t) (windowSpace ρ 0 a))
    C₀ := cutTarget (systemPairFunction (windowParameter ρ a b X) (windowSpace ρ 0 a))
    C₁ := cutTarget (systemPairFunction (windowParameter ρ a b (X - Polynomial.C t)) (windowSpace ρ 0 a))
    additive₀ := h₀.2.2.2.2.2.1
    leftExact₀ := h₀.2.2.2.1
    rightExact₀ := h₀.2.2.2.2.1
    additive₁ := h₁.2.2.2.2.2.1
    leftExact₁ := h₁.2.2.2.1
    rightExact₁ := h₁.2.2.2.2.1
    c₀ := fun R => cut _ R
    c₁ := fun R => cut _ R }

end LanglandsSatake

end
