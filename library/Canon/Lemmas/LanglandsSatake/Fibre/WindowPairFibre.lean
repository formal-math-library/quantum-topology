/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.SmoothPairFibre
import Canon.Lemmas.LanglandsSatake.Fibre.WindowObjectSlices
import Canon.Lemmas.LanglandsSatake.Fibre.WindowPairCuts

/-!
# The fibres of the family of pairs on a window

At the slice of a point of the line the products of the family of an object with the modules of the
window of level zero have a fibre whose classes are cuts followed by isomorphisms, following by
which is injective.

## Main results

* `LanglandsSatake.hasCutFibre_window`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
open scoped Polynomial
open Polynomial (X C)

namespace LanglandsSatake

attribute [local instance] SheafOfModules.isGrothendieckAbelian smooth_graphAmbient
  smooth_graphAmbient_baseOver MatrixRealisation.smooth_latticeAmbient smooth_line

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.Smooth k k[X]] {H : Type u}
  [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) (a b : ℕ) (c : k) (r : k[X])
  [∀ {P Q : SmoothSpace k} (A : P.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).obj A)]
  [∀ {P Q : SmoothSpace k} (B : Q.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).flip.obj B)]

variable [(sliceImage (windowRetraction ρ a b c) (windowParameter ρ a b r)).Additive] [PreservesFiniteLimits (sliceImage (windowRetraction ρ a b c) (windowParameter ρ a b r))]
  [PreservesFiniteColimits (sliceImage (windowRetraction ρ a b c) (windowParameter ρ a b r))] [(sliceImage (windowRetraction ρ a b c) (windowParameter ρ a b r)).Linear k]
  [PreservesFiniteLimits (modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)))] [PreservesFiniteColimits (modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)))]
  [(modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)) ⋙ cutTarget (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a))).Additive] [(modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)) ⋙ cutTarget (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a))).Linear k]
  [PreservesFiniteLimits (modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)) ⋙ cutTarget (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a)))]
  [PreservesFiniteColimits (modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)) ⋙ cutTarget (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a)))]
  {K : (familyLine ρ a b).Modules} {M O₀ : (windowSpace ρ a b).Modules}
  (θ : (cutTarget (windowParameter ρ a b r)).obj K ≅ (sliceImage (windowRetraction ρ a b c) (windowParameter ρ a b r)).obj M)
  (hγ : ∀ m, Function.Bijective
    (gysinClass (sliceImage (windowRetraction ρ a b c) (windowParameter ρ a b r)) (sliceClass (windowRetraction ρ a b c) (windowParameter ρ a b r)) (N := M) (m := m) rfl))
  {N N' : (windowSpace ρ 0 a).Modules} (e : structureModule (windowSpace ρ a b).toOver ≅ O₀)

omit [∀ {P Q : SmoothSpace k} (A : P.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).obj A)]
  [∀ {P Q : SmoothSpace k} (B : Q.Modules),
    Functor.Linear k (((smoothExternalSystem k).ext P Q).flip.obj B)] in
set_option maxHeartbeats 800000 in
-- the cuts are compared with those of varieties by unfolding the system of smooth spaces
/-- **The fibre of the family of pairs at a point of the line.** -/
theorem hasCutFibre_window (hr : r = X - C c)
    (hON : IsHolonomicDModule ((((smoothExternalSystem k).ext (windowSpace ρ a b) (windowSpace ρ 0 a)).obj
      (structureModule (windowSpace ρ a b).toOver)).obj N))
    (hMN : IsHolonomicDModule ((((smoothExternalSystem k).ext (windowSpace ρ a b) (windowSpace ρ 0 a)).obj M).obj N'))
    (u₀ : N ≅ structureModule (windowSpace ρ 0 a).toOver)
    (hK : ∀ m, Function.Bijective fun x : Ext.{u}
      ((((smoothExternalSystem k).ext (familyLine ρ a b) (windowSpace ρ 0 a)).obj
        (structureModule (familyLine ρ a b).toOver)).obj N)
      ((((smoothExternalSystem k).ext (familyLine ρ a b) (windowSpace ρ 0 a)).obj K).obj N') m =>
        x.comp (cut (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a)) _) rfl) :
    PairingWindows.HasCutFibre (E := smoothExternalSystem k)
      ((sliceFactorFibre (windowRetraction ρ a b c) (windowParameter ρ a b r) θ hγ).ofUnitIso e)
      (Y := windowSpace ρ 0 a) (Q := N) (Q' := N') (G := modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)))
      (G' := cutTarget (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a))) (fun R => cut (systemPairFunction (windowParameter ρ a b r) (windowSpace ρ 0 a)) R) := by
  refine Exists.elim (exists_smoothPairFibre (systemBaseExchange (windowRetraction ρ a b c) (windowSpace ρ 0 a)) (systemCutExchange (windowParameter ρ a b r) (windowSpace ρ 0 a))
    θ hγ e (N := N) (N' := N')
    (fun L => mapExactFunctor_cut_systemCutExchange (windowParameter ρ a b r) (windowSpace ρ 0 a) L N) (fun m => ?_) (fun m => ?_)
    (fun m => ?_)) fun P h => ⟨P, h⟩
  · have : PreservesFiniteLimits (modulePullback (prod.map (sliceRetraction (familyShiftIso ρ a b (X : k[X]) :
        graphAmbient ρ a b ⨯ baseOver k k[X] ≅ graphAmbient ρ a b ⨯ baseOver k k[X])
          (Polynomial.aeval c)) (𝟙 (graphAmbient ρ 0 a)))) :=
      ‹PreservesFiniteLimits (modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)))›
    have : PreservesFiniteColimits (modulePullback (prod.map (sliceRetraction (familyShiftIso ρ a b (X : k[X]) :
        graphAmbient ρ a b ⨯ baseOver k k[X] ≅ graphAmbient ρ a b ⨯ baseOver k k[X])
          (Polynomial.aeval c)) (𝟙 (graphAmbient ρ 0 a)))) :=
      ‹PreservesFiniteColimits (modulePullback (systemPairMap (windowRetraction ρ a b c) (windowSpace ρ 0 a)))›
    refine @bijective_comp_mapExactFunctor_pairRetraction _ _ _ _ _ _ _ ρ a b c _ _ _ _ hON hMN _ _ ?_ m
    exact IsIso.comp_isIso' (Functor.map_isIso _ _)
      (((systemBaseExchange (windowRetraction ρ a b c) (windowSpace ρ 0 a)).app _).app N).isIso_hom
  · have : Smooth ((graphAmbient ρ a b ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom :=
      ((familyLine ρ a b).prod (windowSpace ρ 0 a)).smooth
    exact bijective_comp_cut_pairRetraction ρ a b c hMN u₀ hr m
  · exact hK m

end LanglandsSatake

end
