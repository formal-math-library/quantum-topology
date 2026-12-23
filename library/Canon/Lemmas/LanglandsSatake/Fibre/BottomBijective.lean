/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.BottomClasses
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# The classes on the bottom windows are those of cohomology

The lattice of a graph from level `0` is an isomorphism, so inverse image along it is bijective on
classes.  Out of a module isomorphic to the inverse image of the structure module the classes on a
bottom window are then the classes of cohomology, when this is of finite dimension: from the start
on the bottom classes are bijective.

## Main results

* `LanglandsSatake.bijective_windowClasses`, `LanglandsSatake.bijective_bottomClasses`
-/

noncomputable section

universe w w' u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped DirectSum

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

/-- A direct sum of finite dimension is the product of its summands. -/
theorem bijective_pi_component_of_finite {k : Type*} [Field k] {E : ℕ → Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module k (E n)] [Module.Finite k (⨁ n, E n)] :
    Function.Bijective (LinearMap.pi fun n => DirectSum.component k ℕ E n) := by
  classical
  refine ⟨fun x y h => DirectSum.ext_component k fun n => congrFun h n, fun f => ?_⟩
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := k) (M := ⨁ n, E n)
  have hz (n : ℕ) (hn : n ∉ S.biUnion DFinsupp.support) :
      DirectSum.component k ℕ E n = 0 := by
    refine LinearMap.ext_on hS fun x hx => ?_
    rw [LinearMap.zero_apply, ← DirectSum.apply_eq_component]
    exact DFinsupp.notMem_support_iff.1 fun h => hn (Finset.mem_biUnion.2 ⟨x, hx, h⟩)
  refine ⟨∑ n ∈ S.biUnion DFinsupp.support, DirectSum.lof k ℕ E n (f n), funext fun m => ?_⟩
  rw [LinearMap.pi_apply, map_sum]
  by_cases hm : m ∈ S.biUnion DFinsupp.support
  · rw [Finset.sum_eq_single m (fun n _ hn => by
      rw [DirectSum.component.of, dif_neg hn]) (fun h => absurd hm h),
      DirectSum.component.lof_self]
  · have h : f m = 0 := by
      simpa [DirectSum.component.lof_self] using
        LinearMap.congr_fun (hz m hm) (DirectSum.lof k ℕ E m (f m))
    rw [h]
    exact Finset.sum_eq_zero fun n hn => by
      rw [DirectSum.component.of, dif_neg (ne_of_mem_of_not_mem hn hm)]

/-- Inverse image along an equivalence between classes, with isomorphisms on both sides, is
bijective. -/
theorem bijective_comp_mapExactFunctor {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
    [EnoughInjectives C] {D : Type*} [Category D] [Abelian D] [HasExt.{w'} D] (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.IsEquivalence]
    {A B : C} {Z B' : D} (κ : Z ⟶ F.obj A) [IsIso κ] (θ : F.obj B ⟶ B') [IsIso θ] (n : ℕ) :
    Function.Bijective fun x : Ext.{w} A B n =>
      (Ext.mk₀ κ).comp ((x.mapExactFunctor F).comp (Ext.mk₀ θ) (add_zero n)) (zero_add n) := by
  have hκ : Function.Bijective fun y : Ext.{w'} (F.obj A) B' n =>
      (Ext.mk₀ κ).comp y (zero_add n) :=
    Function.bijective_iff_has_inverse.2 ⟨fun y => (Ext.mk₀ (inv κ)).comp y (zero_add n),
      fun y => by simp [Ext.mk₀_comp_mk₀_assoc], fun y => by simp [Ext.mk₀_comp_mk₀_assoc]⟩
  have hθ : Function.Bijective fun y : Ext.{w'} (F.obj A) (F.obj B) n =>
      y.comp (Ext.mk₀ θ) (add_zero n) :=
    Function.bijective_iff_has_inverse.2 ⟨fun y => y.comp (Ext.mk₀ (inv θ)) (add_zero n),
      fun y => by simp [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀],
      fun y => by simp [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]⟩
  exact hκ.comp (hθ.comp (Functor.mapExt_bijective_of_preservesInjectiveObjects F A B n))

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b) {b : ℕ}
  {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
  [IsIso κ]

omit [IsAlgClosed k] in
/-- **The classes of a module on a bottom window are those of its cohomology**, when this is of
finite dimension. -/
theorem bijective_windowClasses
    (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (hM : supportedModules ρ b M)
    [Module.Finite k ((totalPointPushforward (ρ.latticeAmbient b k)).obj M)] :
    Function.Bijective (windowClasses ρ θ κ M hM) := by
  have := (exact_modulePullback_graphLattice_zero ρ b).1
  have := (exact_modulePullback_graphLattice_zero ρ b).2.1
  have := (exact_modulePullback_graphLattice_zero ρ b).2.2
  have := isIso_graphLattice_zero ρ b
  have : IsIso (graphLattice ρ 0 b).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (graphLattice ρ 0 b)))
  have := isIso_unit_restrictDModulesAdjunction (graphLattice ρ 0 b)
    (Scheme.Hom.opensRange_of_isIso _)
  have : (restrictDModules (graphLattice ρ 0 b)).IsEquivalence :=
    (restrictDModulesAdjunction (graphLattice ρ 0 b)).toEquivalence.isEquivalence_functor
  have : (modulePullback (graphLattice ρ 0 b)).IsEquivalence :=
    Functor.isEquivalence_of_iso (sheafTensorTransferIso (graphLattice ρ 0 b)).symm
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient b k))
  have := Module.Finite.equiv (classesEquiv (ρ.latticeAmbient b k) M)
  have h (n : ℕ) : Function.Bijective fun x : Ext (structureModule (ρ.latticeAmbient b k)) M n =>
      (Ext.mk₀ κ).comp ((x.mapExactFunctor (modulePullback (graphLattice ρ 0 b))).comp
        (Ext.mk₀ ((θ b).hom.app ⟨M, hM⟩)) (add_zero n)) (zero_add n) :=
    bijective_comp_mapExactFunctor _ κ ((θ b).hom.app ⟨M, hM⟩) n
  exact (Function.Bijective.piMap h).comp
    (bijective_pi_component_of_finite.comp (classesEquiv (ρ.latticeAmbient b k) M).bijective)

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

/-- **The bottom classes are bijective** where the object has a supported member. -/
theorem bijective_bottomClasses (A : ρ.SatakeCategory P)
    (hA : StableSystem.start A.obj ≤ b) (hM : supportedModules ρ b (StableSystem.obj A.obj b))
    [Module.Finite k ((ρ.cohomology P γ).obj A)] :
    Function.Bijective (bottomClasses ρ θ κ γ hγ A) := by
  have hfin : Module.Finite k
      ((totalPointPushforward (ρ.latticeAmbient b k)).obj (StableSystem.obj A.obj b)) :=
    Module.Finite.equiv (LinearEquiv.ofBijective (cohomologyLevel γ A hA)
    (bijective_cohomologyLevel P ρ γ hγ A hA)).symm
  rw [← Function.Bijective.of_comp_iff _ (bijective_cohomologyLevel P ρ γ hγ A hA)]
  refine (congrArg Function.Bijective (funext fun x => ?_)).mpr (haveI := hfin; bijective_windowClasses ρ θ κ (StableSystem.obj A.obj b) hM)
  exact bottomClasses_cohomologyLevel ρ θ κ γ hγ A hA hM x

end LanglandsSatake

end
