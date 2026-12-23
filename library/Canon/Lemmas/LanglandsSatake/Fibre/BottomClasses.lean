/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsSatake.CodimensionClasses
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLevelZero
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLinear
import Canon.Lemmas.LanglandsSatake.Fibre.DimensionRegrading
import Canon.Lemmas.LanglandsSatake.Fibre.PairingLinear
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyLevel

/-!
# The classes of cohomology on the bottom windows

The cohomology of an object of the Satake category is, at every level `b` from its start on, the
sum of the classes out of the structure module of the ambient variety, and the lattice of a graph
identifies this variety with the graphs from level `0` to level `b` and the inverse image of the
member with its lift.  This gives for every such `b` a linear map from cohomology to the families
of classes of the lift, natural in maps from some level on.

## Main definitions

* `LanglandsSatake.windowClasses`: the classes of a module on a bottom window.
* `LanglandsSatake.bottomClasses`: those of an object of the Satake category.

## Main results

* `LanglandsSatake.bottomClasses_cohomologyLevel`: their value on classes from a level.
* `LanglandsSatake.exists_bottomClasses_natural`: naturality.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped DirectSum

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The modules on a level that vanish off the closure of the points of the loops of that level. -/
def supportedModules (b : ℕ) :
    ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :=
  fun M => IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
    isClosed_closure.isOpen_compl⟩

/-- A Satake module is supported in the loops of its level. -/
theorem supportedModules_of_isSatakeModule {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X} {b : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : ρ.IsSatakeModule P b M) : supportedModules ρ b M := by
  obtain ⟨S, hS⟩ := hM.2.1
  refine hS _ (disjoint_compl_left.mono_right (Set.iUnion₂_subset fun l _ => ?_))
  exact closure_mono (Set.image_mono fun _ hg => hg.1)

variable (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b) {b : ℕ}
  {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))

omit [IsAlgClosed k] in
/-- Inverse image along the lattice of a graph of level zero is exact and linear. -/
theorem exact_modulePullback_graphLattice_zero (b : ℕ) :
    PreservesFiniteLimits (modulePullback (graphLattice ρ 0 b)) ∧
      PreservesFiniteColimits (modulePullback (graphLattice ρ 0 b)) ∧
        (modulePullback (graphLattice ρ 0 b)).Linear k := by
  have := isIso_graphLattice_zero ρ b
  have : IsIso (graphLattice ρ 0 b).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (graphLattice ρ 0 b)))
  exact ⟨preservesFiniteLimits_transferPullback _, preservesFiniteColimits_transferPullback _,
    linear_transferPullback _⟩

/-- **The classes of a module on a bottom window**, out of `Z` by the map `κ`. -/
def windowClasses (M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (hM : supportedModules ρ b M) :
    (totalPointPushforward (ρ.latticeAmbient b k)).obj M →ₗ[k]
      ∀ n, Ext Z ((graphLift ρ 0 b).obj M) n :=
  haveI := (exact_modulePullback_graphLattice_zero ρ b).1
  haveI := (exact_modulePullback_graphLattice_zero ρ b).2.1
  haveI := (exact_modulePullback_graphLattice_zero ρ b).2.2
  LinearMap.pi fun n =>
    ((Ext.mk₀ κ).precompOfLinear k _ (zero_add n)) ∘ₗ
      ((Ext.mk₀ ((θ b).hom.app ⟨M, hM⟩)).postcompOfLinear k _ (add_zero n)) ∘ₗ
        (modulePullback (graphLattice ρ 0 b)).mapExtLinearMap k _ _ n ∘ₗ
          DirectSum.component k ℕ (fun p => Ext (structureModule (ρ.latticeAmbient b k)) M p) n ∘ₗ
            (classesEquiv (ρ.latticeAmbient b k) M).toLinearMap

omit [IsAlgClosed k] in
/-- The classes on a bottom window are natural. -/
theorem windowClasses_map
    {M N : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : supportedModules ρ b M) (hN : supportedModules ρ b N) (f : M ⟶ N)
    (x : (totalPointPushforward (ρ.latticeAmbient b k)).obj M) :
    windowClasses ρ θ κ N hN (((totalPointPushforward (ρ.latticeAmbient b k)).map f).hom x) =
      gradedPost (windowClasses ρ θ κ M hM x) ((graphLift ρ 0 b).map f) := by
  have := (exact_modulePullback_graphLattice_zero ρ b).1
  have := (exact_modulePullback_graphLattice_zero ρ b).2.1
  funext n
  have hθ : (modulePullback (graphLattice ρ 0 b)).map f ≫ (θ b).hom.app ⟨N, hN⟩ =
      (θ b).hom.app ⟨M, hM⟩ ≫ (graphLift ρ 0 b).map f :=
    (θ b).hom.naturality (X := ⟨M, hM⟩) (Y := ⟨N, hN⟩) (ObjectProperty.homMk f)
  simp only [windowClasses, LinearMap.pi_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, Functor.mapExtLinearMap_apply, classesEquiv_map, gradedPost]
  rw [← DirectSum.apply_eq_component, ← DirectSum.apply_eq_component, DirectSum.lmap_apply]
  change (Ext.mk₀ κ).comp (((((classesEquiv _ M x) n).comp (Ext.mk₀ f) (add_zero n)).mapExactFunctor
      (modulePullback (graphLattice ρ 0 b))).comp (Ext.mk₀ ((θ b).hom.app ⟨N, hN⟩)) (add_zero n))
      (zero_add n) =
    ((Ext.mk₀ κ).comp ((((classesEquiv _ M x) n).mapExactFunctor
      (modulePullback (graphLattice ρ 0 b))).comp (Ext.mk₀ ((θ b).hom.app ⟨M, hM⟩)) (add_zero n))
      (zero_add n)).comp (Ext.mk₀ ((graphLift ρ 0 b).map f)) (add_zero n)
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hθ]

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

open Classical in
/-- **The classes of cohomology on the bottom windows**: zero below the start. -/
def bottomClasses (A : ρ.SatakeCategory P) :
    (ρ.cohomology P γ).obj A →ₗ[k] ∀ n, Ext Z ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b)) n :=
  if h : StableSystem.start A.obj ≤ b ∧ supportedModules ρ b (StableSystem.obj A.obj b) then
    windowClasses ρ θ κ _ h.2 ∘ₗ
      (LinearEquiv.ofBijective (cohomologyLevel γ A h.1)
        (bijective_cohomologyLevel P ρ γ hγ A h.1)).symm.toLinearMap
  else 0

/-- The bottom classes of a class from the level. -/
theorem bottomClasses_cohomologyLevel (A : ρ.SatakeCategory P)
    (hA : StableSystem.start A.obj ≤ b) (hM : supportedModules ρ b (StableSystem.obj A.obj b))
    (x : (totalPointPushforward (ρ.latticeAmbient b k)).obj (StableSystem.obj A.obj b)) :
    bottomClasses ρ θ κ γ hγ A (cohomologyLevel γ A hA x) = windowClasses ρ θ κ _ hM x := by
  rw [bottomClasses, dif_pos ⟨hA, hM⟩]
  exact congrArg (windowClasses ρ θ κ _ hM) (LinearEquiv.ofBijective_symm_apply_apply _ _)

/-- **The bottom classes are natural from some level on**, for any representative of a map. -/
theorem exists_bottomClasses_natural {A B : ρ.SatakeCategory P} (i : A ⟶ B)
    (f : StableSystem.compatibleFamilies k A.obj B.obj) (hf : StableSystemCat.germ f = i.hom) :
    ∃ n, ∀ b, n ≤ b → ∀ {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
      (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
      (x : (ρ.cohomology P γ).obj A),
      gradedPost (bottomClasses ρ θ κ γ hγ A x) ((graphLift ρ 0 b).map (f.1 b)) =
        bottomClasses ρ θ κ γ hγ B (((ρ.cohomology P γ).map i).hom x) := by
  obtain ⟨m, hm⟩ := f.2
  obtain ⟨a, ha⟩ := A.property
  obtain ⟨c, hc⟩ := B.property
  refine ⟨m + a + c + StableSystem.start A.obj + StableSystem.start B.obj, fun b hb Z κ x => ?_⟩
  have hA : StableSystem.start A.obj ≤ b := by omega
  have hB : StableSystem.start B.obj ≤ b := by omega
  obtain ⟨x, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A hA).2 x
  have hMA := supportedModules_of_isSatakeModule ρ (ha b (by omega))
  have hMB := supportedModules_of_isSatakeModule ρ (hc b (by omega))
  exact (congrArg (gradedPost · ((graphLift ρ 0 b).map (f.1 b)))
    (bottomClasses_cohomologyLevel ρ θ κ γ hγ A hA hMA x)).trans
      ((windowClasses_map ρ θ κ hMA hMB (f.1 b) x).symm.trans
        ((bottomClasses_cohomologyLevel ρ θ κ γ hγ B hB hMB _).symm.trans
          (congrArg (bottomClasses ρ θ κ γ hγ B)
            (cohomology_map_cohomologyLevel P ρ γ i f hf (fun r hr => hm r (by omega))
              hA hB x).symm)))

end LanglandsSatake

end
