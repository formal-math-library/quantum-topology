/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.BottomBijective
import Canon.Lemmas.LanglandsSatake.Fibre.SwapUnits
import Canon.Lemmas.LanglandsSatake.Fibre.WeightPairDetection

/-!
# Restrictions to closed subsets of the classes of a level

A class of one degree of the pushforward to the point restricts to zero on a closed subset when
its classes out of the functions, followed by those out of the restriction to the subset, vanish.
So a class of cohomology at a level restricts to zero there when its classes on the bottom window
of that level, followed by the inverse images of those, vanish.

## Main results

* `LanglandsSatake.deRhamRestriction_eq_zero_of_levelClasses`
* `LanglandsSatake.deRhamRestriction_eq_zero_of_bottomClasses`
-/

noncomputable section

universe u w w'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped DirectSum

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [IsProper X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Z : Set X.left}
  (hZ : IsClosed Z)

/-- **A class restricts to zero where its classes out of the functions do.** -/
theorem deRhamRestriction_eq_zero_of_levelClasses {e : ℤ} (v : (pointPushforward X e).obj M)
    (hv : ∀ (n : ℕ) (m : { m : ℕ // (m : ℤ) = (n : ℤ) + e }) (i : ℕ) (hmi : m.1 + i = 2 * n)
      (ψ : Ext ((extendByZero hZ.isLocallyClosed).obj M) (structureModuleOfDim X n) i),
      (levelClasses (k := k) X
          (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e v) m.1).comp
        ((Ext.mk₀ (restrictToClosed M hZ)).comp ψ (zero_add i)) hmi = 0) :
    ((deRhamRestriction X hZ e).app M).hom v = 0 := by
  refine funext fun n => Subtype.ext (ofExt_eq_zero_of_forall _ (v n) fun m i hmi ψ => ?_)
  have h := (sectionsSupportedInι_comp_classesEquiv X
    (DirectSum.lof k ℤ (fun e => ((pointPushforward X e).obj M : Type u)) e v) n e m).trans
      (componentPart_lof X n e m v)
  rw [← h, Ext.comp_assoc _ _ _ (zero_add m.1) hmi (by omega)]
  exact (congrArg (fun y => (Ext.mk₀ _).comp y (zero_add _)) (hv n m i hmi ψ)).trans
    (Ext.comp_zero _ _ _ _ _)

end LanglandsSatake

namespace LanglandsSatake

/-- A composite vanishes when, after an exact equivalence and between isomorphisms, its image
does. -/
theorem comp_eq_zero_of_mapExactFunctor {C : Type*} [Category C] [Abelian C] [HasExt.{w} C]
    [EnoughInjectives C] {D : Type*} [Category D] [Abelian D] [HasExt.{w'} D] (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.IsEquivalence]
    {A B T : C} {Z B' : D} (κ : Z ⟶ F.obj A) [IsIso κ] (θ : F.obj B ≅ B') {m i r : ℕ}
    (hr : m + i = r) {x : Ext.{w} A B m} {t : Ext.{w} B T i}
    (h : ((Ext.mk₀ κ).comp ((x.mapExactFunctor F).comp (Ext.mk₀ θ.hom) (add_zero m))
      (zero_add m)).comp ((Ext.mk₀ θ.inv).comp (t.mapExactFunctor F) (zero_add i)) hr = 0) :
    x.comp t hr = 0 := by
  refine (bijective_comp_mapExactFunctor F κ (𝟙 _) r).1 ?_
  refine Eq.trans ?_ (h.trans (Eq.symm ?_))
  · simp only [Ext.mapExactFunctor_comp, Ext.comp_mk₀_id]
    rw [Ext.comp_assoc _ _ _ (zero_add m) hr (by omega), Ext.comp_assoc _ _ _ (add_zero m)
      (zero_add i) (by omega), ← Ext.comp_assoc (Ext.mk₀ θ.hom) _ _ (add_zero 0) (zero_add i)
      (by omega), Ext.mk₀_comp_mk₀, θ.hom_inv_id, Ext.mk₀_id_comp]
  · simp

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
    (supportedModules ρ b).ι ⋙ graphLift ρ 0 b) {L : ℕ}
  {Y : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 L))}
  (κ : Y ⟶ (modulePullback (graphLattice ρ 0 L)).obj (structureModule (ρ.latticeAmbient L k)))
  [IsIso κ] (A : ρ.SatakeCategory P)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
-- the two types of germs are compared by unfolding
/-- **A class of cohomology restricts to zero at a level where its classes on the bottom window,
followed by the inverse images of those out of the restriction, vanish.** -/
theorem deRhamRestriction_eq_zero_of_bottomClasses
    (hA : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ L)
    (hM : supportedModules ρ L (StableSystem.obj A.obj L)) {e : ℤ}
    (v : (pointPushforward (ρ.latticeAmbient L k) e).obj
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) L))
    {x : (ρ.cohomology P γ).obj A}
    (hx : cohomologyLevel γ A hA (DirectSum.lof k ℤ (fun e =>
      ((pointPushforward (ρ.latticeAmbient L k) e).obj
        (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) L) : Type u)) e v) = x)
    {Z : Set (ρ.latticeAmbient L k).left} (hZ : IsClosed Z)
    (hv : haveI := (exact_modulePullback_graphLattice_zero ρ L).1
      haveI := (exact_modulePullback_graphLattice_zero ρ L).2.1
      ∀ (n m i : ℕ) (hmi : m + i = 2 * n)
        (ψ : Ext ((extendByZero hZ.isLocallyClosed).obj (StableSystem.obj A.obj L))
          (structureModuleOfDim (ρ.latticeAmbient L k) n) i),
        (bottomClasses ρ θ κ γ hγ A x m).comp
          ((Ext.mk₀ ((θ L).inv.app ⟨_, hM⟩)).comp
            (((Ext.mk₀ (restrictToClosed (StableSystem.obj A.obj L) hZ)).comp ψ
              (zero_add i)).mapExactFunctor (modulePullback (graphLattice ρ 0 L))) (zero_add i))
          hmi = 0) :
    ((deRhamRestriction (ρ.latticeAmbient L k) hZ e).app
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) L)).hom v = 0 := by
  refine deRhamRestriction_eq_zero_of_levelClasses _ hZ v fun n m i hmi ψ => ?_
  have := (exact_modulePullback_graphLattice_zero ρ L).1
  have := (exact_modulePullback_graphLattice_zero ρ L).2.1
  have := (exact_modulePullback_graphLattice_zero ρ L).2.2
  have := isIso_graphLattice_zero ρ L
  have : IsIso (graphLattice ρ 0 L).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (graphLattice ρ 0 L)))
  have := isEquivalence_modulePullback_of_isIso (graphLattice ρ 0 L)
  have := SheafOfModules.isGrothendieckAbelian
    (differentialOperatorSheaf (ρ.latticeAmbient L k))
  have hw : bottomClasses ρ θ κ γ hγ A x = windowClasses ρ θ κ (StableSystem.obj A.obj L) hM
      (DirectSum.lof k ℤ (fun e => ((pointPushforward (ρ.latticeAmbient L k) e).obj
        (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) L) : Type u)) e v) :=
    (congrArg (bottomClasses ρ θ κ γ hγ A) hx).symm.trans
      (bottomClasses_cohomologyLevel ρ θ κ γ hγ A hA hM _)
  have h0 := hv n m.1 i hmi ψ
  rw [hw] at h0
  exact comp_eq_zero_of_mapExactFunctor (modulePullback (graphLattice ρ 0 L)) κ
    (B := StableSystem.obj A.obj L)
    (B' := (graphLift ρ 0 L).obj (StableSystem.obj A.obj L))
    ((θ L).app ⟨StableSystem.obj A.obj L, hM⟩) hmi
    (x := levelClasses (k := k) (ρ.latticeAmbient L k)
      (DirectSum.lof k ℤ (fun e => ((pointPushforward (ρ.latticeAmbient L k) e).obj
        (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) L) : Type u)) e v) m.1)
    (t := (Ext.mk₀ (restrictToClosed (StableSystem.obj A.obj L) hZ)).comp ψ (zero_add i)) h0

end LanglandsSatake

end
