/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.BottomBijective
import Canon.Lemmas.LanglandsSatake.Fibre.DimensionRegrading
import Canon.Lemmas.LanglandsSatake.Fibre.WeightPairDetection
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyExact

/-!
# The classes of cohomology on the levels

From the start of an object on, its cohomology is the families of classes out of the structure
module of the member on a level; the bottom classes are their images.

## Main definitions

* `LanglandsSatake.cohomologyClasses`: the classes of cohomology on a level.

## Main results

* `LanglandsSatake.bottomClasses_eq_cohomologyClasses`
* `LanglandsSatake.exists_bijective_cohomologyClasses`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
open scoped DirectSum

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

open Classical in
/-- **The classes of cohomology on a level**: zero below the start. -/
def cohomologyClasses (A : ρ.SatakeCategory P) (b : ℕ) :
    (ρ.cohomology P γ).obj A →ₗ[k]
      ∀ n, Ext (structureModule (ρ.latticeAmbient b k)) (StableSystem.obj A.obj b) n :=
  if h : StableSystem.start A.obj ≤ b then
    levelClasses (ρ.latticeAmbient b k) ∘ₗ
      (LinearEquiv.ofBijective (cohomologyLevel γ A h)
        (bijective_cohomologyLevel P ρ γ hγ A h)).symm.toLinearMap
  else 0

/-- The classes of cohomology of a class from the level. -/
theorem cohomologyClasses_cohomologyLevel (A : ρ.SatakeCategory P) {b : ℕ}
    (hA : StableSystem.start A.obj ≤ b)
    (x : (totalPointPushforward (ρ.latticeAmbient b k)).obj (StableSystem.obj A.obj b)) :
    cohomologyClasses ρ γ hγ A b (cohomologyLevel γ A hA x) =
      levelClasses (ρ.latticeAmbient b k) x := by
  rw [cohomologyClasses, dif_pos hA]
  exact congrArg (levelClasses (ρ.latticeAmbient b k))
    (LinearEquiv.ofBijective_symm_apply_apply _ _)

set_option maxHeartbeats 400000 in
-- the classes on the window are unfolded into their components
/-- **The bottom classes are images of the classes on the level.** -/
theorem bottomClasses_eq_cohomologyClasses
    (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
      (supportedModules ρ b).ι ⋙ graphLift ρ 0 b) {b : ℕ}
    {Z : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
    (κ : Z ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
    (A : ρ.SatakeCategory P) (hA : StableSystem.start A.obj ≤ b)
    (hM : supportedModules ρ b (StableSystem.obj A.obj b)) (x : (ρ.cohomology P γ).obj A) (n : ℕ) :
    haveI := (exact_modulePullback_graphLattice_zero ρ b).1
    haveI := (exact_modulePullback_graphLattice_zero ρ b).2.1
    bottomClasses ρ θ κ γ hγ A x n = (Ext.mk₀ κ).comp
      (((cohomologyClasses ρ γ hγ A b x n).mapExactFunctor
        (modulePullback (graphLattice ρ 0 b))).comp
          (Ext.mk₀ ((θ b).hom.app ⟨_, hM⟩)) (add_zero n)) (zero_add n) := by
  obtain ⟨y, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ A hA).2 x
  rw [bottomClasses_cohomologyLevel ρ θ κ γ hγ A hA hM,
    cohomologyClasses_cohomologyLevel ρ γ hγ A hA]
  rfl

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG in
/-- **The classes of cohomology on a level are bijective** from the start on. -/
theorem bijective_cohomologyClasses (A : ρ.SatakeCategory P) {b : ℕ}
    (hA : StableSystem.start A.obj ≤ b) : Function.Bijective (cohomologyClasses ρ γ hγ A b) := by
  have hb := bijective_cohomologyLevel P ρ γ hγ A hA
  have := finite_cohomology hG P ρ γ hγ A
  have : Module.Finite k
      ((totalPointPushforward (ρ.latticeAmbient b k)).obj (StableSystem.obj A.obj b)) :=
    Module.Finite.equiv (LinearEquiv.ofBijective (cohomologyLevel γ A hA) hb).symm
  have := Module.Finite.equiv (classesEquiv (ρ.latticeAmbient b k) (StableSystem.obj A.obj b))
  rw [← Function.Bijective.of_comp_iff _ hb]
  refine (congrArg Function.Bijective (funext fun x => ?_)).mpr
    ((bijective_pi_component_of_finite (k := k)).comp
      (classesEquiv (ρ.latticeAmbient b k) (StableSystem.obj A.obj b)).bijective)
  exact cohomologyClasses_cohomologyLevel ρ γ hγ A hA x

include hG in
/-- **The classes of cohomology on high levels**: bijective, of a quasi-coherent member. -/
theorem exists_bijective_cohomologyClasses (A : ρ.SatakeCategory P) :
    ∃ n₀, ∀ b, n₀ ≤ b →
      isQuasicoherentDModule (ρ.latticeAmbient b k) (StableSystem.obj A.obj b) ∧
        Function.Bijective (cohomologyClasses ρ γ hγ A b) := by
  obtain ⟨m, hm⟩ := A.property
  exact ⟨m + StableSystem.start A.obj, fun b hb =>
    ⟨(hm b (by omega)).1.1.1, bijective_cohomologyClasses ρ γ hγ hG A (by omega)⟩⟩

end LanglandsSatake

end
