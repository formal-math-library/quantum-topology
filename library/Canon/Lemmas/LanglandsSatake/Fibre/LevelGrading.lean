/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyLevel
import Canon.Lemmas.LanglandsSatake.Semisimple.GermDecomposition

/-!
# The grading of cohomology at a level

The germ of a class of degree `e` at a level has degree `e` in cohomology.

## Main results

* `LanglandsSatake.cohomologyLevel_mem_cohomologyGrading`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.StableSystemCat
  AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

/-- That a map lands in a part passes to equal functors, gradings and maps. -/
theorem mem_part_of_heq {k : Type u} [CommRing k] {D : Type*} [Category D] {ι : Type*}
    {Φ Φ' : D ⥤ ModuleCat.{u} k} {gr' : Φ'.Grading ι} {A : D} {M : Type*} [AddCommGroup M]
    [Module k M] {f' : M →ₗ[k] Φ'.obj A} {i : ι} {x : M} (h : f' x ∈ gr'.part A i)
    {gr : Φ.Grading ι} {f : M →ₗ[k] Φ.obj A} (hΦ : Φ = Φ') (hgr : HEq gr gr') (hf : HEq f f') :
    f x ∈ gr.part A i := by
  subst hΦ
  cases hgr
  cases hf
  exact h

section Precomp

universe t w v u' u'' v'

variable {R : Type w} [CommRing R] {C : ℕ → Type u'} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {D : Type u''} [Category.{v'} D]
  {k : Type t} [CommRing k] (H : ∀ n, C n ⥤ ModuleCat.{t} k)
  (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)) (G : D ⥤ StableSystemCat R F) (A : D)

/-- The germ of an element of a graded piece at a level lies in the graded piece of the colimit. -/
theorem levelPrecomp_mem_gradingPart {N : ℕ} (hN : StableSystem.start (G.obj A) ≤ N) {ι : Type*}
    (g : ∀ n, (H n).Grading ι)
    (hg : ∀ n (Z : C n) (i : ι) (x : (H n).obj Z),
      x ∈ (g n).part Z i → ((τ n).app Z).hom x ∈ (g (n + 1)).part ((F n).obj Z) i)
    {i : ι} {z : (H N).obj (StableSystem.obj (G.obj A) N)}
    (hz : z ∈ (g N).part (StableSystem.obj (G.obj A) N) i) :
    levelPrecomp (R := R) H τ G A hN z ∈
      ((descendGrading (R := R) H τ g hg).precomp G).part A i :=
  spreadGerm_mem_germsIn hN
    (fun n _ _ y hy => (g (n + 1)).map_mem _ (hg n _ i y hy)) hz

end Precomp

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

/-- A class of degree `e` from a level is of degree `e`. -/
theorem cohomologyLevel_mem_cohomologyGrading (A : ρ.SatakeCategory P) {N : ℕ}
    (hN : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ N) (e : ℤ) {z}
    (hz : z ∈ (totalPointPushforwardGrading (ρ.latticeAmbient N k)).part
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N) e) :
    cohomologyLevel γ A hN z ∈ (ρ.cohomologyGrading P γ).part A e :=
  mem_part_of_heq (levelPrecomp_mem_gradingPart (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
    (ρ.IsSatakeSystem P).ι A hN (fun n => totalPointPushforwardGrading (ρ.latticeAmbient n k))
    (fun n M i x hx => ρ.levelTransition_mem_part γ n M i x hx) hz)
    (gr := ρ.cohomologyGrading P γ) (f := cohomologyLevel γ A hN) (cohomology_eq_comp P ρ γ) HEq.rfl
    (cohomologyLevel_heq P ρ γ A hN)

end LanglandsSatake

end
