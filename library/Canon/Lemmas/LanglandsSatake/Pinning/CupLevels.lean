/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Pinning.CupComponent
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyLevel
import Canon.Lemmas.LanglandsSatake.Semisimple.GysinWeight
import Canon.Lemmas.LanglandsStatement.Satake.ClassCupMap
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts

/-!
# Cup product at one level

For fundamental classes a class of weight `l` at one level that cup product does not kill gives
one of weight `l` in the cohomology on the Satake category that cup product does not kill.

## Main results

* `LanglandsSatake.exists_mem_closureWeightPart_cup_ne_zero`: from a level to the category.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation StableSystemCat

namespace LanglandsSatake

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

section Abstract

variable {R : Type u} [CommRing R]

universe v v' w' u'

/-- The transition keeps natural submodules that the map to the next level carries into one
another. -/
theorem transition_mem_of_map_le {S₀ : Type w'} [CommRing S₀] {C : ℕ → Type u'}
    [∀ n, Category.{v} (C n)] [∀ n, Preadditive (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
    [∀ n, (F n).Additive] {D : Type*} [Category.{v'} D] [∀ n, Linear S₀ (C n)]
    [∀ n, (F n).Linear S₀] (G : D ⥤ StableSystemCat S₀ F) {T : ∀ n, C n ⥤ ModuleCat.{u} R}
    (τ : ∀ n, T n ⟶ F n ⋙ T (n + 1)) (A : D) (W : ∀ n (M : C n), Submodule R ((T n).obj M))
    (hmap : ∀ n {M M' : C n} (f : M ⟶ M') {x : (T n).obj M}, x ∈ W n M →
      ((T n).map f).hom x ∈ W n M')
    {n : ℕ} (h : StableSystem.start (G.obj A) ≤ n)
    (hτ : (W n (StableSystem.obj (G.obj A) n)).map
        ((τ n).app (StableSystem.obj (G.obj A) n)).hom ≤
      W (n + 1) ((F n).obj (StableSystem.obj (G.obj A) n)))
    {y : (T n).obj (StableSystem.obj (G.obj A) n)} (hy : y ∈ W n (StableSystem.obj (G.obj A) n)) :
    (transition T τ (G.obj A) n h).hom y ∈ W (n + 1) (StableSystem.obj (G.obj A) (n + 1)) :=
  hmap (n + 1) _ (hτ ⟨y, hy, rfl⟩)

/-- A natural map not killing an element in given submodules at a level after the start does not
kill all germs in them, if the transitions are invertible and preserve the submodules. -/
theorem exists_mem_germsInPrecomp_ne_zero {S₀ : Type w'} [CommRing S₀] {C : ℕ → Type u'}
    [∀ n, Category.{v} (C n)] [∀ n, Preadditive (C n)] [∀ n, Linear S₀ (C n)]
    {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive] [∀ n, (F n).Linear S₀] {D : Type*}
    [Category.{v'} D] (G : D ⥤ StableSystemCat S₀ F) {T : ∀ n, C n ⥤ ModuleCat.{u} R}
    {τ : ∀ n, T n ⟶ F n ⋙ T (n + 1)} [∀ n, IsIso (τ n)] (η : ∀ n, T n ⟶ T n)
    (hη : ∀ n, η n ≫ τ n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1))) (A : D)
    (S : ∀ n, Submodule R ((T n).obj (StableSystem.obj (G.obj A) n))) {N : ℕ}
    (hN : StableSystem.start (G.obj A) ≤ N)
    (hS : ∀ n (hn : N ≤ n), ∀ y ∈ S n,
      (transition T τ (G.obj A) n (hN.trans hn)).hom y ∈ S (n + 1))
    {v : (T N).obj (StableSystem.obj (G.obj A) N)} (hv : v ∈ S N)
    (hηv : ((η N).app _).hom v ≠ 0) :
    ∃ x ∈ germsInPrecomp (R := S₀) T τ G A S,
      ((Functor.whiskerLeft G (descendMap (R := S₀) η hη)).app A).hom x ≠ 0 := by
  refine ⟨levelPrecomp T τ G A hN v, mk_mem_germsIn_iff.2 ⟨N, fun n hn => ?_⟩, fun h0 => hηv ?_⟩
  · change spread T τ (G.obj A) N v n ∈ S n
    induction n, hn using Nat.le_induction with
    | base => exact (spread_self T τ (G.obj A) N v).symm ▸ hv
    | succ n hn ih =>
      rw [spread_succ T τ (G.obj A) v hn (hN.trans hn)]
      exact hS n hn _ ih
  · refine (bijective_levelPrecomp T τ G A hN).1 (Eq.trans ?_ (map_zero _).symm)
    refine Eq.trans ?_ h0
    exact (descendMap_spreadGerm (R := S₀) η hη (G.obj A) hN v).symm

/-- That a map does not kill all of a submodule passes to equal functors, submodules and maps. -/
theorem exists_mem_ne_zero_of_heq {D : Type*} [Category D] {Φ Φ' : D ⥤ ModuleCat.{u} R} {A : D}
    {T' : Submodule R (Φ'.obj A)} {η' : Φ' ⟶ Φ'} (h : ∃ x ∈ T', (η'.app A).hom x ≠ 0)
    {T : Submodule R (Φ.obj A)} {η : Φ ⟶ Φ} (hΦ : Φ = Φ') (hT : HEq T T') (hη : HEq η η') :
    ∃ x ∈ T, (η.app A).hom x ≠ 0 := by
  subst hΦ
  cases hT
  cases hη
  exact h

end Abstract

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n)) {a : ℕ}
  {c : ∀ n, Ext (structureModule (ρ.latticeAmbient n k)) (structureModule (ρ.latticeAmbient n k)) a}

include hG hγ in
/-- **A class of weight `l` at a level that cup product does not kill gives one in the cohomology
on the Satake category.** -/
theorem exists_mem_closureWeightPart_cup_ne_zero (hc : ρ.CommutesWithCup γ c)
    (A : ρ.SatakeCategory P) (l : X →+ ℤ) {N : ℕ}
    (hN : StableSystem.start ((ρ.IsSatakeSystem P).ι.obj A) ≤ N)
    (hsat : ∀ n, N ≤ n →
      ρ.IsSatakeModule P n (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n))
    {v : (totalPointPushforward (ρ.latticeAmbient N k)).obj
      (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N)}
    (hv : v ∈ ρ.closureWeightsTotal P N l (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) N))
    (hcv : ((pointPushforwardCup (ρ.latticeAmbient N k) (c N)).app _).hom v ≠ 0) :
    ∃ x ∈ ρ.closureWeightPart P γ A l, ((ρ.classCupMap P hc).app A).hom x ≠ 0 := by
  have := isIso_levelTransition ρ γ hγ
  exact exists_mem_ne_zero_of_heq (exists_mem_germsInPrecomp_ne_zero
    (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (ρ.IsSatakeSystem P).ι (τ := ρ.levelTransition γ)
    (fun n => pointPushforwardCup (ρ.latticeAmbient n k) (c n)) hc A
    (fun n => ρ.closureWeightsTotal P n l (StableSystem.obj ((ρ.IsSatakeSystem P).ι.obj A) n))
    hN (fun n hn y hy => transition_mem_of_map_le (R := k) (S₀ := k)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k)) (ρ.IsSatakeSystem P).ι
      (T := fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ) A
      (fun n M => ρ.closureWeightsTotal P n l M)
      (fun n _ _ f _ hx => map_mem_closureWeightsTotal ρ P n l f hx) (hN.trans hn)
      (map_closureWeightsTotal_levelTransition ρ P hG (hγ n) (hsat n hn)
        (IsSatakeModule.of_iso (StableSystem.iso ((ρ.IsSatakeSystem P).ι.obj A) n (hN.trans hn)).symm
          (hsat (n + 1) (by omega))) l).le hy) hv hcv)
    (T := ρ.closureWeightPart P γ A l) (η := ρ.classCupMap P hc) rfl HEq.rfl HEq.rfl

end LanglandsSatake

end
