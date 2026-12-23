/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ExternalPullbackNatural
import Canon.Lemmas.LanglandsSatake.Convolution.LiftLevelZero
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPullbackSystem
import Canon.Lemmas.LanglandsSatake.Fibre.ConvolutionWindows
import Canon.Lemmas.LanglandsSatake.Fibre.PairFamily
import Canon.Lemmas.LanglandsSatake.Convolution.WindowLinkMember

/-!
# The module of the family of pairs on graphs times parameters times graphs of level zero

The graphs of level zero are their lattices, so graphs and parameters times graphs of level zero
are the source of the family of pairs. Moved there, the module `K_S = L_S A ⊠ B` of pairs is the
external product of the lift of `A` in the family and the lift of level zero of `B`, when `B`
vanishes off the closure of the points of the loops of its level.

## Main definitions

* `LanglandsSatake.pairSource`: the isomorphism of the sources.

## Main results

* `LanglandsSatake.nonempty_pullback_pairFamilyModule_iso`
* `LanglandsSatake.nonempty_pullback_pairFamilyModule_windowObj_iso`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  Polynomial

namespace LanglandsSatake

attribute [local simp] prod.lift_fst prod.lift_snd prod.lift_fst_assoc prod.lift_snd_assoc

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient_baseOver

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {R : Type u} [CommRing R] [Algebra k R] (b c : ℕ)

/-- Graphs and parameters times graphs of level zero, as pairs of a graph and a lattice with a
parameter. -/
def pairSource : (graphAmbient ρ b c ⨯ baseOver k R) ⨯ graphAmbient ρ 0 b ⟶
    (graphAmbient ρ b c ⨯ ρ.latticeAmbient b k) ⨯ baseOver k R :=
  prod.lift (prod.lift (prod.fst ≫ prod.fst) (prod.snd ≫ graphLattice ρ 0 b))
    (prod.fst ≫ prod.snd)

omit [IsAlgClosed k] [CharZero k] in
/-- The sources are isomorphic. -/
theorem isIso_pairSource : IsIso (pairSource (R := R) ρ b c) := by
  have := isIso_graphLattice_zero ρ b
  refine ⟨prod.lift (prod.lift (prod.fst ≫ prod.fst) prod.snd)
    (prod.fst ≫ prod.snd ≫ inv (graphLattice ρ 0 b)), ?_, ?_⟩
  · refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) ?_ <;>
      simp [pairSource]
  · refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) ?_ <;>
      simp [pairSource]

omit [IsAlgClosed k] [CharZero k] in
/-- Followed by moving the parameter, it is the lattice of the second graph. -/
theorem pairSource_familySwap :
    pairSource (R := R) ρ b c ≫ familySwap = prod.map (𝟙 _) (graphLattice ρ 0 b) := by
  refine Limits.prod.hom_ext (Limits.prod.hom_ext ?_ ?_) ?_ <;>
    simp [pairSource, familySwap]

variable [Algebra.Smooth k R] {N : ℕ} (h f : R[X]) (hh : h.Monic) (hhN : h.natDegree = N)
  (hf : f.Monic) (hfb : f.natDegree = b) (hc : N + b = c)
  (E : TopologicalSpace.Closeds (graphAmbient ρ b c ⨯ baseOver k R).left)

/-- **The module of pairs on graphs, parameters and graphs of level zero** is the lift of `A` in
the family times the lift of level zero of `B`. -/
theorem nonempty_pullback_pairFamilyModule_iso
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hB : IsZeroOn B ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    haveI := smooth_graphAmbient ρ 0 b
    haveI : Smooth ((graphAmbient ρ b c ⨯ baseOver k R) ⨯ ρ.latticeAmbient b k).hom :=
      smooth_prod_hom (smooth_graphAmbient_baseOver ρ b c) inferInstance
    Nonempty ((modulePullback (pairSource ρ b c)).obj
        (((pairFamilyModule ρ h f hh hhN hf hfb hc E
          (externalProduct (graphAmbient ρ b c ⨯ baseOver k R) (ρ.latticeAmbient b k))).obj A).obj
            B) ≅
      ((externalProduct (graphAmbient ρ b c ⨯ baseOver k R) (graphAmbient ρ 0 b)).obj
        ((familyLift ρ h f hh hhN hf hfb hc E).obj A)).obj ((graphLift ρ 0 b).obj B)) := by
  have := smooth_graphAmbient ρ 0 b
  have := smooth_prod_hom (smooth_graphAmbient_baseOver (R := R) ρ b c)
    (inferInstance : Smooth (ρ.latticeAmbient b k).hom)
  have := smooth_prod_hom (smooth_graphAmbient_baseOver (R := R) ρ b c)
    (inferInstance : Smooth (graphAmbient ρ 0 b).hom)
  have : Smooth ((graphAmbient ρ b c ⨯ ρ.latticeAmbient b k) ⨯ baseOver k R).hom :=
    smooth_prod_hom (smooth_prod_hom (smooth_graphAmbient ρ b c) inferInstance)
      (parameterVariety k R).property.1
  obtain ⟨t⟩ := nonempty_externalProduct_prodMap_iso (𝟙 (graphAmbient ρ b c ⨯ baseOver k R))
    (graphLattice ρ 0 b)
  let P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :=
    fun M => IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩
  obtain ⟨e⟩ := nonempty_graphLift_zero_iso ρ b P fun _ h => h
  let L := (familyLift ρ h f hh hhN hf hfb hc E).obj A
  let K := ((externalProduct (graphAmbient ρ b c ⨯ baseOver k R) (ρ.latticeAmbient b k)).obj L).obj B
  let i₁ : (modulePullback (pairSource ρ b c)).obj ((modulePullback familySwap).obj K) ≅
      (modulePullback (prod.map (𝟙 _) (graphLattice ρ 0 b))).obj K :=
    (transferPullbackCompIso (pairSource ρ b c) familySwap ≪≫
      transferPullbackCongr (pairSource_familySwap ρ b c)).app K
  let i₂ : (modulePullback (prod.map (𝟙 _) (graphLattice ρ 0 b))).obj K ≅
      ((externalProduct (graphAmbient ρ b c ⨯ baseOver k R) (graphAmbient ρ 0 b)).obj
        ((modulePullback (𝟙 _)).obj L)).obj ((modulePullback (graphLattice ρ 0 b)).obj B) :=
    t.app (L, B)
  let i₃ : (modulePullback (𝟙 (graphAmbient ρ b c ⨯ baseOver k R))).obj L ≅ L :=
    (sheafTensorTransferIdIso (graphAmbient ρ b c ⨯ baseOver k R)).app L
  let i₄ : (graphLift ρ 0 b).obj B ≅ (modulePullback (graphLattice ρ 0 b)).obj B := e.app ⟨B, hB⟩
  exact ⟨i₁ ≪≫ i₂ ≪≫ ((externalProduct (graphAmbient ρ b c ⨯ baseOver k R)
      (graphAmbient ρ 0 b)).mapIso i₃).app _ ≪≫
    ((externalProduct (graphAmbient ρ b c ⨯ baseOver k R) (graphAmbient ρ 0 b)).obj L).mapIso
      i₄.symm⟩

variable {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X)

/-- **The same for the member of an object of the Satake category**: the second factor is its
module on the window of level zero. -/
theorem nonempty_pullback_pairFamilyModule_windowObj_iso
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k)))
    (B : ρ.SatakeCategory P) (hB : ρ.IsSatakeModule P b (StableSystem.obj B.obj b)) :
    haveI := smooth_graphAmbient ρ 0 b
    haveI : Smooth ((graphAmbient ρ b c ⨯ baseOver k R) ⨯ ρ.latticeAmbient b k).hom :=
      smooth_prod_hom (smooth_graphAmbient_baseOver ρ b c) inferInstance
    Nonempty ((modulePullback (pairSource ρ b c)).obj
        (((pairFamilyModule ρ h f hh hhN hf hfb hc E
          (externalProduct (graphAmbient ρ b c ⨯ baseOver k R) (ρ.latticeAmbient b k))).obj A).obj
            (StableSystem.obj B.obj b)) ≅
      ((externalProduct (graphAmbient ρ b c ⨯ baseOver k R) (graphAmbient ρ 0 b)).obj
        ((familyLift ρ h f hh hhN hf hfb hc E).obj A)).obj (windowObj ρ P B 0 b)) :=
  nonempty_pullback_pairFamilyModule_iso ρ b c h f hh hhN hf hfb hc E A
    (vanishesOffLevel_self ρ P hB).isZeroOn_compl

end LanglandsSatake

end
