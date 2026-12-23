/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ConvolutionMembers
import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.LanglandsSatake.Fibre.CutFactorClass
import Canon.Lemmas.LanglandsSatake.Fibre.ProductFactorFibre
import Canon.Lemmas.LanglandsSatake.Fibre.SliceExchange
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSquares
import Canon.Lemmas.LanglandsSatake.Fibre.FactorRestriction

/-!
# The exchange of the slices at the origin on windows

Let a map of families commute with retractions onto the fibres at a slice.  A family of classes by
codimension that moves injectively restricts through the cut of its source followed by one
endomorphism of the module of the fibre, and the exchange of the slice images carries the class of
the one source to that of the other.  On windows the multiplication of the family is such a map
over the composition of graphs, and the universality of the pairing gives the endomorphism.

## Main results

* `LanglandsSatake.exists_exchange_endomorphism_of_slices`
* `LanglandsSatake.surjective_mapExactFunctor_graphComp`
* `LanglandsSatake.exists_originExchange`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement HopfAlgebra ClassicalLanglands.ProperComparison CategoryTheory.Abelian
open AlgebraicGeometry (JetAlgebra)

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt SheafOfModules.isGrothendieckAbelian
  HasFiniteBiproducts.of_hasFiniteProducts

section Slices

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] (S S₀ T T₀ : SmoothVariety k)
  {S' S₀' T' T₀' : Over (Spec (CommRingCat.of k))} (hS : S.obj = S') (hS₀ : S₀.obj = S₀')
  (hT : T.obj = T') (hT₀ : T₀.obj = T₀')
  [Smooth S'.hom] [Smooth S₀'.hom] [Smooth T'.hom] [Smooth T₀'.hom]
  (f : S' ⟶ T') (f₀ : S₀' ⟶ T₀') (ι : S₀' ⟶ S') [Smooth f.left] [IsClosedImmersion ι.left]
  [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]
  [PreservesFiniteLimits (modulePullback f₀)] [PreservesFiniteColimits (modulePullback f₀)]
  -- the retractions
  {p : T' ⟶ T₀'} {p' : S' ⟶ S₀'} (h : f ≫ p = p' ≫ f₀)
  {s : Γ(T'.left, ⊤)} {s' : Γ(S'.left, ⊤)} (hs : f.left.appTop s = s')
  [(sliceImage p s).Additive] [(sliceImage p s).Linear k]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]
  [(sliceImage p' s').Additive] [(sliceImage p' s').Linear k]
  [PreservesFiniteLimits (sliceImage p' s')] [PreservesFiniteColimits (sliceImage p' s')]
  (hpush : ∀ M, IsHolonomicDModule M →
    Nonempty ((sliceImage p' s').obj M ≅ (pushforwardDModule ι).obj M))
  (δ : ℕ) (hparts : ∀ n, ι.left ⁻¹ᵁ codimensionLocus f δ n = codimensionLocus f₀ δ n)
  {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀')} (hK₀ : IsHolonomicDModule K₀)
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀')}
  {ψ : ∀ n, Ext.{u} ((modulePullback f₀).obj N) K₀ n}
  (hψ : ∀ φ ∈ codimensionClasses f₀ δ N K₀,
    ∃ g : N ⟶ N, gradedPre ((modulePullback f₀).map g) ψ = φ)
  (hsurj : ∀ n, Function.Surjective fun φ : Ext.{u} ((modulePullback f₀).obj N) K₀ n =>
    φ.mapExactFunctor (sliceImage p' s'))
  {L : SheafOfModules.{u} (differentialOperatorSheaf T')} [Mono ((localisationUnit s).app L)]
  (θ₁ : (cutTarget s).obj L ≅ (sliceImage p s).obj N)
  (hcut : ∀ n, Function.Bijective fun x : Ext.{u} (structureModule T') L n =>
    x.comp (cut s L) rfl)
  {K : SheafOfModules.{u} (differentialOperatorSheaf S')}
  {Ψ : ∀ n, Ext.{u} ((modulePullback f).obj L) K n} (hΨ : Ψ ∈ codimensionClasses f δ L K)
  (hmoved : Function.Injective fun x : ∀ n, Ext.{u} (structureModule T') L n =>
    gradedComp (gradedMap (modulePullback f) x) Ψ)
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf T₀')}
  (a₁ : structureModule T' ⟶ (modulePullback p).obj O₀) [IsIso a₁]
  (hγ : ∀ n, Function.Bijective (gysinClass (sliceImage p s)
    ((Ext.mk₀ a₁).comp (cut s _) (zero_add 1)) (N := N) (m := n) rfl))
  [FiniteDimensional k (∀ n, Ext.{u} O₀ N n)]
  {O' : SheafOfModules.{u} (differentialOperatorSheaf S')}
  {O₀' : SheafOfModules.{u} (differentialOperatorSheaf S₀')}
  (a' : O' ⟶ (modulePullback p').obj O₀') [IsIso a']
  (hγ' : ∀ n, Function.Bijective (gysinClass (sliceImage p' s')
    ((Ext.mk₀ a').comp (cut s' _) (zero_add 1)) (N := K₀) (m := n) rfl))
  (v₀ : O₀' ⟶ (modulePullback f₀).obj O₀) [IsIso v₀]

set_option maxHeartbeats 1600000 in
-- the slice images are compared with composites by unfolding
include hS hS₀ hT hT₀ h hs hpush hparts hK₀ hψ hsurj θ₁ hcut hΨ hmoved hγ hγ' v₀ in
omit [IsAlgClosed k] in
/-- **The exchange of the slices and the endomorphism of the fibre**, with bijective
restriction. -/
theorem exists_exchange_endomorphism_of_slices :
    ∃ θ : sliceImage p s ⋙ modulePullback f ⟶ modulePullback f₀ ⋙ sliceImage p' s',
      (∀ (r : O' ⟶ (modulePullback p').obj O₀') (v : O₀' ⟶ (modulePullback f₀).obj O₀),
        IsIso r → IsIso v →
        ∃ u : O' ⟶ (modulePullback f).obj (structureModule T'), IsIso u ∧
          ((Ext.mk₀ r).comp (cut s' _) (zero_add 1)).comp
              (Ext.mk₀ ((sliceImage p' s').map v)) (add_zero 1) =
            (Ext.mk₀ u).comp ((((Ext.mk₀ a₁).comp (cut s _) (zero_add 1)).mapExactFunctor
              (modulePullback f)).comp (Ext.mk₀ (θ.app O₀)) (add_zero 1)) (zero_add 1)) ∧
      ∀ b₀ : (cutTarget s').obj K ⟶ (sliceImage p' s').obj K₀,
        (∀ n, Function.Injective fun x : Ext.{u} O' K n =>
          x.comp ((cut s' K).comp (Ext.mk₀ b₀) (add_zero 1)) (add_comm n 1)) →
      ∃ cls : Ext.{u} L ((sliceImage p s).obj N) 1,
        (∀ n, (Ψ n).comp ((cut s' K).comp (Ext.mk₀ b₀) (add_zero 1)) (add_comm n 1) =
          ((cls.mapExactFunctor (modulePullback f)).comp (Ext.mk₀ (θ.app N)) (add_zero 1)).comp
            ((ψ n).mapExactFunctor (sliceImage p' s')) rfl) ∧
        (∃ φ : N ⟶ N, cls = ((cut s L).comp (Ext.mk₀ θ₁.hom) (add_zero 1)).comp
            (Ext.mk₀ ((sliceImage p s).map φ)) (add_zero 1)) ∧
        Function.Bijective (fibreRestrict k (sliceImage p s) hγ cls) := by
  subst hS hS₀ hT hT₀ hs
  obtain ⟨f, rfl⟩ : ∃ g : S ⟶ T, g.hom = f := ⟨ObjectProperty.homMk f, rfl⟩
  obtain ⟨f₀, rfl⟩ : ∃ g : S₀ ⟶ T₀, g.hom = f₀ := ⟨ObjectProperty.homMk f₀, rfl⟩
  obtain ⟨ι, rfl⟩ : ∃ g : S₀ ⟶ S, g.hom = ι := ⟨ObjectProperty.homMk ι, rfl⟩
  have : IsClosedImmersion (toSchemeHom ι) := ‹IsClosedImmersion ι.hom.left›
  have := isIso_cutTargetPullback f.hom s
  have := mono_localisationUnit_modulePullback (K := L) f.hom s
  let e := Iso.refl (sliceImage p s)
  let e' := Iso.refl (sliceImage p' (f.hom.left.appTop s))
  let θ := slicePushExchange h rfl e e'
  have ha : ((Ext.mk₀ a₁).comp (cut s _) (zero_add 1)).comp (Ext.mk₀ (e.hom.app O₀))
      (add_zero 1) = (Ext.mk₀ a₁).comp (cut s _) (zero_add 1) := Ext.comp_mk₀_id _
  have ha' : ((Ext.mk₀ a').comp (cut (f.hom.left.appTop s) _) (zero_add 1)).comp
      (Ext.mk₀ (e'.hom.app O₀')) (add_zero 1) =
        (Ext.mk₀ a').comp (cut (f.hom.left.appTop s) _) (zero_add 1) := Ext.comp_mk₀_id _
  refine ⟨θ.hom, fun r v _ _ => exists_iso_precomp_slicePushExchange h rfl e e' a₁ _ ha r _
    (Ext.comp_mk₀_id _) v, fun b₀ he => ?_⟩
  refine (exists_iso_precomp_slicePushExchange h rfl e e' a₁ _ ha a' _ ha' v₀).elim
    fun u hu' => ?_
  have := hu'.1
  have hc₁ : ∀ n m (hm : n + 1 = m), Function.Bijective
      fun x : Ext.{u} (structureModule T.obj) L n =>
      x.comp ((cut s L).comp (Ext.mk₀ θ₁.hom) (add_zero 1)) hm := by
    rintro n _ rfl
    exact bijective_comp_cut_comp_iso s θ₁ (hcut n)
  have he' : ∀ n, Function.Injective
      fun x : Ext.{u} ((modulePullback f.hom).obj (structureModule T.obj)) K n =>
        x.comp ((cut (f.hom.left.appTop s) K).comp (Ext.mk₀ b₀) (add_zero 1)) (add_comm n 1) :=
    fun n x y hxy => by
      have hxy' : x.comp ((cut (f.hom.left.appTop s) K).comp (Ext.mk₀ b₀) (add_zero 1))
          (add_comm n 1) = y.comp _ (add_comm n 1) := hxy
      have := he n (a₁ := (Ext.mk₀ u).comp x (zero_add n)) (a₂ := (Ext.mk₀ u).comp y (zero_add n))
        (by simp only [Ext.comp_assoc _ _ _ (zero_add n) (add_comm n 1)
          (by omega : 0 + n + 1 = 1 + n), hxy'])
      simpa using congrArg (fun z => (Ext.mk₀ (inv u)).comp z (zero_add n)) this
  let θN : (modulePullback f.hom).obj ((sliceImage p s).obj N) ≅
      (sliceImage p' (f.hom.left.appTop s)).obj ((modulePullback f₀.hom).obj N) := θ.app N
  have h₁ := fun n => bijective_gysinClass_slicePushExchange h rfl e e' a₁ _ ha a' _ ha' v₀
    (N := K₀) (m := n) rfl (hγ' n)
  have h₂ := fun n => exists_factor_of_cut f.hom s (sliceImage p' (f.hom.left.appTop s))
    (N := (sliceImage p s).obj N) (A := (modulePullback f₀.hom).obj N) θ₁ θN (hsurj n) b₀ (Ψ n)
  have key := exists_fibreClass_of_factor f f₀ ι (sliceImage p s)
    (sliceImage p' (f.hom.left.appTop s)) θ hpush δ hparts hK₀ hψ hΨ
    ((cut (f.hom.left.appTop s) K).comp (Ext.mk₀ b₀) (add_zero 1))
    (c := (Ext.mk₀ a₁).comp (cut s _) (zero_add 1)) hγ h₁
    he' hmoved ((cut s L).comp (Ext.mk₀ θ₁.hom) (add_zero 1))
    (fun n => hc₁ n (1 + n) (add_comm n 1)) h₂
  exact key.elim fun φ h₁ => h₁.elim fun _ h₂ =>
    ⟨_, h₂.1, ⟨φ, rfl⟩, h₂.2.1⟩

end Slices

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

/-- Classes on pairs of windows out of inverse images along the composition surject onto those
of their slice images. -/
theorem surjective_mapExactFunctor_graphComp {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {R : Type u} [CommRing R]
    [Algebra k R] [Algebra.Smooth k R] (r : R) (φ₀ : R →ₐ[k] k) (h0 : φ₀ r = 0)
    (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ₀)
    (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom) {a b : ℕ}
    [Smooth ((graphAmbient ρ a b ⨯ baseOver k R) ⨯ graphAmbient ρ 0 a).hom]
    [Smooth (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a).hom]
    [(sliceImage (pairRetraction ρ a b r φ₀) (pairParameter ρ a b r)).Additive]
    [PreservesFiniteLimits (sliceImage (pairRetraction ρ a b r φ₀) (pairParameter ρ a b r))]
    [PreservesFiniteColimits (sliceImage (pairRetraction ρ a b r φ₀) (pairParameter ρ a b r))]
    {W : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
    (hW : IsHolonomicDModule W)
    {K₀ : SheafOfModules.{u}
      (differentialOperatorSheaf (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a))}
    (hK₀ : IsHolonomicDModule K₀) (n : ℕ) :
    Function.Surjective fun φ : Ext.{u} ((modulePullback (graphComp ρ 0 a b)).obj W) K₀ n =>
      φ.mapExactFunctor (sliceImage (pairRetraction ρ a b r φ₀) (pairParameter ρ a b r)) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  have : Smooth ((graphAmbient ρ a b ⨯ graphAmbient ρ 0 a) ⨯ baseOver k R).hom :=
    (prodVariety (prodVariety (graphVariety ρ a b) (graphVariety ρ 0 a))
      (parameterVariety k R)).property.1
  have : Smooth (graphComp ρ 0 a b).left := smooth_graphComp ρ 0 a b
  exact (bijective_mapExactFunctor_sliceImage_pairSlice ρ a b r φ₀ I h0 huniq hd
    (isHolonomicDModule_transferPullback (graphComp ρ 0 a b) hW) hK₀ n).2

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {B : BorelTorus k H Λ}
  (ρ : MatrixRealisation k H) [MonoidalCategory (ρ.SatakeCategory B)]
  (ψ : ∀ (A C : ρ.SatakeCategory B) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ C).obj c))) (liftPair ρ B A C a b c) n)
  {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] (r : R) (φ₀ : R →ₐ[k] k)
  (h0 : φ₀ r = 0) (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ₀)
  (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom)
  {a b : ℕ} {A C : ρ.SatakeCategory B} (huniv : IsUniversalFromZero ψ A C a b)
  [Smooth ((graphAmbient ρ a b ⨯ baseOver k R) ⨯ graphAmbient ρ 0 a).hom]
  [Smooth (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a).hom]
  [Smooth (familyMult ρ a b r).left]
  [PreservesFiniteLimits (modulePullback (familyMult ρ a b r))]
  [PreservesFiniteColimits (modulePullback (familyMult ρ a b r))]
  [PreservesFiniteLimits (modulePullback (graphComp ρ 0 a b))]
  [PreservesFiniteColimits (modulePullback (graphComp ρ 0 a b))]
  [(sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) r)).Additive]
  [(sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫ inverseLattice ρ b)
    (parameterFunction (ρ.latticeAmbient b k) r)).Linear k]
  [PreservesFiniteLimits (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫
    inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) r))]
  [PreservesFiniteColimits (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _)
    ≫ inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) r))]
  [(sliceImage (pairRetraction ρ a b r φ₀)
    (pairParameter ρ a b r)).Additive]
  [(sliceImage (pairRetraction ρ a b r φ₀)
    (pairParameter ρ a b r)).Linear k]
  [PreservesFiniteLimits (sliceImage (pairRetraction ρ a b r φ₀)
    (pairParameter ρ a b r))]
  [PreservesFiniteColimits (sliceImage (pairRetraction ρ a b r φ₀)
    (pairParameter ρ a b r))]
  {L : SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient b k ⨯ baseOver k R))}
  [Mono ((localisationUnit (parameterFunction (ρ.latticeAmbient b k) r)).app L)]
  (θ₁ : (cutTarget (parameterFunction (ρ.latticeAmbient b k) r)).obj L ≅
    (sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) r)).obj (windowObj ρ B (A ⊗ C) 0 b))
  (hcut : ∀ n, Function.Bijective fun x : Ext.{u} (structureModule _) L n =>
    x.comp (cut (parameterFunction (ρ.latticeAmbient b k) r) L) rfl)
  {K : SheafOfModules.{u}
    (differentialOperatorSheaf ((graphAmbient ρ a b ⨯ baseOver k R) ⨯ graphAmbient ρ 0 a))}
  {Ψ : ∀ n, Ext.{u} ((modulePullback (familyMult ρ a b r)).obj L) K n}
  (hΨ : Ψ ∈ codimensionClasses (familyMult ρ a b r) (jetsDimension k H (2 * a)) L K)
  (hmoved : Function.Injective fun x : ∀ m, Ext.{u} (structureModule _) L m =>
    gradedComp (gradedMap (modulePullback (familyMult ρ a b r)) x) Ψ)
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))}
  (a₁ : structureModule (ρ.latticeAmbient b k ⨯ baseOver k R) ⟶
    (modulePullback ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫
      inverseLattice ρ b)).obj O₀) [IsIso a₁]
  (hγ : ∀ n, Function.Bijective (gysinClass (sliceImage
    ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫ inverseLattice ρ b)
      (parameterFunction (ρ.latticeAmbient b k) r))
    ((Ext.mk₀ a₁).comp (cut (parameterFunction (ρ.latticeAmbient b k) r) _)
      (zero_add 1)) (N := windowObj ρ B (A ⊗ C) 0 b) (m := n) rfl))
  [FiniteDimensional k (∀ n, Ext.{u} O₀ (windowObj ρ B (A ⊗ C) 0 b) n)]
  {O' : SheafOfModules.{u}
    (differentialOperatorSheaf ((graphAmbient ρ a b ⨯ baseOver k R) ⨯ graphAmbient ρ 0 a))}
  {O₀' : SheafOfModules.{u}
    (differentialOperatorSheaf (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a))}
  (a' : O' ⟶ (modulePullback (pairRetraction ρ a b r φ₀)).obj O₀')
  [IsIso a']
  (hγ' : ∀ n, Function.Bijective (gysinClass
    (sliceImage (pairRetraction ρ a b r φ₀)
      (pairParameter ρ a b r))
    ((Ext.mk₀ a').comp (cut (pairParameter ρ a b r) _) (zero_add 1))
      (N := liftPair ρ B A C 0 a b) (m := n) rfl))
  (v₀ : O₀' ⟶ (modulePullback (graphComp ρ 0 a b)).obj O₀) [IsIso v₀]

set_option maxHeartbeats 1600000 in
-- the windows are compared with products of varieties by unfolding
include huniv h0 huniq hd θ₁ hcut hΨ hmoved hγ hγ' v₀ in
omit [Algebra.Smooth k H] in
/-- **The exchange at the origin and the class of the fibre of the product**, over parameters
`R` with the origin the only point where `r` vanishes, as for the line. -/
theorem exists_originExchange :
    ∃ θ : sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫
        inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) r) ⋙
          modulePullback (familyMult ρ a b r) ⟶
        modulePullback (graphComp ρ 0 a b) ⋙
          sliceImage (pairRetraction ρ a b r φ₀)
            (pairParameter ρ a b r),
      (∀ (r' : O' ⟶ (modulePullback (pairRetraction ρ a b r φ₀)).obj O₀')
        (v : O₀' ⟶ (modulePullback (graphComp ρ 0 a b)).obj O₀), IsIso r' → IsIso v →
        ∃ u : O' ⟶ (modulePullback (familyMult ρ a b r)).obj (structureModule _),
          IsIso u ∧
          ((Ext.mk₀ r').comp (cut (pairParameter ρ a b r) _) (zero_add 1)).comp
              (Ext.mk₀ ((sliceImage (pairRetraction ρ a b r φ₀)
                (pairParameter ρ a b r)).map v)) (add_zero 1) =
            (Ext.mk₀ u).comp ((((Ext.mk₀ a₁).comp
              (cut (parameterFunction (ρ.latticeAmbient b k) r) _)
              (zero_add 1)).mapExactFunctor
              (modulePullback (familyMult ρ a b r))).comp
              (Ext.mk₀ (θ.app O₀)) (add_zero 1)) (zero_add 1)) ∧
      ∀ b₀ : (cutTarget (pairParameter ρ a b r)).obj K ⟶
          (sliceImage (pairRetraction ρ a b r φ₀) (pairParameter ρ a b r)).obj
            (liftPair ρ B A C 0 a b),
        (∀ n, Function.Injective fun x : Ext.{u} O' K n =>
          x.comp ((cut (pairParameter ρ a b r) K).comp (Ext.mk₀ b₀) (add_zero 1))
            (add_comm n 1)) →
      ∃ cls : Ext.{u} L ((sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫
          inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) r)).obj
            (windowObj ρ B (A ⊗ C) 0 b)) 1,
        (∀ n, (Ψ n).comp ((cut (pairParameter ρ a b r) K).comp (Ext.mk₀ b₀) (add_zero 1))
            (add_comm n 1) =
          ((cls.mapExactFunctor (modulePullback (familyMult ρ a b r))).comp
            (Ext.mk₀ (θ.app _)) (add_zero 1)).comp
              ((ψ A C 0 a b n).mapExactFunctor
                (sliceImage (pairRetraction ρ a b r φ₀)
                  (pairParameter ρ a b r))) rfl) ∧
        (∃ φ : windowObj ρ B (A ⊗ C) 0 b ⟶ windowObj ρ B (A ⊗ C) 0 b,
          cls = ((cut (parameterFunction (ρ.latticeAmbient b k) r) L).comp
            (Ext.mk₀ θ₁.hom) (add_zero 1)).comp
            (Ext.mk₀ ((sliceImage ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫
              inverseLattice ρ b) (parameterFunction (ρ.latticeAmbient b k) r)).map φ))
            (add_zero 1)) ∧
        Function.Bijective (fibreRestrict k (sliceImage
          ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫ inverseLattice ρ b)
            (parameterFunction (ρ.latticeAmbient b k) r)) hγ cls) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  have := isClosedImmersion_pairSlice ρ a b φ₀
  have hw := (hasSatakeLevel_satakeLevel ρ B (A ⊗ C)).2 b
    (huniv.level_tensor.trans (Nat.sub_le b 0))
  have hA := (hasSatakeLevel_satakeLevel ρ B A).2 b (huniv.level_left.trans (Nat.sub_le b a))
  have hC := (hasSatakeLevel_satakeLevel ρ B C).2 a (huniv.level_right.trans (Nat.sub_le a 0))
  have hK₀ : IsHolonomicDModule (liftPair ρ B A C 0 a b) :=
    isHolonomicDModule_externalProduct ‹_› (isHolonomicDModule_graphLift ρ hA.1.1)
      (isHolonomicDModule_graphLift ρ hC.1.1)
  have : Smooth (graphComp ρ 0 a b).left := smooth_graphComp ρ 0 a b
  have : Smooth ((graphAmbient ρ a b ⨯ graphAmbient ρ 0 a) ⨯ baseOver k R).hom :=
    (prodVariety (prodVariety (graphVariety ρ a b) (graphVariety ρ 0 a))
      (parameterVariety k R)).property.1
  have hsq : familyMult ρ a b r ≫
      ((prod.fst : ρ.latticeAmbient b k ⨯ baseOver k R ⟶ _) ≫ inverseLattice ρ b) =
      pairRetraction ρ a b r φ₀ ≫ graphComp ρ 0 a b :=
    (familyMult_inverseLattice ρ a b r φ₀).trans
      (congrArg (_ ≫ ·) (windowMultAt_eq_graphComp ρ a b r φ₀ h0))
  exact exists_exchange_endomorphism_of_slices
    (prodVariety (prodVariety (graphVariety ρ a b) (parameterVariety k R)) (graphVariety ρ 0 a))
    (prodVariety (graphVariety ρ a b) (graphVariety ρ 0 a))
    (prodVariety (ambientVariety ρ b) (parameterVariety k R)) (graphVariety ρ 0 b)
    (S' := (graphAmbient ρ a b ⨯ baseOver k R) ⨯ graphAmbient ρ 0 a)
    (S₀' := graphAmbient ρ a b ⨯ graphAmbient ρ 0 a)
    (T' := ρ.latticeAmbient b k ⨯ baseOver k R) (T₀' := graphAmbient ρ 0 b)
    (N := windowObj ρ B (A ⊗ C) 0 b) rfl rfl rfl rfl
    (familyMult ρ a b r) (graphComp ρ 0 a b) (pairSlice ρ a b φ₀) hsq
    (familyMult_appTop_parameterFunction ρ a b r r)
    (fun M hM => nonempty_sliceImage_pairSlice_iso_pushforward ρ a b r φ₀ I h0 huniq hd hM)
    (jetsDimension k H (2 * a))
    (fun n => preimage_codimensionLocus_familyMult_graphComp ρ a b r φ₀ hd h0 _ n) hK₀
    (fun φ hφ => ((huniv.bijOn _ hw.1).2.2 hφ).imp' (fun g => (graphLift ρ 0 b).map g)
      fun g hg => hg.2)
    (surjective_mapExactFunctor_graphComp ρ r φ₀ h0 huniq hd
      (isHolonomicDModule_graphLift ρ hw.1.1) hK₀)
    θ₁ hcut hΨ hmoved a₁ hγ a' hγ' v₀

end LanglandsSatake

end
