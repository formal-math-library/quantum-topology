/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.LinePointProduct
import Canon.Lemmas.LanglandsSatake.Fibre.PairProductCuts
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyRetraction
import Canon.Lemmas.LanglandsSatake.Fibre.SliceRetraction

/-!
# The cuts on the source of the multiplication of the family over the line

On graphs times the line times graphs of level zero the parameter `t - c` cuts the slice of the
retraction at `c`. Following by the cut is bijective, out of the functions, on inverse images
along the retraction and on the products of the lift of an object on the torsor with a module, and
inverse image along the retraction is bijective on the classes of holonomic modules.

## Main results

* `LanglandsSatake.bijective_comp_cut_pairRetraction`
* `LanglandsSatake.bijective_comp_cut_familyLift_origin`,
  `LanglandsSatake.bijective_comp_cut_familyLift_apart`
* `LanglandsSatake.bijective_comp_mapExactFunctor_pairRetraction`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement HopfAlgebra
open scoped Polynomial
open Polynomial (X C)
open AlgebraicGeometry (JetAlgebra)

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k]

section Spaces

variable [CharZero k] {Z Z' Y Y' : Over (Spec (CommRingCat.of k))} [Smooth (Z ⨯ Y).hom]
  [Smooth (Z' ⨯ Y').hom] [Smooth Z'.hom] [Smooth Y'.hom] (hZ : Z = Z') (hY : Y = Y')
  {s : Γ((Z ⨯ Y).left, ⊤)} {s' : Γ((Z' ⨯ Y').left, ⊤)} (hs : HEq s s')
  {O : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {O' : SheafOfModules.{u} (differentialOperatorSheaf Y')} (hO : HEq O O')

include hZ hY hs hO in
/-- Bijectivity of following by the cut on a product of modules passes to equal spaces. The parts
are compared, as modules and classes on equal spaces are dear to compare. -/
theorem bijective_comp_cut_externalProduct_of_eq [Smooth Z.hom] [Smooth Y.hom]
    {L : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {L' : SheafOfModules.{u} (differentialOperatorSheaf Z')} (hL : HEq L L')
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf Y')} (hM : HEq M M') (m : ℕ)
    (H : Function.Bijective fun x : Ext.{u} (((externalProduct Z Y).obj (structureModule Z)).obj O)
      (((externalProduct Z Y).obj L).obj M) m => x.comp (cut s _) rfl) :
    Function.Bijective fun x : Ext.{u} (((externalProduct Z' Y').obj (structureModule Z')).obj O')
      (((externalProduct Z' Y').obj L').obj M') m => x.comp (cut s' _) rfl := by
  subst hZ hY
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hO
  obtain rfl := eq_of_heq hL
  obtain rfl := eq_of_heq hM
  exact H

include hZ hY hs hO in
/-- The same on inverse images. -/
theorem bijective_comp_cut_modulePullback_of_eq [Smooth Z.hom] [Smooth Y.hom]
    {T T' : Over (Spec (CommRingCat.of k))} (hT : T = T') {g : Z ⨯ Y ⟶ T} {g' : Z' ⨯ Y' ⟶ T'}
    (hg : HEq g g') {L : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {L' : SheafOfModules.{u} (differentialOperatorSheaf T')} (hL : HEq L L') (m : ℕ)
    (H : Function.Bijective fun x : Ext.{u} (((externalProduct Z Y).obj (structureModule Z)).obj O)
      ((modulePullback g).obj L) m => x.comp (cut s _) rfl) :
    Function.Bijective fun x : Ext.{u} (((externalProduct Z' Y').obj (structureModule Z')).obj O')
      ((modulePullback g').obj L') m => x.comp (cut s' _) rfl := by
  subst hZ hY hT
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hO
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hL
  exact H

variable [IsAlgClosed k] [Algebra.Smooth k k[X]] (W V : SmoothVariety k)
  (e : W.obj ⨯ baseOver k k[X] ≅ W.obj ⨯ baseOver k k[X]) (he : e.hom ≫ prod.snd = prod.snd)
  (c : k)

include he in
omit [Smooth (Z ⨯ Y).hom] [Smooth (Z' ⨯ Y').hom] [Smooth Z'.hom] [Smooth Y'.hom] in
/-- Inverse image along the product of a retraction is bijective on classes of holonomic modules,
read on equal spaces. -/
theorem bijective_comp_mapExactFunctor_retraction_product
    {Z'' T : Over (Spec (CommRingCat.of k))}
    (hZ' : ((prodVariety W (parameterVariety k k[X])).obj ⨯ V.obj :
      Over (Spec (CommRingCat.of k))) = Z'')
    (hT : (W.obj ⨯ V.obj : Over (Spec (CommRingCat.of k))) = T) {g : Z'' ⟶ T}
    (hg : HEq (prod.map (sliceRetractionMap e (Polynomial.aeval c)).hom (𝟙 V.obj)) g)
    [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
    {A B : SheafOfModules.{u} (differentialOperatorSheaf T)} (hA : IsHolonomicDModule A)
    (hB : IsHolonomicDModule B) {F : SheafOfModules.{u} (differentialOperatorSheaf Z'')}
    (f : F ⟶ (modulePullback g).obj A) [IsIso f] (m : ℕ) :
    Function.Bijective fun y : Ext.{u} A B m =>
      (Ext.mk₀ f).comp (y.mapExactFunctor (modulePullback g)) (zero_add m) := by
  subst hZ' hT
  obtain rfl := eq_of_heq hg
  obtain ⟨q, hq⟩ := exists_isPullback_sliceRetraction_line e (Polynomial.aeval c) he
  exact bijective_comp_mapExactFunctor_pointProduct hq hA hB f m

end Spaces

variable [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_line
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver quasiCompact_graphAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient smooth_latticeAmbient_jets
  smooth_prodVariety smooth_smoothVariety

/- The line of the retraction is that of the windows, written afresh: the instances found by
unification take another path, and classes on spaces of two spellings are dear to compare. -/

section Retraction

variable (a b : ℕ) (c : k)

/-- **The cut at `t - c` on inverse images along the retraction of pairs.** -/
theorem bijective_comp_cut_pairRetraction
    [Smooth ((graphAmbient ρ a b ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom]
    {L : SheafOfModules.{u} (differentialOperatorSheaf
      (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a))} (hL : IsHolonomicDModule L)
    {O : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 a))}
    (u₀ : O ≅ structureModule (graphAmbient ρ 0 a)) {r : k[X]} (hr : r = X - C c) (m : ℕ) :
    Function.Bijective fun x : Ext.{u}
      (((externalProduct (graphAmbient ρ a b ⨯ baseOver k k[X]) (graphAmbient ρ 0 a)).obj
        (structureModule (graphAmbient ρ a b ⨯ baseOver k k[X]))).obj O)
      ((modulePullback (prod.map (sliceRetraction (familyShiftIso ρ a b (X : k[X]) :
        graphAmbient ρ a b ⨯ baseOver k k[X] ≅ graphAmbient ρ a b ⨯ baseOver k k[X])
          (Polynomial.aeval c)) (𝟙 (graphAmbient ρ 0 a)))).obj L) m =>
        x.comp (cut ((prod.fst : (graphAmbient ρ a b ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶
          graphAmbient ρ a b ⨯ baseOver k k[X]).left.appTop
            (parameterFunction (graphAmbient ρ a b) r)) _) rfl := by
  have := (graphVariety ρ 0 a).property.1
  have : Smooth ((prodVariety (graphVariety ρ a b) (parameterVariety k k[X])).obj ⨯
      (graphVariety ρ 0 a).obj).hom :=
    (prodVariety (prodVariety (graphVariety ρ a b) (parameterVariety k k[X]))
      (graphVariety ρ 0 a)).property.1
  have : Smooth ((graphVariety ρ a b).obj ⨯ (graphVariety ρ 0 a).obj).hom :=
    (prodVariety (graphVariety ρ a b) (graphVariety ρ 0 a)).property.1
  refine bijective_comp_cut_modulePullback_of_eq (Y := (graphVariety ρ 0 a).obj)
    (Y' := graphAmbient ρ 0 a) ?_ rfl
    (s := (prod.fst : (prodVariety (graphVariety ρ a b) (parameterVariety k k[X])).obj ⨯
      (graphVariety ρ 0 a).obj ⟶ (prodVariety (graphVariety ρ a b)
        (parameterVariety k k[X])).obj).left.appTop
          (parameterFunction (graphVariety ρ a b).obj r)) ?_ (O := O) ?_
    (T := (graphVariety ρ a b).obj ⨯ (graphVariety ρ 0 a).obj) ?_ ?_ (L := L) ?_ m
    (bijective_comp_cut_modulePullback_product (graphVariety ρ a b) (graphVariety ρ 0 a) c
      (sliceRetractionMap (X := graphVariety ρ a b) (familyShiftIso ρ a b (X : k[X]))
        (Polynomial.aeval c))
      (isPullback_sliceRetraction (X := graphVariety ρ a b) _ _
        (familyShiftIso_snd ρ a b (X : k[X])))
      (rationalSlice_sliceRetraction _ _ (familyShiftIso_snd ρ a b (X : k[X]))) hL hr u₀ m) <;>
  rfl

/-- **Inverse image along the retraction is bijective on classes** of holonomic modules. -/
theorem bijective_comp_mapExactFunctor_pairRetraction
    [PreservesFiniteLimits
      (modulePullback (prod.map (sliceRetraction (familyShiftIso ρ a b (X : k[X]) :
        graphAmbient ρ a b ⨯ baseOver k k[X] ≅ graphAmbient ρ a b ⨯ baseOver k k[X])
          (Polynomial.aeval c)) (𝟙 (graphAmbient ρ 0 a))))]
    [PreservesFiniteColimits
      (modulePullback (prod.map (sliceRetraction (familyShiftIso ρ a b (X : k[X]) :
        graphAmbient ρ a b ⨯ baseOver k k[X] ≅ graphAmbient ρ a b ⨯ baseOver k k[X])
          (Polynomial.aeval c)) (𝟙 (graphAmbient ρ 0 a))))]
    {A B : SheafOfModules.{u} (differentialOperatorSheaf
      (graphAmbient ρ a b ⨯ graphAmbient ρ 0 a))}
    (hA : IsHolonomicDModule A) (hB : IsHolonomicDModule B)
    {O : SheafOfModules.{u} (differentialOperatorSheaf
      ((graphAmbient ρ a b ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a))}
    (e : O ⟶ (modulePullback (prod.map (sliceRetraction (familyShiftIso ρ a b (X : k[X]) :
        graphAmbient ρ a b ⨯ baseOver k k[X] ≅ graphAmbient ρ a b ⨯ baseOver k k[X])
          (Polynomial.aeval c)) (𝟙 (graphAmbient ρ 0 a)))).obj A)
    [IsIso e] (m : ℕ) :
    Function.Bijective fun y : Ext.{u} A B m =>
      (Ext.mk₀ e).comp (y.mapExactFunctor
        (modulePullback (prod.map (sliceRetraction (familyShiftIso ρ a b (X : k[X]) :
        graphAmbient ρ a b ⨯ baseOver k k[X] ≅ graphAmbient ρ a b ⨯ baseOver k k[X])
          (Polynomial.aeval c)) (𝟙 (graphAmbient ρ 0 a)))))
          (zero_add m) := by
  refine bijective_comp_mapExactFunctor_retraction_product (graphVariety ρ a b)
    (graphVariety ρ 0 a) (familyShiftIso ρ a b (X : k[X]))
    (familyShiftIso_snd ρ a b (X : k[X])) c ?_ ?_ ?_ hA hB e m <;> rfl

end Retraction

section Lift

attribute [local instance] standardDModuleDerived

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) {N a : ℕ}
  (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)
  [Smooth ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 a))}
  (hM : IsHolonomicDModule M)
  {O : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 a))}
  (u₀ : O ≅ structureModule (graphAmbient ρ 0 a))

include hG hM u₀ in
/-- **The cut at the origin on the lift of an object times a module.** -/
theorem bijective_comp_cut_familyLift_origin (A : ρ.SatakeCategory P)
    (hA : HasSatakeLevel ρ P A N) (m : ℕ) :
    Function.Bijective fun x : Ext.{u}
      (((externalProduct (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) (graphAmbient ρ 0 a)).obj
        (structureModule (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]))).obj O)
      (((externalProduct (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) (graphAmbient ρ 0 a)).obj
        ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
          (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl
            (familyTorsor ρ a (N + a) N (X : k[X]))).obj (StableSystem.obj A.obj N))).obj M) m =>
        x.comp (cut ((prod.fst : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶
          graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left.appTop
            (parameterFunction (graphAmbient ρ a (N + a)) (X : k[X]))) _) rfl := by
  have := (graphVariety ρ 0 a).property.1
  have : Smooth ((prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj ⨯
      (graphVariety ρ 0 a).obj).hom :=
    (prodVariety (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X]))
      (graphVariety ρ 0 a)).property.1
  refine bijective_comp_cut_externalProduct_of_eq (Y := (graphVariety ρ 0 a).obj)
    (Y' := graphAmbient ρ 0 a) ?_ rfl
    (s := (prod.fst : (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj ⨯
      (graphVariety ρ 0 a).obj ⟶ (prodVariety (graphVariety ρ a (N + a))
        (parameterVariety k k[X])).obj).left.appTop
          (parameterFunction (graphVariety ρ a (N + a)).obj (X : k[X]))) ?_ (O := O) ?_ ?_
    (M := M) ?_ m
    (bijective_comp_cut_torsorPair_origin hG P ρ hf hfa (Y := graphVariety ρ 0 a) (M := M) hM
      (O := O) u₀ A hA m) <;> rfl

include hG P hM u₀ in
/-- **The cut where the roots are apart on a lift times a module.** -/
theorem bijective_comp_cut_familyLift_apart
    [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
    {R' : Type u} [CommRing R'] [Algebra k R'] {s' : R'} {r' q : R'[X]} (hs : IsUnit s')
    (hq : IsRootMultiplier N a s' r' q) (ψ : R' →ₐ[k] k) (c : k) (hψ : ψ s' = c)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : IsHolonomicDModule A) (hoff : IsZeroOn A (loopFreeOpen ρ N)) (m : ℕ) :
    Function.Bijective fun x : Ext.{u}
      (((externalProduct (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) (graphAmbient ρ 0 a)).obj
        (structureModule (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]))).obj O)
      (((externalProduct (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) (graphAmbient ρ 0 a)).obj
        ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
          (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl
            (familyTorsor ρ a (N + a) N (X : k[X]))).obj A)).obj M) m =>
        x.comp (cut ((prod.fst : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a ⟶
          graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left.appTop
            (parameterFunction (graphAmbient ρ a (N + a)) (X - C c : k[X]))) _) rfl := by
  have := (graphVariety ρ 0 a).property.1
  have : Smooth ((prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj ⨯
      (graphVariety ρ 0 a).obj).hom :=
    (prodVariety (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X]))
      (graphVariety ρ 0 a)).property.1
  refine bijective_comp_cut_externalProduct_of_eq (Y := (graphVariety ρ 0 a).obj)
    (Y' := graphAmbient ρ 0 a) ?_ rfl
    (s := (prod.fst : (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj ⨯
      (graphVariety ρ 0 a).obj ⟶ (prodVariety (graphVariety ρ a (N + a))
        (parameterVariety k k[X])).obj).left.appTop
          (parameterFunction (graphVariety ρ a (N + a)).obj (X - C c : k[X]))) ?_ (O := O) ?_ ?_
    (M := M) ?_ m
    (bijective_comp_cut_torsorPair_apart hG P ρ hf hfa (Y := graphVariety ρ 0 a) (M := M) hM
      (O := O) u₀ hs hq ψ c hψ hA hoff m) <;> rfl

end Lift

end LanglandsSatake

end
