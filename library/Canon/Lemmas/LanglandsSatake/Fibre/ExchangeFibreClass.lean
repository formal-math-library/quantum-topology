/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyFibreClass
import Canon.Lemmas.LanglandsSatake.Fibre.SliceExchange

/-!
# The exchange of slices and the class of the fibre of the module of a family

Let a smooth map of families commute with retractions onto the fibres, the classes of the sources
of the fibres be those of the slices and following by a class of the fibre of the pairs be
injective.  Then the exchange of the slice images carries class to class up to isomorphisms of the
sources, and a family of classes by codimension which moves injectively restricts through one
class of the fibre of the module with bijective restriction.

## Main results

* `LanglandsSatake.exists_exchange_fibreClass`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory CategoryTheory.Abelian LanglandsStatement

noncomputable section

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {S S₀ T T₀ : SmoothVariety k} (f : S ⟶ T) (f₀ : S₀ ⟶ T₀) (ι' : S₀ ⟶ S) (ι : T₀ ⟶ T)
  [Smooth S.obj.hom] [Smooth S₀.obj.hom] [Smooth T.obj.hom] [Smooth T₀.obj.hom]
  [CompactSpace S.obj.left] [Smooth f.hom.left]
  [IsClosedImmersion (toSchemeHom ι')] [IsClosedImmersion (toSchemeHom ι)]
  (hsq : ι' ≫ f = f₀ ≫ ι)
  [PreservesFiniteLimits (modulePullback f.hom)] [PreservesFiniteColimits (modulePullback f.hom)]
  [PreservesFiniteLimits (modulePullback f₀.hom)]
  [PreservesFiniteColimits (modulePullback f₀.hom)]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf T₀.obj))]
  -- the retractions
  {p : T.obj ⟶ T₀.obj} {p' : S.obj ⟶ S₀.obj} (h : f.hom ≫ p = p' ≫ f₀.hom)
  {s : Γ(T.obj.left, ⊤)} {s' : Γ(S.obj.left, ⊤)} (hs : f.hom.left.appTop s = s')
  [(sliceImage p s).Additive] [(sliceImage p s).Linear k]
  [PreservesFiniteLimits (sliceImage p s)] [PreservesFiniteColimits (sliceImage p s)]
  (j : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf S.obj))
  [j.Additive] [j.Linear k] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  (e : j ≅ sliceImage p' s')
  (hj : ∀ M, IsHolonomicDModule M →
    Nonempty (j.obj M ≅ (pushforwardDModule ι'.hom).obj M))
  (δ : ℕ) (hparts : ∀ n, ι'.hom.left ⁻¹ᵁ codimensionLocus f.hom δ n =
    codimensionLocus f₀.hom δ n)
  {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)} (hK₀ : IsHolonomicDModule K₀)
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  [((directImage f₀.hom).obj ((singleFunctor _ 0).obj K₀)).IsGE (-(δ : ℤ))]
  (eN : (homologyFunctor _ (-(δ : ℤ))).obj
    ((directImage f₀.hom).obj ((singleFunctor _ 0).obj K₀)) ≅ N)
  (eι : Nonempty ((sliceImage p s).obj N ≅ (pushforwardDModule ι.hom).obj N))
  {ψ : ∀ n, Ext ((modulePullback f₀.hom).obj N) K₀ n}
  (hψ : ∀ φ ∈ codimensionClasses f₀.hom δ N K₀,
    ∃ g : N ⟶ N, gradedPre ((modulePullback f₀.hom).map g) ψ = φ)
  (hjψ : ∀ n, Function.Bijective fun φ : Ext ((modulePullback f₀.hom).obj N) K₀ n =>
    φ.mapExactFunctor j)
  {L : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
  (hL : ∀ g : L ⟶ (pushforwardDModule ι.hom).obj ((homologyFunctor _ (-(δ : ℤ) + 1)).obj
    ((directImage f₀.hom).obj ((singleFunctor _ 0).obj K₀))), g = 0)
  {K : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
  {Ψ : ∀ n, Ext ((modulePullback f.hom).obj L) K n} (hΨ : Ψ ∈ codimensionClasses f.hom δ L K)
  (cls : Ext K (j.obj K₀) 1)
  -- the classes of the slices at the sources
  {O : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  (a : O ⟶ (modulePullback p).obj O₀) [IsIso a] {c : Ext O ((sliceImage p s).obj O₀) 1}
  (ha : c = (Ext.mk₀ a).comp (cut s _) (zero_add 1))
  (hc : ∀ n, Function.Bijective (gysinClass (sliceImage p s) c (N := N) (m := n) rfl))
  {O' : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
  {O₀' : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)}
  (a' : O' ⟶ (modulePullback p').obj O₀') [IsIso a'] {c' : Ext O' (j.obj O₀') 1}
  (ha' : c'.comp (Ext.mk₀ (e.hom.app O₀')) (add_zero 1) =
    (Ext.mk₀ a').comp (cut s' _) (zero_add 1))
  (hc' : ∀ n, Function.Bijective (gysinClass j c' (N := K₀) (m := n) rfl))
  (he : ∀ n, Function.Injective fun x : Ext O' K n => x.comp cls (add_comm n 1))
  (v₀ : O₀' ⟶ (modulePullback f₀.hom).obj O₀) [IsIso v₀]
  (hmoved : Function.Injective fun x : ∀ n, Ext O L n =>
    gradedComp (gradedMap (modulePullback f.hom) x) Ψ)
  [FiniteDimensional k (∀ n, Ext O₀ N n)] (c₁ : Ext L ((sliceImage p s).obj N) 1)
  (hc₁ : ∀ n, Function.Bijective fun x : Ext O L n => x.comp c₁ (add_comm n 1))

set_option maxHeartbeats 1600000 in
-- the slice images are compared with the composites in the classes by unfolding
include hsq h hs e hj hparts hK₀ eN eι hψ hjψ hL hΨ ha hc a' ha' hc' he v₀ hmoved hc₁ in
/-- **The exchange of the slices and the class of the fibre of the module**, with bijective
restriction. -/
theorem exists_exchange_fibreClass :
    ∃ θ : sliceImage p s ⋙ modulePullback f.hom ⟶ modulePullback f₀.hom ⋙ j,
      (∀ v : O₀' ⟶ (modulePullback f₀.hom).obj O₀, IsIso v →
        ∃ u : O' ⟶ (modulePullback f.hom).obj O, IsIso u ∧
          c'.comp (Ext.mk₀ (j.map v)) (add_zero 1) =
            (Ext.mk₀ u).comp ((c.mapExactFunctor (modulePullback f.hom)).comp
              (Ext.mk₀ (θ.app O₀)) (add_zero 1)) (zero_add 1)) ∧
      ∃ g : Ext L ((sliceImage p s).obj N) 1, (∀ n, (Ψ n).comp cls (add_comm n 1) =
        ((g.mapExactFunctor (modulePullback f.hom)).comp (Ext.mk₀ (θ.app N)) (add_zero 1)).comp
          ((ψ n).mapExactFunctor j) rfl) ∧
        Function.Bijective (fibreRestrict k (sliceImage p s) hc g) := by
  have ha₁ : c.comp (Ext.mk₀ ((Iso.refl (sliceImage p s)).hom.app O₀)) (add_zero 1) =
      (Ext.mk₀ a).comp (cut s _) (zero_add 1) := (Ext.comp_mk₀_id _).trans ha
  let θ := slicePushExchange h hs (Iso.refl (sliceImage p s)) e
  have hθ := fun v [IsIso v] =>
    exists_iso_precomp_slicePushExchange h hs (Iso.refl (sliceImage p s)) e a c ha₁ a' c' ha' v
  obtain ⟨u, hu, -⟩ := hθ v₀
  refine ⟨θ.hom, fun v hv => @hθ v hv, exists_fibreClass_codimension f f₀ ι' ι hsq
    (sliceImage p s) j θ hj δ hparts hK₀ eN eι hψ hjψ hL hΨ cls hc
    (fun n => bijective_gysinClass_slicePushExchange h hs (Iso.refl (sliceImage p s)) e a c ha₁
      a' c' ha' v₀ rfl (hc' n))
    (fun n x y hxy => ?_) hmoved c₁ hc₁⟩
  have hxy' : x.comp cls (add_comm n 1) = y.comp cls (add_comm n 1) := hxy
  have := he n (a₁ := (Ext.mk₀ u).comp x (zero_add n)) (a₂ := (Ext.mk₀ u).comp y (zero_add n)) (by
    simp only [Ext.comp_assoc _ _ _ (zero_add n) (add_comm n 1) (by omega : 0 + n + 1 = 1 + n),
      hxy'])
  simpa using congrArg (fun z => (Ext.mk₀ (inv u)).comp z (zero_add n)) this

end LanglandsSatake

end
