/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyJointFactor
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyRestriction
import Canon.Lemmas.LanglandsSatake.Fibre.MovedRestriction

/-!
# The class of a fibre of the module of a family

In the situation of the joint factor, let the family `Ψ` move the classes of the functions
injectively and following by the class of the fibre of the source be injective.  Then the class `g`
through which `Ψ` restricts gives a bijective restriction of the classes of the module, as soon as
some class does and the classes of the fibre have finite dimension.

## Main results

* `LanglandsSatake.exists_fibreClass_codimension`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory CategoryTheory.Abelian

noncomputable section

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {S S₀ T T₀ : SmoothVariety k} (f : S ⟶ T) (f₀ : S₀ ⟶ T₀) (γ : S₀ ⟶ S) (ι : T₀ ⟶ T)
  [Smooth S.obj.hom] [Smooth S₀.obj.hom] [Smooth T.obj.hom] [Smooth T₀.obj.hom]
  [CompactSpace S.obj.left] [Smooth f.hom.left]
  [IsClosedImmersion (toSchemeHom γ)] [IsClosedImmersion (toSchemeHom ι)]
  (hsq : γ ≫ f = f₀ ≫ ι)
  [PreservesFiniteLimits (modulePullback f.hom)] [PreservesFiniteColimits (modulePullback f.hom)]
  [PreservesFiniteLimits (modulePullback f₀.hom)]
  [PreservesFiniteColimits (modulePullback f₀.hom)]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf T₀.obj))]
  (i : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf T.obj))
  [i.Additive] [i.Linear k] [PreservesFiniteLimits i] [PreservesFiniteColimits i]
  (i' : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf S.obj))
  [i'.Additive] [i'.Linear k] [PreservesFiniteLimits i'] [PreservesFiniteColimits i']
  (θ : i ⋙ modulePullback f.hom ≅ modulePullback f₀.hom ⋙ i')
  (hi' : ∀ M, IsHolonomicDModule M →
    Nonempty (i'.obj M ≅ (pushforwardDModule γ.hom).obj M))
  (δ : ℕ) (hparts : ∀ n, γ.hom.left ⁻¹ᵁ codimensionLocus f.hom δ n = codimensionLocus f₀.hom δ n)
  {K₀ : SheafOfModules.{u} (differentialOperatorSheaf S₀.obj)} (hK₀ : IsHolonomicDModule K₀)
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  [((directImage f₀.hom).obj ((singleFunctor _ 0).obj K₀)).IsGE (-(δ : ℤ))]
  (eN : (homologyFunctor _ (-(δ : ℤ))).obj
    ((directImage f₀.hom).obj ((singleFunctor _ 0).obj K₀)) ≅ N)
  (eι : Nonempty (i.obj N ≅ (pushforwardDModule ι.hom).obj N))
  {ψ : ∀ n, Ext ((modulePullback f₀.hom).obj N) K₀ n}
  (hψ : ∀ φ ∈ codimensionClasses f₀.hom δ N K₀,
    ∃ g : N ⟶ N, gradedPre ((modulePullback f₀.hom).map g) ψ = φ)
  (hi'ψ : ∀ n, Function.Bijective fun φ : Ext ((modulePullback f₀.hom).obj N) K₀ n =>
    φ.mapExactFunctor i')
  {L : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
  (hL : ∀ g : L ⟶ (pushforwardDModule ι.hom).obj ((homologyFunctor _ (-(δ : ℤ) + 1)).obj
    ((directImage f₀.hom).obj ((singleFunctor _ 0).obj K₀))), g = 0)
  {K : SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
  {Ψ : ∀ n, Ext ((modulePullback f.hom).obj L) K n} (hΨ : Ψ ∈ codimensionClasses f.hom δ L K)
  (e : Ext K (i'.obj K₀) 1)
  {O : SheafOfModules.{u} (differentialOperatorSheaf T.obj)}
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)} {c : Ext O (i.obj O₀) 1}
  (hc : ∀ n, Function.Bijective (gysinClass i c (N := N) (m := n) rfl))
  (hc' : ∀ n, Function.Bijective (gysinClass i'
    ((c.mapExactFunctor (modulePullback f.hom)).comp (Ext.mk₀ (θ.hom.app O₀)) (add_zero 1))
    (N := K₀) (m := n) rfl))
  (he : ∀ n, Function.Injective fun x : Ext ((modulePullback f.hom).obj O) K n =>
    x.comp e (add_comm n 1))
  (hmoved : Function.Injective fun x : ∀ n, Ext O L n =>
    gradedComp (gradedMap (modulePullback f.hom) x) Ψ)
  [FiniteDimensional k (∀ n, Ext O₀ N n)] (c₁ : Ext L (i.obj N) 1)
  (hc₁ : ∀ n, Function.Bijective fun x : Ext O L n => x.comp c₁ (add_comm n 1))

include hsq hi' hparts hK₀ eN eι hψ hi'ψ hL hΨ hc hc' he hmoved hc₁ in
/-- **The class of a fibre of the module of a family** through which the family restricts, with
bijective restriction. -/
theorem exists_fibreClass_codimension :
    ∃ g : Ext L (i.obj N) 1, (∀ n, (Ψ n).comp e (add_comm n 1) =
      ((g.mapExactFunctor (modulePullback f.hom)).comp (Ext.mk₀ (θ.hom.app N)) (add_zero 1)).comp
        ((ψ n).mapExactFunctor i') rfl) ∧
      Function.Bijective (fibreRestrict k i hc g) := by
  obtain ⟨g, hg⟩ := exists_jointFactor_codimension f f₀ γ ι hsq i i' θ hi' δ hparts hK₀ eN eι hψ
    hi'ψ hL hΨ e
  exact ⟨g, hg, bijective_fibreRestrict_of_injective k i hc g c₁ hc₁
    (injective_fibreRestrict_of_moved k i hc i' (modulePullback f.hom) (modulePullback f₀.hom)
      θ.hom hc' Ψ ψ e g hg he hmoved)⟩

end LanglandsSatake

end
