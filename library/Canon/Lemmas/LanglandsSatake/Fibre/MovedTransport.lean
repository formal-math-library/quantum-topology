/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.PairAssembly
import Canon.Lemmas.LanglandsSatake.Fibre.SlicePullback

/-!
# The transport of a pair from an exchange of the fibres

Let an exchange of the direct images from the special fibres of the family of a product and of the
family of pairs carry the class of the source to that of the source, up to isomorphisms of the
sources, as inverse image along a map commuting with retractions does for slices.  Then a family
of classes restricting through one class of the fibre of the module with bijective restriction
gives the transport of the pair.

## Main results

* `LanglandsSatake.PairingWindows.nonempty_pairTransport_of_exchange`: the transport of a pair.
-/

noncomputable section

universe t w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake.PairingWindows

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''} [Category.{v''} C]
  [MonoidalCategory C] (W : PairingWindows U C) {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{t} k}
  {bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b} {A B : C} {b c : ℕ}
  {T T₁ WS W₁ : V} {X X' : M T} {X₁ X₁' : M T₁}
  (F₀ : FactorFibre.{t, w} k X X' ((Φ.pull (U.terminal.from (W.space b c))).obj U.O)
    (W.obj A b c)) (F₁ : FactorFibre.{t, w} k X X' X₁ X₁')
  (h₁ : ∀ n, Function.Surjective fun x : Ext.{w} X X' n => x.comp F₁.cls (add_comm n 1))
  (source : F.obj A →ₗ[k] ∀ n, Ext.{w} X₁ X₁' n)
  (P₀ : ProductFibre.{t, w} k (E.ext T (W.space 0 b)) (E.ext (W.space b c) (W.space 0 b)) F₀
    ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) (W.obj B 0 b))
  (P₁ : ProductFibre.{t, w} k (E.ext T (W.space 0 b)) (E.ext T₁ (W.space 0 b)) F₁
    ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) (W.obj B 0 b))
  {OL L : M WS} {ON N₁ : M W₁} (L₁ : FactorFibre.{t, w} k OL L ON N₁)
  -- the fibre of the source of the family of the product and the exchange
  (i : M (W.space 0 c) ⥤ M WS) [i.Additive] [i.Linear k] [PreservesFiniteLimits i]
  [PreservesFiniteColimits i]
  (γ : Ext.{w} OL (i.obj ((Φ.pull (U.terminal.from (W.space 0 c))).obj U.O)) 1)
  (hγ : ∀ n, Function.Bijective (gysinClass i γ (N := W.obj (A ⊗ B) 0 c) (m := n) rfl))
  (G : M WS ⥤ M ((E.tensor.obj T).obj (W.space 0 b))) [G.Additive] [G.Linear k]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (θ : i ⋙ G ⟶ Φ.pull (W.mult 0 b c) ⋙ P₀.push)
  (hθ : ∀ v : ((E.ext (W.space b c) (W.space 0 b)).obj
      ((Φ.pull (U.terminal.from (W.space b c))).obj U.O)).obj
        ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
      (Φ.pull (W.mult 0 b c)).obj ((Φ.pull (U.terminal.from (W.space 0 c))).obj U.O), IsIso v →
    ∃ u : ((E.ext T (W.space 0 b)).obj X).obj ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
        G.obj OL, IsIso u ∧
      ((F₀.γ.mapExactFunctor ((E.ext T (W.space 0 b)).flip.obj _)).comp
        (Ext.mk₀ ((P₀.exchange.app _).app _)) (add_zero 1)).comp
        (Ext.mk₀ (P₀.push.map v)) (add_zero 1) =
      (Ext.mk₀ u).comp ((γ.mapExactFunctor G).comp (Ext.mk₀ (θ.app _)) (add_zero 1))
        (zero_add 1))
  (Ψ : ∀ n, Ext.{w} (G.obj L) (((E.ext T (W.space 0 b)).obj X').obj (W.obj B 0 b)) n)
  (hfibre : ∃ cls : Ext.{w} L (i.obj (W.obj (A ⊗ B) 0 c)) 1,
    (∀ n, (Ψ n).comp (P₀.cls (W.obj B 0 b)) (add_comm n 1) =
      ((cls.mapExactFunctor G).comp (Ext.mk₀ (θ.app _)) (add_zero 1)).comp
        ((W.psi A B 0 b c n).mapExactFunctor P₀.push) rfl) ∧
      Function.Bijective (fibreRestrict k i hγ cls))

include hθ hfibre in
/-- **The transport of a pair from an exchange of the fibres.** -/
theorem nonempty_pairTransport_of_exchange (hiota : IsIso (U.iota (W.space b c) (W.space 0 b)))
    (hcomp : IsIso ((Φ.compMap (W.mult 0 b c) (U.terminal.from (W.space 0 c)) (U.terminal.from _)
      (U.terminal.hom_ext _ _)).app U.O))
    (hB : Function.Bijective (bottom B b)) (hAB : Function.Bijective (bottom (A ⊗ B) c))
    (hP₀ : ∀ n, Function.Injective fun x : Ext.{w} (((E.ext _ _).obj X).obj
      ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
      (((E.ext _ _).obj X').obj (W.obj B 0 b)) n =>
        x.comp (P₀.cls (W.obj B 0 b)) (add_comm n 1))
    (hP₁ : ∀ n, Function.Injective fun x : Ext.{w} (((E.ext _ _).obj X).obj
      ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
      (((E.ext _ _).obj X').obj (W.obj B 0 b)) n =>
        x.comp (P₁.cls (W.obj B 0 b)) (add_comm n 1))
    (hL₁ : Function.Bijective L₁.restrict)
    (kunneth : F.obj A ⊗[k] F.obj B ≃ₗ[k] ∀ n, Ext.{w} ON N₁ n)
    (hmoved : Function.Injective fun x : ∀ n, Ext.{w} OL L n =>
      gradedComp (gradedMap G x) Ψ)
    (hproducts : ∀ u : ((E.ext T (W.space 0 b)).obj X).obj
        ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶ G.obj OL, IsIso u →
      ∀ (x : F.obj A) (y : F.obj B) (ξ : ∀ n, Ext.{w} OL L n),
        L₁.restrict ξ = kunneth (x ⊗ₜ y) →
          P₁.restrict (gradedPre u (gradedComp (gradedMap G ξ) Ψ)) ∈
          (TensorProduct.lift ((productClasses k (E.ext T₁ (W.space 0 b)) X₁ X₁' _ _).compl₂
            (bottom B b)) ∘ₗ source.rTensor (F.obj B)).range) :
    Nonempty (PairTransport (factorTransport k F₀ F₁ h₁ source)
      (W.bottomBox k bottom A B b c) (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)) := by
  let v := inv (U.iota (W.space b c) (W.space 0 b)) ≫
    (Φ.compMap (W.mult 0 b c) (U.terminal.from (W.space 0 c)) (U.terminal.from _)
      (U.terminal.hom_ext _ _)).app U.O
  obtain ⟨cls, hΨ, hL₀⟩ := hfibre
  obtain ⟨u, hu, huv⟩ := hθ v inferInstance
  exact W.nonempty_pairTransport_of_moved F₀ F₁ h₁ source P₀ P₁
    { push := i, γ := γ, gysin_bijective := hγ, cls := cls } L₁ G θ
    (fun n => bijective_gysinClass_of_precomp P₀.push _ _ u v huv rfl (P₀.gysin_bijective n))
    Ψ hΨ u v (IsIso.hom_inv_id_assoc _ _) huv hiota hB hAB hP₀ hP₁ hL₀ hL₁ kunneth
    (fun x y hxy => hmoved (by
      have h' := congrArg (gradedPre (inv u)) hxy
      simpa [gradedPre_gradedPre, gradedPre_id] using h'))
    (hproducts u hu)

end LanglandsSatake.PairingWindows

end
