/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransport

/-!
# The readings of the transport of a pair from the family of its product

In the setting of the transport of a pair from moved classes, the classes of the family of a class
`x` of the product read at the special fibre as the pairing of the bottom class of `x` and at the
generic one as products of the tensor that the moved classes give there.

## Main results

* `LanglandsSatake.PairingWindows.exists_pairTransport_readings`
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
  {T T₁ WS : V} {X X' : M T} {X₁ X₁' : M T₁}
  (F₀ : FactorFibre.{t, w} k X X' ((Φ.pull (U.terminal.from (W.space b c))).obj U.O)
    (W.obj A b c)) (F₁ : FactorFibre.{t, w} k X X' X₁ X₁')
  (h₁ : ∀ n, Function.Surjective fun x : Ext.{w} X X' n => x.comp F₁.cls (add_comm n 1))
  (source : F.obj A →ₗ[k] ∀ n, Ext.{w} X₁ X₁' n)
  (P₀ : ProductFibre.{t, w} k (E.ext T (W.space 0 b)) (E.ext (W.space b c) (W.space 0 b)) F₀
    ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) (W.obj B 0 b))
  (P₁ : ProductFibre.{t, w} k (E.ext T (W.space 0 b)) (E.ext T₁ (W.space 0 b)) F₁
    ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) (W.obj B 0 b))
  {OL L : M WS} (L₀ : FactorFibre.{t, w} k OL L
    ((Φ.pull (U.terminal.from (W.space 0 c))).obj U.O) (W.obj (A ⊗ B) 0 c))
  (G : M WS ⥤ M ((E.tensor.obj T).obj (W.space 0 b))) [G.Additive] [G.Linear k]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (θ₀ : L₀.push ⋙ G ⟶ Φ.pull (W.mult 0 b c) ⋙ P₀.push)
  (hγ : ∀ n, Function.Bijective (gysinClass P₀.push
    ((L₀.γ.mapExactFunctor G).comp (Ext.mk₀ (θ₀.app _)) (add_zero 1))
    (N := ((E.ext (W.space b c) (W.space 0 b)).obj (W.obj A b c)).obj (W.obj B 0 b)) (m := n) rfl))
  (Ψ : ∀ n, Ext.{w} (G.obj L) (((E.ext T (W.space 0 b)).obj X').obj (W.obj B 0 b)) n)
  (hΨ : ∀ n, (Ψ n).comp (P₀.cls (W.obj B 0 b)) (add_comm n 1) =
    ((L₀.cls.mapExactFunctor G).comp (Ext.mk₀ (θ₀.app _)) (add_zero 1)).comp
      ((W.psi A B 0 b c n).mapExactFunctor P₀.push) rfl)
  (u : ((E.ext T (W.space 0 b)).obj X).obj ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
    G.obj OL)
  (v : ((E.ext (W.space b c) (W.space 0 b)).obj
      ((Φ.pull (U.terminal.from (W.space b c))).obj U.O)).obj
        ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
    (Φ.pull (W.mult 0 b c)).obj ((Φ.pull (U.terminal.from (W.space 0 c))).obj U.O))
  (hv : U.iota (W.space b c) (W.space 0 b) ≫ v =
    (Φ.compMap (W.mult 0 b c) (U.terminal.from _) (U.terminal.from _)
      (U.terminal.hom_ext _ _)).app U.O)
  (huv : ((F₀.γ.mapExactFunctor ((E.ext T (W.space 0 b)).flip.obj _)).comp
        (Ext.mk₀ ((P₀.exchange.app _).app _)) (add_zero 1)).comp
        (Ext.mk₀ (P₀.push.map v)) (add_zero 1) =
      (Ext.mk₀ u).comp ((L₀.γ.mapExactFunctor G).comp (Ext.mk₀ (θ₀.app _)) (add_zero 1))
        (zero_add 1))

include hγ hΨ hv huv in
/-- **The transport of a pair with its two readings**: classes of the family of `x`, moved from
`e x`, read as the pairing of the bottom class of `x` at the special fibre and as the products of
`φ (κ (e x))` at the generic one. -/
theorem exists_pairTransport_readings (hiota : IsIso (U.iota (W.space b c) (W.space 0 b)))
    (hB : Function.Bijective (bottom B b))
    (hP₀ : ∀ n, Function.Injective fun x : Ext.{w} (((E.ext _ _).obj X).obj
      ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
      (((E.ext _ _).obj X').obj (W.obj B 0 b)) n =>
        x.comp (P₀.cls (W.obj B 0 b)) (add_comm n 1))
    (hP₁ : ∀ n, Function.Injective fun x : Ext.{w} (((E.ext _ _).obj X).obj
      ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
      (((E.ext _ _).obj X').obj (W.obj B 0 b)) n =>
        x.comp (P₁.cls (W.obj B 0 b)) (add_comm n 1))
    (e : F.obj (A ⊗ B) ≃ₗ[k] ∀ n, Ext.{w} OL L n)
    (he : ∀ x, L₀.restrict (e x) = bottom (A ⊗ B) c x)
    (hmoved : Function.Injective fun x => gradedPre u (gradedComp (gradedMap G x) Ψ))
    {Q : Type*} (κ : (∀ n, Ext.{w} OL L n) → Q) (φ : Q → F.obj A ⊗[k] F.obj B)
    (hproducts : ∀ ξ, P₁.restrict (gradedPre u (gradedComp (gradedMap G ξ) Ψ)) =
      TensorProduct.lift ((productClasses k (E.ext T₁ (W.space 0 b)) X₁ X₁' _ _).compl₂
        (bottom B b)) (source.rTensor (F.obj B) (φ (κ ξ))))
    (hfinrank : Module.finrank k (F.obj A ⊗[k] F.obj B) ≤ Module.finrank k (F.obj (A ⊗ B))) :
    ∃ S : PairTransport (factorTransport k F₀ F₁ h₁ source)
        (W.bottomBox k bottom A B b c) (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c),
      (∀ x, S.res₀ (S.family x) = W.pair k A B 0 b c (bottom (A ⊗ B) c x)) ∧
        ∀ x, S.res₁ (S.family x) = S.box₁ (source.rTensor (F.obj B) (φ (κ (e x)))) := by
  let moved : (∀ n, Ext.{w} OL L n) →ₗ[k] _ :=
    { toFun := fun x => gradedPre u (gradedComp (gradedMap G x) Ψ)
      map_add' := fun x y => by rw [gradedMap_add, add_gradedComp, gradedPre_add]
      map_smul' := fun r x => by
        rw [gradedMap_smul, smul_gradedComp, gradedPre_smul]
        rfl }
  let family := moved ∘ₗ e.toLinearMap
  let iota : (∀ n, Ext.{w} (((E.ext (W.space b c) (W.space 0 b)).obj _).obj _) _ n) →ₗ[k]
      W.cl₂ k A B 0 b c :=
    { toFun := gradedPre (U.iota _ _)
      map_add' := fun y y' => gradedPre_add _ y y'
      map_smul' := fun r y => gradedPre_smul r _ y }
  have hinj : Function.Injective iota := fun y y' h => by
    have := congrArg (gradedPre (inv (U.iota (W.space b c) (W.space 0 b)))) h
    simpa [iota, gradedPre_gradedPre, gradedPre_id] using this
  have h₀ : ∀ x, iota (P₀.restrict (family x)) = W.pair k A B 0 b c (bottom (A ⊗ B) c x) :=
    fun x => by
      change gradedPre (U.iota _ _) (P₀.restrict (gradedPre u (gradedComp (gradedMap G (e x)) Ψ))) = _
      rw [P₀.restrict_moved L₀ G (Φ.pull (W.mult 0 b c)) θ₀ hγ Ψ (W.psi A B 0 b c) hΨ u v huv,
        gradedPre_gradedPre, hv, ← gradedPre_gradedComp, he]
      rfl
  let d := LinearEquiv.ofBijective (bottom B b) hB
  let σ := d ≪≫ₗ signedClasses k _ _ ≪≫ₗ d.symm
  have hσ : ∀ y, bottom B b (σ y) = signedClasses k _ _ (bottom B b y) := fun y =>
    d.apply_symm_apply _
  exact ⟨{ classes := ModuleCat.of k _
           generic := ModuleCat.of k _
           res₀ := iota ∘ₗ P₀.restrict
           res₁ := P₁.restrict
           res₀_injective := hinj.comp (P₀.injective_restrict hP₀)
           res₁_injective := P₁.injective_restrict hP₁
           box := TensorProduct.lift ((productClasses k (E.ext T _) X X' _ _).compl₂ (bottom B b))
           box₁ := TensorProduct.lift
             ((productClasses k (E.ext T₁ _) X₁ X₁' _ _).compl₂ (bottom B b))
           sign := σ
           res₀_box := TensorProduct.ext' fun a y => congrArg iota
             (LinearMap.congr_fun (P₀.restrict_comp_lift (bottom B b) σ hσ) (a ⊗ₜ y))
           res₁_box := P₁.restrict_comp_lift (bottom B b) σ hσ
           family := family
           family_injective := hmoved.comp e.injective
           family_mem₀ := fun x => ⟨x, (h₀ x).symm⟩
           family_mem₁ := fun x => ⟨φ (κ (e x)), (hproducts (e x)).symm⟩
           finrank_le := hfinrank }, h₀, fun x => hproducts (e x)⟩

end LanglandsSatake.PairingWindows

end
