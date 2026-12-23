import Canon.Lemmas.LanglandsSatake.Fibre.FamilyTransport

/-!
# The transport of a pair from the family of its product

Let the classes of a module `L` of the parameters be those of the product of `A` and `B` at the
special fibre and products of classes of `A` and `B` at a generic one, and let a family of classes
move them injectively to the classes of the family of pairs, compatibly with the pairing at the
special fibre and carrying products to products at the generic one.  Then the pair has a transport:
the moved classes are the classes of the family restricting to both fibres, and they have the
dimension of the product.

## Main results

* `LanglandsSatake.PairingWindows.nonempty_pairTransport_of_moved`: the transport of a pair.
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
  {OL L : M WS} (L₀ : FactorFibre.{t, w} k OL L
    ((Φ.pull (U.terminal.from (W.space 0 c))).obj U.O) (W.obj (A ⊗ B) 0 c))
  {ON N₁ : M W₁} (L₁ : FactorFibre.{t, w} k OL L ON N₁)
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
/-- **The transport of a pair from the family of its product.** -/
theorem nonempty_pairTransport_of_moved (hiota : IsIso (U.iota (W.space b c) (W.space 0 b)))
    (hB : Function.Bijective (bottom B b)) (hAB : Function.Bijective (bottom (A ⊗ B) c))
    (hP₀ : ∀ n, Function.Injective fun x : Ext.{w} (((E.ext _ _).obj X).obj
      ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
      (((E.ext _ _).obj X').obj (W.obj B 0 b)) n =>
        x.comp (P₀.cls (W.obj B 0 b)) (add_comm n 1))
    (hP₁ : ∀ n, Function.Injective fun x : Ext.{w} (((E.ext _ _).obj X).obj
      ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
      (((E.ext _ _).obj X').obj (W.obj B 0 b)) n =>
        x.comp (P₁.cls (W.obj B 0 b)) (add_comm n 1))
    (hL₀ : Function.Bijective L₀.restrict) (hL₁ : Function.Bijective L₁.restrict)
    (kunneth : F.obj A ⊗[k] F.obj B ≃ₗ[k] ∀ n, Ext.{w} ON N₁ n)
    (hmoved : Function.Injective fun x => gradedPre u (gradedComp (gradedMap G x) Ψ))
    (hproducts : ∀ (x : F.obj A) (y : F.obj B) (ξ : ∀ n, Ext.{w} OL L n),
      L₁.restrict ξ = kunneth (x ⊗ₜ y) →
        P₁.restrict (gradedPre u (gradedComp (gradedMap G ξ) Ψ)) ∈
          (TensorProduct.lift ((productClasses k (E.ext T₁ (W.space 0 b)) X₁ X₁' _ _).compl₂
            (bottom B b)) ∘ₗ source.rTensor (F.obj B)).range) :
    Nonempty (PairTransport (factorTransport k F₀ F₁ h₁ source)
      (W.bottomBox k bottom A B b c) (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)) := by
  let moved : (∀ n, Ext.{w} OL L n) →ₗ[k] _ :=
    { toFun := fun x => gradedPre u (gradedComp (gradedMap G x) Ψ)
      map_add' := fun x y => by rw [gradedMap_add, add_gradedComp, gradedPre_add]
      map_smul' := fun r x => by
        rw [gradedMap_smul, smul_gradedComp, gradedPre_smul]
        rfl }
  let e₀ := (LinearEquiv.ofBijective (bottom (A ⊗ B) c) hAB).trans
    (LinearEquiv.ofBijective _ hL₀).symm
  let e₁ := kunneth.trans (LinearEquiv.ofBijective _ hL₁).symm
  refine W.nonempty_pairTransport F₀ F₁ h₁ source P₀ P₁ hiota hB hP₀ hP₁
    (moved ∘ₗ e₀.toLinearMap) (hmoved.comp e₀.injective)
    (fun x => W.moved_mem_range_pair F₀ L₀ P₀ G θ₀ hγ Ψ hΨ u v hv huv hAB.2 (e₀ x))
    (fun x => ?_) ((e₁.trans e₀.symm).finrank_eq).le
  refine mem_range_of_products e₁.toLinearMap e₁.surjective _ source (P₁.restrict ∘ₗ moved)
    (fun a y => hproducts a y _ ?_) (e₀ x)
  exact (LinearEquiv.ofBijective _ hL₁).apply_symm_apply _

end LanglandsSatake.PairingWindows

end
