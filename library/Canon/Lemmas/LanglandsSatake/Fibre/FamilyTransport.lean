import Canon.Lemmas.LanglandsSatake.Fibre.FamilyRestriction
import Canon.Lemmas.LanglandsSatake.Fibre.PairTransport

/-!
# Transports of pairs from two fibres of a family

A fibre of the family of one object gives the restriction of classes by the class of the fibre and
the Gysin map; a fibre of the family of pairs over it gives the restriction of products.  When the
special fibre is the classes on windows, two fibres of the family of a pair and a space of classes
restricting into the classes of both give the transport of the pair, the bottom classes of the
second object being all its classes.

## Main definitions

* `LanglandsSatake.productClasses`: the products of families of classes.
* `LanglandsSatake.FactorFibre`: a fibre of the family of one object.
* `LanglandsSatake.ProductFibre`: a fibre of the family of pairs over one of the first object.
* `LanglandsSatake.ProductFibre.ofCuts`: a fibre of the family of pairs from classes of cuts.
* `LanglandsSatake.factorTransport`: the transport data of one object from two fibres.

## Main results

* `LanglandsSatake.ProductFibre.restrict_comp_productClasses`: restrictions of products.
* `LanglandsSatake.ProductFibre.restrict_moved`: restrictions of classes moved along the family.
* `LanglandsSatake.PairingWindows.nonempty_pairTransport`: the transport of a pair on windows.
* `LanglandsSatake.PairingWindows.moved_mem_range_pair`: classes moved along the family restrict at
  the special fibre into the classes of the pair.
* `LanglandsSatake.mem_range_of_products`: classes moved from products are products.
-/

noncomputable section

universe t w v v₀ v₁ v₁' v₂ v' v'' u u₀ u₁ u₁' u₂ u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

section Fibres

variable (k : Type t) [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] {C₁₀ : Type u₁'} [Category.{v₁'} C₁₀] [Abelian C₁₀] [Linear k C₁₀]
  [HasExt.{w} C₁₀] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w} C₂]
  {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  {D₀ : Type u₀} [Category.{v₀} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]

/-- A fibre of a family: the direct image from it, the class of the source with bijective Gysin
maps and the class of the fibre of the module. -/
structure FactorFibre (X X' : C₁) (X₀ X₀' : C₁₀) where
  /-- The direct image. -/
  push : C₁₀ ⥤ C₁
  [additive : push.Additive]
  [linear : push.Linear k]
  [leftExact : PreservesFiniteLimits push]
  [rightExact : PreservesFiniteColimits push]
  /-- The class of the fibre of the source. -/
  γ : Ext.{w} X (push.obj X₀) 1
  gysin_bijective : ∀ n, Function.Bijective (gysinClass push γ (N := X₀') (m := n) rfl)
  /-- The class of the fibre of the module. -/
  cls : Ext.{w} X' (push.obj X₀') 1

section

variable {X X' : C₁} {X₀ X₀' : C₁₀} (F : FactorFibre.{t, w} k X X' X₀ X₀')

instance : F.push.Additive := F.additive

instance : F.push.Linear k := F.linear

instance : PreservesFiniteLimits F.push := F.leftExact

instance : PreservesFiniteColimits F.push := F.rightExact

end

variable {k} in
/-- The restriction to a fibre. -/
def FactorFibre.restrict {X X' : C₁} {X₀ X₀' : C₁₀} (F : FactorFibre.{t, w} k X X' X₀ X₀') :
    (∀ n, Ext.{w} X X' n) →ₗ[k] ∀ n, Ext.{w} X₀ X₀' n :=
  fibreRestrict k F.push F.gysin_bijective F.cls

/-- The transport data of one object from two fibres of its family, onto at the generic one, with
the classes `source` of the object there. -/
def factorTransport {C₁₁ : Type u₁'} [Category.{v₁'} C₁₁] [Abelian C₁₁] [Linear k C₁₁]
    [HasExt.{w} C₁₁] {X X' : C₁} {X₀ X₀' : C₁₀} {X₁ X₁' : C₁₁}
    (F₀ : FactorFibre.{t, w} k X X' X₀ X₀') (F₁ : FactorFibre.{t, w} k X X' X₁ X₁')
    (h₁ : ∀ n, Function.Surjective fun x : Ext.{w} X X' n => x.comp F₁.cls (add_comm n 1))
    {H : Type*} [AddCommGroup H] [Module k H] (source : H →ₗ[k] ∀ n, Ext.{w} X₁ X₁' n) :
    FactorTransport.{t, w} k H (∀ n, Ext.{w} X₀ X₀' n) where
  classes := ModuleCat.of k (∀ n, Ext.{w} X X' n)
  generic := ModuleCat.of k (∀ n, Ext.{w} X₁ X₁' n)
  res₀ := F₀.restrict
  res₁ := F₁.restrict
  res₁_surjective := surjective_fibreRestrict k F₁.push F₁.gysin_bijective F₁.cls h₁
  source := source

variable (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]

/-- The products of families of classes in the two variables of an exact bifunctor. -/
def productClasses (X X' : C₁) (Y Y' : C₂) : (∀ n, Ext.{w} X X' n) →ₗ[k]
    (∀ n, Ext.{w} Y Y' n) →ₗ[k] ∀ n, Ext.{w} ((B.obj X).obj Y) ((B.obj X').obj Y') n :=
  LinearMap.mk₂ k (fun a b => gradedComp (gradedMap (B.flip.obj Y) a) (gradedMap (B.obj X') b))
    (fun a a' b => by rw [gradedMap_add, add_gradedComp])
    (fun r a b => by rw [gradedMap_smul, smul_gradedComp])
    (fun a b b' => by rw [gradedMap_add, gradedComp_add])
    (fun r a b => by rw [gradedMap_smul, gradedComp_smul])

variable (B₀ : C₁₀ ⥤ C₂ ⥤ D₀) [∀ X, (B₀.obj X).Additive] [∀ X, (B₀.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B₀.obj X)] [∀ X, PreservesFiniteColimits (B₀.obj X)]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)]

/-- A fibre of the family of pairs over a fibre of the first object: the direct image exchanged
with the products, and classes of the fibre which the products carry. -/
structure ProductFibre {X X' : C₁} {X₀ X₀' : C₁₀} (F : FactorFibre.{t, w} k X X' X₀ X₀')
    (Y Y' : C₂) where
  /-- The direct image. -/
  push : D₀ ⥤ D
  [additive : push.Additive]
  [linear : push.Linear k]
  [leftExact : PreservesFiniteLimits push]
  [rightExact : PreservesFiniteColimits push]
  /-- The exchange of direct images and products. -/
  exchange : F.push ⋙ B ⟶ B₀ ⋙ (Functor.whiskeringRight C₂ D₀ D).obj push
  gysin_bijective : ∀ n, Function.Bijective (gysinClass push
    ((F.γ.mapExactFunctor (B.flip.obj Y)).comp (Ext.mk₀ ((exchange.app X₀).app Y)) (add_zero 1))
    (N := (B₀.obj X₀').obj Y') (m := n) rfl)
  /-- The class of the fibre of a product. -/
  cls : ∀ Y, Ext.{w} ((B.obj X').obj Y) (push.obj ((B₀.obj X₀').obj Y)) 1
  carry : ∀ (n : ℕ) (a : Ext.{w} X X' n),
    ((a.comp F.cls rfl).mapExactFunctor (B.flip.obj Y)).comp
        (Ext.mk₀ ((exchange.app X₀').app Y)) (add_zero (n + 1)) =
      (a.mapExactFunctor (B.flip.obj Y)).comp (cls Y) rfl
  sign : ∀ b : ∀ n, Ext.{w} Y Y' n,
    gradedComp (gradedMap (B.obj X') b) (gradedSingle (cls Y')) =
      gradedComp (gradedSingle (cls Y))
        (gradedMap push (gradedMap (B₀.obj X₀') (signedClasses k Y Y' b)))

variable {k B B₀} {X X' : C₁} {X₀ X₀' : C₁₀} {F : FactorFibre.{t, w} k X X' X₀ X₀'} {Y Y' : C₂}
  (P : ProductFibre.{t, w} k B B₀ F Y Y')

instance : P.push.Additive := P.additive

instance : P.push.Linear k := P.linear

instance : PreservesFiniteLimits P.push := P.leftExact

instance : PreservesFiniteColimits P.push := P.rightExact

/-- The restriction to a fibre of the family of pairs. -/
def ProductFibre.restrict : (∀ n, Ext.{w} ((B.obj X).obj Y) ((B.obj X').obj Y') n) →ₗ[k]
    ∀ n, Ext.{w} ((B₀.obj X₀).obj Y) ((B₀.obj X₀').obj Y') n :=
  fibreRestrict k P.push P.gysin_bijective (P.cls Y')

/-- **The restriction of products is the product of the restriction**, with signs. -/
theorem ProductFibre.restrict_comp_productClasses [EnoughInjectives C₁₀] [EnoughInjectives C₂] :
    P.restrict ∘ₗ TensorProduct.lift (productClasses k B X X' Y Y') =
      TensorProduct.lift (productClasses k B₀ X₀ X₀' Y Y') ∘ₗ
        TensorProduct.map F.restrict (signedClasses k Y Y').toLinearMap :=
  fibreRestrict_comp_lift F.push P.push B B₀ P.exchange F.gysin_bijective P.gysin_bijective rfl
    F.cls P.cls P.carry P.sign _ _ (fun _ _ => rfl) (fun _ _ => rfl)

/-- The same with the classes of the second factor read through a map. -/
theorem ProductFibre.restrict_comp_lift [EnoughInjectives C₁₀] [EnoughInjectives C₂] {H : Type*}
    [AddCommGroup H] [Module k H] (f : H →ₗ[k] ∀ n, Ext.{w} Y Y' n) (σ : H ≃ₗ[k] H)
    (hσ : ∀ y, f (σ y) = signedClasses k Y Y' (f y)) :
    P.restrict ∘ₗ TensorProduct.lift ((productClasses k B X X' Y Y').compl₂ f) =
      TensorProduct.lift ((productClasses k B₀ X₀ X₀' Y Y').compl₂ f) ∘ₗ
        TensorProduct.map F.restrict σ.toLinearMap :=
  TensorProduct.ext' fun a y => by
    have h := LinearMap.congr_fun P.restrict_comp_productClasses (a ⊗ₜ f y)
    simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, TensorProduct.map_tmul,
      LinearMap.compl₂_apply, LinearEquiv.coe_coe] at h ⊢
    rw [hσ]
    exact h

omit [∀ X, (B.obj X).Linear k] [∀ Y, (B.flip.obj Y).Linear k] [∀ X, (B₀.obj X).Linear k]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)] in
/-- The restriction of a pair is injective when following by the class of the fibre is. -/
theorem ProductFibre.injective_restrict
    (h : ∀ n, Function.Injective fun x : Ext.{w} ((B.obj X).obj Y) ((B.obj X').obj Y') n =>
      x.comp (P.cls Y') (add_comm n 1)) : Function.Injective P.restrict :=
  injective_fibreRestrict k P.push P.gysin_bijective (P.cls Y') h

section Moved

variable {CL : Type u₁} [Category.{v₁} CL] [Abelian CL] [Linear k CL] [HasExt.{w} CL]
  {CL₀ : Type u₁'} [Category.{v₁'} CL₀] [Abelian CL₀] [Linear k CL₀] [HasExt.{w} CL₀]
  [EnoughInjectives CL₀] {OL L : CL} {OL₀ L₀ : CL₀}
  (Lf : FactorFibre.{t, w} k OL L OL₀ L₀)
  (G : CL ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (G₀ : CL₀ ⥤ D₀) [G₀.Additive] [PreservesFiniteLimits G₀] [PreservesFiniteColimits G₀]
  (θ : Lf.push ⋙ G ⟶ G₀ ⋙ P.push)
  (hγ : ∀ n, Function.Bijective (gysinClass P.push
    ((Lf.γ.mapExactFunctor G).comp (Ext.mk₀ (θ.app OL₀)) (add_zero 1))
    (N := (B₀.obj X₀').obj Y') (m := n) rfl))
  (Ψ : ∀ n, Ext.{w} (G.obj L) ((B.obj X').obj Y') n)
  (ψ : ∀ n, Ext.{w} (G₀.obj L₀) ((B₀.obj X₀').obj Y') n)
  (hΨ : ∀ n, (Ψ n).comp (P.cls Y') (add_comm n 1) =
    ((Lf.cls.mapExactFunctor G).comp (Ext.mk₀ (θ.app L₀)) (add_zero 1)).comp
      ((ψ n).mapExactFunctor P.push) rfl)
  (u : (B.obj X).obj Y ⟶ G.obj OL) (v : (B₀.obj X₀).obj Y ⟶ G₀.obj OL₀)
  (huv : ((F.γ.mapExactFunctor (B.flip.obj Y)).comp
        (Ext.mk₀ ((P.exchange.app X₀).app Y)) (add_zero 1)).comp
        (Ext.mk₀ (P.push.map v)) (add_zero 1) =
      (Ext.mk₀ u).comp ((Lf.γ.mapExactFunctor G).comp (Ext.mk₀ (θ.app OL₀)) (add_zero 1))
        (zero_add 1))

omit [∀ X, (B.obj X).Linear k] [∀ Y, (B.flip.obj Y).Linear k] [∀ X, (B₀.obj X).Linear k]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)] in
include hγ hΨ huv in
/-- **Moved classes restrict to moved restrictions**: when the family moving the classes of `L`
into those of the family of pairs is, at the fibre, one moving the classes of the fibre of `L`. -/
theorem ProductFibre.restrict_moved (x : ∀ n, Ext.{w} OL L n) :
    P.restrict (gradedPre u (gradedComp (gradedMap G x) Ψ)) =
      gradedPre v (gradedComp (gradedMap G₀ (Lf.restrict x)) ψ) :=
  (fibreRestrict_gradedPre k P.push hγ P.gysin_bijective u v huv (P.cls Y') _).trans
    (congrArg (gradedPre v) (fibreRestrict_gradedMap_comp k P.push Lf.push G G₀ θ Lf.gysin_bijective
      hγ rfl Ψ ψ (P.cls Y') Lf.cls hΨ x))

end Moved

section Cut

variable [EnoughInjectives C₂]
  {P₁ P₂ C : C₁ ⥤ C₁} {i : P₁ ⟶ P₂} {p : P₂ ⟶ 𝟭 C₁} {z : ∀ K, i.app K ≫ p.app K = 0}
  (hP : ∀ K, (ShortComplex.mk (i.app K) (p.app K) (z K)).ShortExact) (π : P₁ ⟶ C)
  {Q₁ Q₂ C' : D ⥤ D} [Q₁.Additive] [Q₂.Additive] [PreservesFiniteLimits Q₁]
  [PreservesFiniteLimits Q₂] [PreservesFiniteColimits Q₁] [PreservesFiniteColimits Q₂]
  {i' : Q₁ ⟶ Q₂} {p' : Q₂ ⟶ 𝟭 D} {z' : ∀ K, i'.app K ≫ p'.app K = 0}
  (hQ : ∀ K, (ShortComplex.mk (i'.app K) (p'.app K) (z' K)).ShortExact) (π' : Q₁ ⟶ C')

/-- A fibre of the family of pairs from the cuts: the products carry the cuts of classes out of
the source, by `t`, and `τ` is the fibre of the cut of a product. -/
def ProductFibre.ofCuts [(B.obj X' ⋙ C').Additive] [PreservesFiniteLimits (B.obj X' ⋙ C')]
    [PreservesFiniteColimits (B.obj X' ⋙ C')] (j : D₀ ⥤ D) [j.Additive] [j.Linear k] [PreservesFiniteLimits j]
    [PreservesFiniteColimits j] (ξ : F.push ⋙ B ⟶ B₀ ⋙ (Functor.whiskeringRight C₂ D₀ D).obj j)
    (hγ : ∀ n, Function.Bijective (gysinClass j
      ((F.γ.mapExactFunctor (B.flip.obj Y)).comp (Ext.mk₀ ((ξ.app X₀).app Y)) (add_zero 1))
      (N := (B₀.obj X₀').obj Y') (m := n) rfl))
    (θ₁ : C.obj X' ⟶ F.push.obj X₀')
    (hF : F.cls = (cutClass hP π X').comp (Ext.mk₀ θ₁) (add_zero 1))
    (t : (B.obj (C.obj X')).obj Y ⟶ C'.obj ((B.obj X').obj Y))
    (τ : B.obj X' ⋙ C' ⟶ B₀.obj X₀' ⋙ j)
    (hτ : t ≫ τ.app Y = (B.flip.obj Y).map θ₁ ≫ (ξ.app X₀').app Y)
    (ht : ∀ (n : ℕ) (a : Ext.{w} X X' n),
      ((a.comp (cutClass hP π X') rfl).mapExactFunctor (B.flip.obj Y)).comp (Ext.mk₀ t)
          (add_zero (n + 1)) =
        (a.mapExactFunctor (B.flip.obj Y)).comp (cutClass hQ π' ((B.obj X').obj Y)) rfl) :
    ProductFibre.{t, w} k B B₀ F Y Y' where
  push := j
  exchange := ξ
  gysin_bijective := hγ
  cls Y := (cutClass hQ π' ((B.obj X').obj Y)).comp (Ext.mk₀ (τ.app Y)) (add_zero 1)
  carry n a := by
    rw [hF]
    exact carry_cutClass B B₀ ξ hP π hQ π' τ θ₁ t hτ ht n a
  sign := sign_cutClass B B₀ hQ π' τ

end Cut

end Fibres

namespace PairingWindows

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''} [Category.{v''} C]
  [MonoidalCategory C] (W : PairingWindows U C) {k : Type t} [Field k] [∀ P, Linear k (M P)]
  [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{t} k} {bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b} {A B : C} {b c : ℕ}
  {T T₁ : V} {X X' : M T} {X₁ X₁' : M T₁}
  (F₀ : FactorFibre.{t, w} k X X' ((Φ.pull (U.terminal.from (W.space b c))).obj U.O)
    (W.obj A b c)) (F₁ : FactorFibre.{t, w} k X X' X₁ X₁')
  (h₁ : ∀ n, Function.Surjective fun x : Ext.{w} X X' n => x.comp F₁.cls (add_comm n 1))
  (source : F.obj A →ₗ[k] ∀ n, Ext.{w} X₁ X₁' n)

/-- **The transport of a pair on windows** from a fibre at the special parameter and a generic
one of the family of pairs. -/
theorem nonempty_pairTransport
    (P₀ : ProductFibre.{t, w} k (E.ext T (W.space 0 b)) (E.ext (W.space b c) (W.space 0 b)) F₀
      ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) (W.obj B 0 b))
    (P₁ : ProductFibre.{t, w} k (E.ext T (W.space 0 b)) (E.ext T₁ (W.space 0 b)) F₁
      ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) (W.obj B 0 b))
    (hiota : IsIso (U.iota (W.space b c) (W.space 0 b)))
    (hbottom : Function.Bijective (bottom B b))
    (hP₀ : ∀ n, Function.Injective fun x : Ext.{w} (((E.ext _ _).obj X).obj
      ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
      (((E.ext _ _).obj X').obj (W.obj B 0 b)) n =>
        x.comp (P₀.cls (W.obj B 0 b)) (add_comm n 1))
    (hP₁ : ∀ n, Function.Injective fun x : Ext.{w} (((E.ext _ _).obj X).obj
      ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
      (((E.ext _ _).obj X').obj (W.obj B 0 b)) n =>
        x.comp (P₁.cls (W.obj B 0 b)) (add_comm n 1))
    (family : F.obj (A ⊗ B) →ₗ[k] ∀ n, Ext.{w}
      (((E.ext _ _).obj X).obj ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O))
      (((E.ext _ _).obj X').obj (W.obj B 0 b)) n)
    (hfamily : Function.Injective family)
    (hmem₀ : ∀ x, gradedPre (U.iota _ _) (P₀.restrict (family x)) ∈
      (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c).range)
    (hmem₁ : ∀ x, P₁.restrict (family x) ∈
      (TensorProduct.lift ((productClasses k (E.ext T₁ (W.space 0 b)) X₁ X₁' _ _).compl₂
        (bottom B b)) ∘ₗ source.rTensor (F.obj B)).range)
    (hfinrank : Module.finrank k (F.obj A ⊗[k] F.obj B) ≤ Module.finrank k (F.obj (A ⊗ B))) :
    Nonempty (PairTransport (factorTransport k F₀ F₁ h₁ source)
      (W.bottomBox k bottom A B b c) (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c)) := by
  let iota : (∀ n, Ext.{w} (((E.ext (W.space b c) (W.space 0 b)).obj _).obj _) _ n) →ₗ[k]
      W.cl₂ k A B 0 b c :=
    { toFun := gradedPre (U.iota _ _)
      map_add' := fun y y' => gradedPre_add _ y y'
      map_smul' := fun r y => gradedPre_smul r _ y }
  have hinj : Function.Injective iota := fun y y' h => by
    have := congrArg (gradedPre (inv (U.iota (W.space b c) (W.space 0 b)))) h
    simpa [iota, gradedPre_gradedPre, gradedPre_id] using this
  let e := LinearEquiv.ofBijective (bottom B b) hbottom
  let σ := e ≪≫ₗ signedClasses k _ _ ≪≫ₗ e.symm
  have hσ : ∀ y, bottom B b (σ y) = signedClasses k _ _ (bottom B b y) := fun y =>
    e.apply_symm_apply _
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
           family_injective := hfamily
           family_mem₀ := hmem₀
           family_mem₁ := hmem₁
           finrank_le := hfinrank }⟩

section Moved

variable {WS : V} {O_L L : M WS}
  (Lf : FactorFibre.{t, w} k O_L L ((Φ.pull (U.terminal.from (W.space 0 c))).obj U.O)
    (W.obj (A ⊗ B) 0 c))
  (P₀ : ProductFibre.{t, w} k (E.ext T (W.space 0 b)) (E.ext (W.space b c) (W.space 0 b)) F₀
    ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) (W.obj B 0 b))
  (G : M WS ⥤ M ((E.tensor.obj T).obj (W.space 0 b))) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G]
  (θ₀ : Lf.push ⋙ G ⟶ Φ.pull (W.mult 0 b c) ⋙ P₀.push)
  (hγ : ∀ n, Function.Bijective (gysinClass P₀.push
    ((Lf.γ.mapExactFunctor G).comp (Ext.mk₀ (θ₀.app _)) (add_zero 1))
    (N := ((E.ext (W.space b c) (W.space 0 b)).obj (W.obj A b c)).obj (W.obj B 0 b)) (m := n) rfl))
  (Ψ : ∀ n, Ext.{w} (G.obj L) (((E.ext T (W.space 0 b)).obj X').obj (W.obj B 0 b)) n)
  (hΨ : ∀ n, (Ψ n).comp (P₀.cls (W.obj B 0 b)) (add_comm n 1) =
    ((Lf.cls.mapExactFunctor G).comp (Ext.mk₀ (θ₀.app _)) (add_zero 1)).comp
      ((W.psi A B 0 b c n).mapExactFunctor P₀.push) rfl)
  (u : ((E.ext T (W.space 0 b)).obj X).obj ((Φ.pull (U.terminal.from (W.space 0 b))).obj U.O) ⟶
    G.obj O_L)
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
      (Ext.mk₀ u).comp ((Lf.γ.mapExactFunctor G).comp (Ext.mk₀ (θ₀.app _)) (add_zero 1))
        (zero_add 1))

omit [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)] in
include hγ hΨ hv huv in
/-- **Classes moved along the family restrict into the classes of the pair** at the special fibre,
when the bottom classes of the product are all classes there. -/
theorem moved_mem_range_pair (hbottom : Function.Surjective (bottom (A ⊗ B) c))
    (x : ∀ n, Ext.{w} O_L L n) :
    gradedPre (U.iota _ _) (P₀.restrict (gradedPre u (gradedComp (gradedMap G x) Ψ))) ∈
      (W.pair k A B 0 b c ∘ₗ bottom (A ⊗ B) c).range := by
  obtain ⟨z, hz⟩ := hbottom (Lf.restrict x)
  refine ⟨z, ?_⟩
  rw [P₀.restrict_moved Lf G (Φ.pull (W.mult 0 b c)) θ₀ hγ Ψ (W.psi A B 0 b c) hΨ u v huv,
    gradedPre_gradedPre, hv,
    ← gradedPre_gradedComp, LinearMap.comp_apply, hz]
  rfl

end Moved

end PairingWindows

/-- Classes moved from products of classes are products: where moving carries products to products
of the sources, moved classes lie in the image of the latter as soon as products span. -/
theorem mem_range_of_products {K : Type*} [CommRing K] {HA HB Q Z P : Type*} [AddCommGroup HA]
    [Module K HA] [AddCommGroup HB] [Module K HB] [AddCommGroup Q] [Module K Q] [AddCommGroup Z]
    [Module K Z] [AddCommGroup P] [Module K P] (box : HA ⊗[K] HB →ₗ[K] Z)
    (hbox : Function.Surjective box) (box₁ : Q ⊗[K] HB →ₗ[K] P) (source : HA →ₗ[K] Q)
    (moved : Z →ₗ[K] P) (h : ∀ x y, moved (box (x ⊗ₜ y)) ∈ (box₁ ∘ₗ source.rTensor HB).range)
    (z : Z) : moved z ∈ (box₁ ∘ₗ source.rTensor HB).range := by
  obtain ⟨w, rfl⟩ := hbox z
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => exact h x y
  | add a b ha hb => simpa only [map_add] using add_mem ha hb

end LanglandsSatake

end
