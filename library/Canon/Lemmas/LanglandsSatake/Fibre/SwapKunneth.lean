/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.SwapMovedClasses
import Canon.Lemmas.LanglandsSatake.Fibre.SwapSigns
import Canon.Lemmas.LanglandsSatake.Fibre.KunnethPushforward
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalFamilyDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.ChernCentral
import Canon.Lemmas.LanglandsSatake.Fibre.PushforwardTransport
import Canon.Lemmas.LanglandsSatake.Fibre.TensorSwap
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Pullback
import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer

/-!
# The exchange of the Künneth equivalences

Let `σ`, `σ'` be closed immersions of `X × Y` and `Y × X` and `t` an isomorphism of their targets
over the exchange of the factors.  If on the two modules the projections to the odd degrees exist,
one map of the direct images of `A ⊠ B` and `B ⊠ A` over `t` exchanges the Künneth equivalences of
the two, without sign, whatever fundamental families and isomorphisms of the sources these use.

## Main results

* `LanglandsSatake.exists_map_kunneth_exchange`: the map for formal data.
* `LanglandsSatake.exists_fundamentalFamily_exchange`: two fundamental families over `t` differ by
  a map of the structure modules.
* `LanglandsSatake.exists_swap_kunneth`: the exchange.
* `LanglandsSatake.symm_eq_comm_symm_of_exchange`, `LanglandsSatake.symm_movedBack_eq`: the same
  for the inverse equivalences, read on classes moved back.
-/

noncomputable section

universe t w w₁ w₂ v v' v₁ v₁' v₂ v₂' u u' u₁ u₁' u₂ u₂'

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison
open scoped TensorProduct

namespace LanglandsSatake

section Curry

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] {C : Type u}
  [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- An exchange of functors of pairs over the exchange of the arguments, curried. -/
def curryFlipExchangeIso (G : B × A ⥤ D) (H : A × B ⥤ C) (e : D ⥤ C)
    (κ : G ⋙ e ≅ CategoryTheory.Prod.swap B A ⋙ H) :
    Functor.curry.obj G ⋙ (Functor.whiskeringRight A D C).obj e ≅ (Functor.curry.obj H).flip :=
  NatIso.ofComponents
    (fun N => NatIso.ofComponents (fun M => κ.app (N, M)) fun {M M'} a => by
      simpa using κ.hom.naturality ((𝟙 N, a) : (N, M) ⟶ (N, M')))
    fun {N N'} b => by
      ext M
      simpa using κ.hom.naturality ((b, 𝟙 M) : (N, M) ⟶ (N', M))

/-- A symmetry of a curried functor of pairs, natural in both arguments, uncurried. -/
def curryUncurrySwapIso {E : Type u'} [Category.{v'} E] (T : A × A ⥤ E)
    (σ : ∀ M N, ((Functor.curry.obj T).obj M).obj N ≅ ((Functor.curry.obj T).obj N).obj M)
    (hl : ∀ {M M'} (φ : M ⟶ M') (N : A), ((Functor.curry.obj T).map φ).app N ≫ (σ M' N).hom =
      (σ M N).hom ≫ ((Functor.curry.obj T).obj N).map φ)
    (hr : ∀ {M M'} (N : A) (φ : M ⟶ M'), ((Functor.curry.obj T).obj N).map φ ≫ (σ N M').hom =
      (σ N M).hom ≫ ((Functor.curry.obj T).map φ).app N) :
    T ≅ CategoryTheory.Prod.swap A A ⋙ T :=
  NatIso.ofComponents (fun P => σ P.1 P.2) fun {P Q} g => by
    let G := Functor.curry.obj T
    have h : T.map g = (G.map g.1).app P.2 ≫ (G.obj Q.1).map g.2 := by
      change _ = T.map ((g.1, 𝟙 P.2) : P ⟶ (Q.1, P.2)) ≫ T.map ((𝟙 Q.1, g.2) : (Q.1, P.2) ⟶ Q)
      rw [← T.map_comp]
      exact congrArg T.map (Prod.ext (Category.comp_id g.1).symm (Category.id_comp g.2).symm)
    have h' : T.map ((CategoryTheory.Prod.swap A A).map g) =
        (G.obj P.2).map g.1 ≫ (G.map g.2).app Q.1 := by
      change _ = T.map ((𝟙 P.2, g.1) : (P.2, P.1) ⟶ (P.2, Q.1)) ≫
        T.map ((g.2, 𝟙 Q.1) : (P.2, Q.1) ⟶ (Q.2, Q.1))
      rw [← T.map_comp]
      exact congrArg T.map (Prod.ext (Category.id_comp g.2).symm (Category.comp_id g.1).symm)
    change T.map g ≫ (σ Q.1 Q.2).hom =
      (σ P.1 P.2).hom ≫ T.map ((CategoryTheory.Prod.swap A A).map g)
    rw [h, h', Category.assoc, hr Q.1 g.2, ← Category.assoc, hl g.1 P.2, Category.assoc]

/-- A natural isomorphism to a product of functors followed by a symmetric functor of pairs,
read over the exchange of the arguments. -/
def prodExchangeIso {E : Type u'} [Category.{v'} E] {Q : B × A ⥤ E} {r₁ : A ⥤ C} {r₂ : B ⥤ C}
    {q₁ : B ⥤ C} {q₂ : A ⥤ C} {T : C × C ⥤ E} (e : Q ≅ q₁.prod q₂ ⋙ T) (c₁ : q₁ ≅ r₂)
    (c₂ : q₂ ≅ r₁) (s : T ≅ CategoryTheory.Prod.swap C C ⋙ T) :
    Q ≅ CategoryTheory.Prod.swap B A ⋙ (r₁.prod r₂ ⋙ T) :=
  e ≪≫ Functor.isoWhiskerRight (NatIso.prod c₁ c₂) _ ≪≫ Functor.isoWhiskerLeft _ s

end Curry

section Products

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w} C₂] [EnoughInjectives C₂]
  {D : Type u} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w} D]
  {D' : Type u'} [Category.{v'} D'] [Abelian D'] [Linear k D'] [HasExt.{w} D']
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B' : C₂ ⥤ C₁ ⥤ D') [∀ X, (B'.obj X).Additive] [∀ X, (B'.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B'.obj X)] [∀ X, PreservesFiniteColimits (B'.obj X)]
  [∀ Y, (B'.flip.obj Y).Additive] [∀ Y, (B'.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B'.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B'.flip.obj Y)]
  (G : D' ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : B' ⋙ (Functor.whiskeringRight C₁ D' D).obj G ≅ B.flip)

/-- **The exchange of products of families without sign.** -/
theorem exists_exchange_productClasses {O₁ M : C₁} {O₂ N : C₂} (π : M ⟶ M) (π' : N ⟶ N)
    (hπ : ∀ (p : ℕ) (a : Ext.{w} O₁ M p),
      a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0)
    (hπ' : ∀ (q : ℕ) (b : Ext.{w} O₂ N q),
      b.comp (Ext.mk₀ π') (add_zero q) = if Odd q then b else 0) :
    ∃ w : (B.obj M).obj N ⟶ G.obj ((B'.obj N).obj M), ∀ a b,
      gradedPost (productClasses k B O₁ M O₂ N a b) w =
        gradedPre ((η.inv.app O₂).app O₁) (gradedMap G (productClasses k B' O₂ N O₁ M b a)) := by
  obtain ⟨w, hw⟩ := exists_exchange_map (k := k) B B' G η π π' hπ hπ'
  refine ⟨w, fun a b => funext fun n => ?_⟩
  simp only [productClasses, LinearMap.mk₂_apply, gradedPre, gradedPost, gradedMap, gradedComp_eq]
  rw [finset_sum_comp]
  refine Eq.trans ?_ (congrArg (fun z => (Ext.mk₀ _).comp z (zero_add n))
    (map_sum (G.mapExtAddHom ((B'.obj O₂).obj O₁) ((B'.obj N).obj M) n) _ _)).symm
  rw [comp_finset_sum]
  refine Finset.sum_nbij' Prod.swap Prod.swap (fun x hx => ?_) (fun x hx => ?_)
    (fun x _ => x.swap_swap) (fun x _ => x.swap_swap) fun x hx => ?_
  · exact Finset.HasAntidiagonal.mem_antidiagonal.2 (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      dsimp only [Prod.fst_swap, Prod.snd_swap]
      omega)
  · exact Finset.HasAntidiagonal.mem_antidiagonal.2 (by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      dsimp only [Prod.fst_swap, Prod.snd_swap]
      omega)
  · have h : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have h' : x.2 + x.1 = n := by omega
    simp only [compIn, Prod.fst_swap, Prod.snd_swap, dif_pos h, dif_pos h']
    exact hw h h' (a x.1) (b x.2)

end Products

section Moved

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  {C' : Type u₁'} [Category.{v₁'} C'] [Abelian C'] [EnoughInjectives C'] [HasExt.{w} C']
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w} D]
  {D' : Type u₂'} [Category.{v₂'} D'] [Abelian D'] [HasExt.{w} D']
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (F' : C' ⥤ D') [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  (G : C' ⥤ C) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (T : D' ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  (ν : F' ⋙ T ≅ G ⋙ F) {O M : C} {O' M' : C'} {OW : D} {OW' : D'} (v : OW ⟶ T.obj OW')
  (γ : ∀ c, Ext.{w} OW (F.obj O) c) (γ' : ∀ c, Ext.{w} OW' (F'.obj O') c)
  (δ : O ≅ G.obj O') (w₁ : M ⟶ G.obj M')
  (hcentral : ∀ a : O ⟶ O, ∃ θ : 𝟭 C ⟶ 𝟭 C, θ.app O = a)
  (hψ : ∃ ψ : O ⟶ G.obj O',
    gradedPre v (gradedPost (gradedMap T γ') (ν.hom.app O')) = gradedPost γ (F.map ψ))

include hcentral hψ in
/-- **The map that carries Gysin classes to moved Gysin classes.** The mismatch of the two families
acts through an endomorphism of the identity. -/
theorem exists_map_gysin_exchange : ∃ w₀ : F.obj M ⟶ T.obj (F'.obj M'),
    ∀ (z : ∀ l, Ext.{w} O M l) (z' : ∀ l, Ext.{w} O' M' l),
      gradedPost z w₁ = gradedPre δ.hom (gradedMap G z') →
        gradedPost (gradedComp γ (gradedMap F z)) w₀ =
          gradedPre v (gradedMap T (gradedComp γ' (gradedMap F' z'))) := by
  obtain ⟨ψ, hψ⟩ := hψ
  obtain ⟨θ, hθ⟩ := hcentral (ψ ≫ δ.inv)
  refine ⟨F.map (w₁ ≫ θ.app (G.obj M')) ≫ ν.inv.app M', fun z z' h => ?_⟩
  have hψ' : δ.hom ≫ θ.app (G.obj O') = ψ := by
    refine (θ.naturality δ.hom).trans ?_
    rw [hθ]
    exact (Category.assoc _ _ _).trans (by rw [Functor.id_map, δ.inv_hom_id, Category.comp_id])
  have hz : gradedPost z (w₁ ≫ θ.app (G.obj M')) = gradedPre ψ (gradedMap G z') := by
    have hn := gradedMap_naturality θ (gradedMap G z')
    rw [gradedMap_id] at hn
    rw [← gradedPost_gradedPost, h, gradedPre_gradedPost, ← hψ', ← gradedPre_gradedPre]
    exact congrArg (gradedPre δ.hom) hn
  have hsq := gradedMap_square F' T G F ν.hom z'
  rw [← gradedPost_gradedPost, ← gradedComp_gradedPost, ← gradedMap_gradedPost, hz,
    gradedMap_gradedPre, ← gradedPost_gradedComp, ← hψ, gradedPre_gradedComp,
    gradedPost_gradedComp, ← hsq, gradedComp_gradedPost, gradedPre_gradedPost,
    gradedPost_gradedPost, ν.hom_inv_id_app, gradedMap_gradedComp]
  exact congrArg (gradedPre v) (gradedPost_id _)

variable {k : Type t} [Field k] [Linear k D] [Linear k D']
  {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (f : HA → HB → ∀ l, Ext.{w} O M l) (f' : HB → HA → ∀ l, Ext.{w} O' M' l)
  (hf : ∀ x y, gradedPost (f x y) w₁ = gradedPre δ.hom (gradedMap G (f' y x)))
  (e : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{w} OW (F.obj M) n)
  (he : ∀ x y, e (x ⊗ₜ y) = gradedComp γ (gradedMap F (f x y)))
  (e' : HB ⊗[k] HA ≃ₗ[k] ∀ n, Ext.{w} OW' (F'.obj M') n)
  (he' : ∀ y x, e' (y ⊗ₜ x) = gradedComp γ' (gradedMap F' (f' y x)))

include hcentral hψ hf he he' in
/-- **One map exchanges two Künneth equivalences.** -/
theorem exists_map_kunneth_exchange : ∃ w₀ : F.obj M ⟶ T.obj (F'.obj M'),
    ∀ z, gradedPost (e z) w₀ = gradedPre v (gradedMap T (e' (TensorProduct.comm k _ _ z))) := by
  obtain ⟨w₀, hw⟩ := exists_map_gysin_exchange F F' G T ν v γ γ' δ w₁ hcentral hψ
  refine ⟨w₀, fun z => ?_⟩
  induction z using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact funext fun n => by simp [gradedPre, gradedPost, gradedMap, Ext.mapExactFunctor_zero]
  | tmul x y => rw [TensorProduct.comm_tmul, he, he', hw _ _ (hf x y)]
  | add z z' hz hz' =>
    simp only [map_add, gradedMap_add, gradedPre_add, ← hz, ← hz']
    exact funext fun n => Ext.add_comp _ _ _ _

variable {P : C} {P' : C'} (v₀ : O ≅ P) (v₀' : O' ≅ P') (δ₀ : P ≅ G.obj P')
  (p : HA → HB → ∀ l, Ext.{w} P M l) (p' : HB → HA → ∀ l, Ext.{w} P' M' l)
  (hp : ∀ x y, gradedPost (p x y) w₁ = gradedPre δ₀.hom (gradedMap G (p' y x)))
  (hep : ∀ x y, e (x ⊗ₜ y) = gradedComp γ (gradedMap F (gradedPre v₀.hom (p x y))))
  (hep' : ∀ y x, e' (y ⊗ₜ x) = gradedComp γ' (gradedMap F' (gradedPre v₀'.hom (p' y x))))

omit δ in
include hcentral hψ hp hep hep' in
/-- **One map exchanges two Künneth equivalences of products.** The units of the two products may be
any isomorphisms. -/
theorem exists_map_products_exchange : ∃ w₀ : F.obj M ⟶ T.obj (F'.obj M'),
    ∀ z, gradedPost (e z) w₀ = gradedPre v (gradedMap T (e' (TensorProduct.comm k _ _ z))) :=
  exists_map_kunneth_exchange F F' G T ν v γ γ' (v₀ ≪≫ δ₀ ≪≫ G.mapIso v₀'.symm) w₁ hcentral hψ
    (fun x y => gradedPre v₀.hom (p x y)) (fun y x => gradedPre v₀'.hom (p' y x))
    (fun x y => by
      rw [gradedPre_gradedPost, hp, gradedMap_gradedPre, gradedPre_gradedPre, gradedPre_gradedPre]
      refine congrArg (fun h => gradedPre h _) ?_
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
        ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id])
    e hep e' hep'

end Moved

section Symm

variable {k : Type t} [Field k] {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  [HasExt.{w} D] {D' : Type u₂'} [Category.{v₂'} D'] [Abelian D'] [Linear k D'] [HasExt.{w} D']
  (T : D' ⥤ D) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {OW N : D} {OW' N' : D'} {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB]
  [Module k HB] {e : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{w} OW N n}
  {e' : HB ⊗[k] HA ≃ₗ[k] ∀ n, Ext.{w} OW' N' n} {v : OW ⟶ T.obj OW'} {w₀ : N ⟶ T.obj N'}
  (hw : ∀ z, gradedPost (e z) w₀ = gradedPre v (gradedMap T (e' (TensorProduct.comm k _ _ z))))
  (hinj : Function.Injective fun y : ∀ n, Ext.{w} OW' N' n => gradedPre v (gradedMap T y))

include hw hinj in
/-- **The exchange of the inverse equivalences.** -/
theorem symm_eq_comm_symm_of_exchange {z : ∀ n, Ext.{w} OW N n}
    {y : ∀ n, Ext.{w} OW' N' n} (h : gradedPre v (gradedMap T y) = gradedPost z w₀) :
    e'.symm y = TensorProduct.comm k _ _ (e.symm z) :=
  e'.symm_apply_eq.2 (hinj (h.trans (by
    conv_lhs => rw [← e.apply_symm_apply z]
    exact hw _)))

end Symm

section MovedBack

variable {k : Type t} [Field k] {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  [HasExt.{t} D] {D' : Type u₂'} [Category.{v₂'} D'] [Abelian D'] [Linear k D'] [HasExt.{t} D']
  (T : D' ⥤ D) [T.Additive] [T.Linear k] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {OW N : D} {OW' N' : D'} {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB]
  [Module k HB] {e : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{t} OW N n}
  {e' : HB ⊗[k] HA ≃ₗ[k] ∀ n, Ext.{t} OW' N' n} {v : OW ⟶ T.obj OW'} {w₀ : N ⟶ T.obj N'}
  (hS : ∀ M n, Function.Bijective fun y : Ext.{t} OW' M n =>
    (Ext.mk₀ v).comp (y.mapExactFunctor T) (zero_add n))
  (hw : ∀ z, gradedPost (e z) w₀ = gradedPre v (gradedMap T (e' (TensorProduct.comm k _ _ z))))

include hw in
/-- **The exchange of the inverse equivalences on classes moved back.** -/
theorem symm_movedBack_eq (z : ∀ n, Ext.{t} OW N n) :
    e'.symm (((movedBack k T v hS).app N').hom (gradedPost z w₀)) =
      TensorProduct.comm k _ _ (e.symm z) :=
  symm_eq_comm_symm_of_exchange T hw (fun _ _ h => funext fun n => (hS N' n).1 (congrFun h n))
    ((movedForth k T v hS N').apply_symm_apply (gradedPost z w₀))

end MovedBack

section Isomorphism

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] (f : X ⟶ Y) [IsIso f.left]

/-- An isomorphism keeps the parts of the dimensions. -/
theorem preimage_dimensionLocus_of_isIso (m : ℕ) :
    f.left ⁻¹ᵁ dimensionLocus Y m = dimensionLocus X m := by
  have hle : ∀ m, f.left ⁻¹ᵁ dimensionLocus Y m ≤ dimensionLocus X m := fun m => by
    simpa only [Nat.zero_add] using preimage_dimensionLocus_le_add (d := 0) f m
  refine le_antisymm (hle m) fun x hx => ?_
  obtain ⟨d, hd⟩ := exists_mem_dimensionLocus (X := Y) (f.left x)
  exact dimensionLocus_unique hx (hle d hd) ▸ hd

/-- An isomorphism keeps the parts of the degrees. -/
theorem preimage_degreeLocus_of_isIso (e : ℤ) (n : ℕ) :
    f.left ⁻¹ᵁ degreeLocus Y e n = degreeLocus X e n := by
  ext x
  obtain ⟨d, hd⟩ := exists_mem_dimensionLocus (X := Y) (f.left x)
  exact (mem_degreeLocus_iff hd).trans
    (mem_degreeLocus_iff ((preimage_dimensionLocus_of_isIso f d).le hd)).symm

variable [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)]

/-- Inverse image along an isomorphism commutes with the projections to the degrees. -/
theorem degreeProjection_gradedMap_of_isIso
    {A M : SheafOfModules.{u} (differentialOperatorSheaf Y)} (x : ∀ n, Ext A M n) (e : ℤ) :
    degreeProjection e ((modulePullback f).obj A) ((modulePullback f).obj M)
        (gradedMap (modulePullback f) x) =
      gradedMap (modulePullback f) (degreeProjection e A M x) :=
  funext fun n => by
    have h : IsClosed ((f.left ⁻¹ᵁ degreeLocus Y e n : X.left.Opens) : Set X.left) :=
      (isClosed_degreeLocus e n).preimage f.left.continuous
    simp only [degreeProjection_apply, gradedMap, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀]
    refine congrArg (fun g => Ext.comp _ (Ext.mk₀ g) (add_zero n)) ?_
    rw [← clopenProjection_congr (preimage_degreeLocus_of_isIso f e n) h (isClosed_degreeLocus e n)]
    exact (sheafTensorOnSheaves_map_clopenProjection (transferBimodule f)
      (isClosed_degreeLocus e n) h M).symm

omit [PreservesFiniteLimits (modulePullback f)] [PreservesFiniteColimits (modulePullback f)] in
/-- The projection to a part commutes with the inverse image along an isomorphism. -/
theorem modulePullback_map_clopenProjection_of_isIso (m : ℕ)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    (modulePullback f).map ((clopenProjection (differentialOperatorSheaf Y)
        (isClosed_dimensionLocus' Y m)).app M) =
      (clopenProjection (differentialOperatorSheaf X) (isClosed_dimensionLocus' X m)).app
        ((modulePullback f).obj M) := by
  have h : IsClosed ((f.left ⁻¹ᵁ dimensionLocus Y m : X.left.Opens) : Set X.left) :=
    (isClosed_dimensionLocus' Y m).preimage f.left.continuous
  rw [← clopenProjection_congr (preimage_dimensionLocus_of_isIso f m) h
    (isClosed_dimensionLocus' X m)]
  exact sheafTensorOnSheaves_map_clopenProjection (transferBimodule f)
    (isClosed_dimensionLocus' Y m) h M

end Isomorphism

section Families

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {Z Z' W W' : Over (Spec (CommRingCat.of k))}
  [Smooth Z.hom] [CompactSpace Z.left] [Smooth Z'.hom]
  [Smooth W.hom] [Smooth W'.hom] (f : Z ⟶ Z') [IsIso f.left] (g : W ⟶ W') [IsIso g.left]
  [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
  (F : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf W))
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (F' : SheafOfModules.{u} (differentialOperatorSheaf Z') ⥤
    SheafOfModules.{u} (differentialOperatorSheaf W'))
  (ν : F' ⋙ modulePullback g ≅ modulePullback f ⋙ F)
  {O : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {O' : SheafOfModules.{u} (differentialOperatorSheaf Z')}
  {OW : SheafOfModules.{u} (differentialOperatorSheaf W)}
  {OW' : SheafOfModules.{u} (differentialOperatorSheaf W')}
  (v : OW ⟶ (modulePullback g).obj OW')
  (γ : ∀ c, Ext OW (F.obj O) c) (γ' : ∀ c, Ext OW' (F'.obj O') c)
  (hγ : ∀ m : ℕ, gradedPost γ (F.map ((clopenProjection (differentialOperatorSheaf Z)
    (isClosed_dimensionLocus' Z m)).app O)) ∈ degreeClasses (-(m : ℤ)) OW (F.obj O))
  (hbij : Function.Bijective fun x : ∀ l, Ext O ((modulePullback f).obj O') l =>
    gradedComp γ (gradedMap F x))
  (hγ' : ∀ m : ℕ, gradedPost γ' (F'.map ((clopenProjection (differentialOperatorSheaf Z')
    (isClosed_dimensionLocus' Z' m)).app O')) ∈ degreeClasses (-(m : ℤ)) OW' (F'.obj O'))

set_option maxHeartbeats 800000 in
-- the degrees of the moved family are read on each part
include hγ hbij hγ' in
/-- **Two fundamental families over isomorphisms differ by a map of their sources.** -/
theorem exists_fundamentalFamily_exchange : ∃ ψ : O ⟶ (modulePullback f).obj O',
    gradedPre v (gradedPost (gradedMap (modulePullback g) γ') (ν.hom.app O')) =
      gradedPost γ (F.map ψ) := by
  let O₁ := (modulePullback f).obj O'
  obtain ⟨x, hx⟩ := hbij.2
    (gradedPre v (gradedPost (gradedMap (modulePullback g) γ') (ν.hom.app O')))
  dsimp only at hx
  -- on each part only the component of degree zero is left
  have hpart : ∀ (m l : ℕ), l ≠ 0 → (x l).comp (Ext.mk₀ ((clopenProjection
      (differentialOperatorSheaf Z) (isClosed_dimensionLocus' Z m)).app O₁)) (add_zero l) = 0 :=
    fun m l hl => by
    let p' := (clopenProjection (differentialOperatorSheaf Z')
      (isClosed_dimensionLocus' Z' m)).app O'
    let p := (clopenProjection (differentialOperatorSheaf Z)
      (isClosed_dimensionLocus' Z m)).app O₁
    have hp : (modulePullback f).map p' = p :=
      modulePullback_map_clopenProjection_of_isIso f m O'
    have hdeg : gradedComp γ (gradedMap F (gradedPost x p)) ∈
        degreeClasses (-(m : ℤ)) OW (F.obj O₁) := by
      have hν : ν.hom.app O' ≫ F.map p =
          (modulePullback g).map (F'.map p') ≫ ν.hom.app O' :=
        hp ▸ (ν.hom.naturality p').symm
      rw [gradedMap_gradedPost, gradedComp_gradedPost, hx, gradedPre_gradedPost,
        gradedPost_gradedPost, hν, ← gradedPost_gradedPost, ← gradedMap_gradedPost,
        mem_degreeClasses_iff, degreeProjection_gradedPre, degreeProjection_gradedPost,
        degreeProjection_gradedMap_of_isIso]
      exact congrArg (fun z => gradedPre v (gradedPost (gradedMap (modulePullback g) z) _))
        (mem_degreeClasses_iff.1 (hγ' m))
    have hfix : degreeProjection (-(m : ℤ)) O O₁ (gradedPost x p) = gradedPost x p :=
      hbij.1 ((degreeProjection_gradedComp_gradedMap F γ hγ _ _).symm.trans
        (mem_degreeClasses_iff.1 hdeg))
    change gradedPost x p l = 0
    rw [← congrFun hfix l, degreeProjection_apply, gradedPost,
      comp_clopenProjection_comp, clopenProjection_congr (eq_bot_iff.2 fun z hz => (hl (by
        have := (mem_degreeLocus_iff hz.1).1 hz.2
        omega)).elim) _ (by rw [Opens.coe_bot]; exact isClosed_empty), clopenProjection_bot]
    simp
  obtain ⟨S, hS⟩ := exists_sum_clopenProjection_dimensionLocus (X := Z) O₁
  have hzero : ∀ l, l ≠ 0 → x l = 0 := fun l hl =>
    (sum_comp_mk₀_eq S _ hS (x l)).symm.trans (Finset.sum_eq_zero fun m _ => hpart m l hl)
  obtain ⟨ψ, hψ⟩ := (Ext.mk₀_bijective O O₁).2 (x 0)
  refine ⟨ψ, hx.symm.trans ?_⟩
  have hxψ : x = gradedOf ψ := funext fun l =>
    match l with
    | 0 => hψ.symm
    | l + 1 => hzero (l + 1) l.succ_ne_zero
  rw [hxψ, gradedMap_gradedOf, gradedComp_gradedOf]

end Families

section Geometric

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

/-- The tensor product over the functions is symmetric, naturally. -/
def tensorModulesSwapIso (Z : Over (Spec (CommRingCat.of k))) [Smooth Z.hom] :
    tensorModules Z ≅ CategoryTheory.Prod.swap _ _ ⋙ tensorModules Z :=
  curryUncurrySwapIso (tensorModules Z) (fun M N => asIso (tensorSwap M N))
    (fun φ N => tensorSwap_naturality_left φ N) (fun N φ => tensorSwap_naturality_right N φ)

variable (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]
  [Smooth (X ⨯ Y).hom] [Smooth (Y ⨯ X).hom]

/-- The inverse image along the exchange of the factors on pairs of modules. -/
def externalProductBraidingIso :
    ((modulePullback (prod.fst : Y ⨯ X ⟶ Y)).prod (modulePullback (prod.snd : Y ⨯ X ⟶ X)) ⋙
        tensorModules (Y ⨯ X)) ⋙ modulePullback (prod.braiding X Y).hom ≅
      CategoryTheory.Prod.swap _ _ ⋙ ((modulePullback (prod.fst : X ⨯ Y ⟶ X)).prod
        (modulePullback (prod.snd : X ⨯ Y ⟶ Y)) ⋙ tensorModules (X ⨯ Y)) :=
  prodExchangeIso (externalProductPullbackIso _)
    (transferPullbackCongr
      (show (prod.braiding X Y).hom ≫ prod.fst = prod.snd from prod.lift_fst _ _))
    (transferPullbackCongr
      (show (prod.braiding X Y).hom ≫ prod.snd = prod.fst from prod.lift_snd _ _))
    (tensorModulesSwapIso (X ⨯ Y))

/-- **The inverse image of `N ⊠ M` along the exchange of the factors is `M ⊠ N`**, naturally. -/
def externalProductSwapIso :
    externalProduct Y X ⋙
        (Functor.whiskeringRight _ _ _).obj (modulePullback (prod.braiding X Y).hom) ≅
      (externalProduct X Y).flip :=
  curryFlipExchangeIso _ _ _ (externalProductBraidingIso X Y)

end Geometric

section Swap

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {X Y : SmoothVariety k}
  {W W' : Over (Spec (CommRingCat.of k))}
  [Smooth X.obj.hom] [Smooth Y.obj.hom] [Smooth (X.obj ⨯ Y.obj).hom] [Smooth (Y.obj ⨯ X.obj).hom]
  [QuasiCompact (X.obj ⨯ Y.obj).hom] [QuasiCompact (Y.obj ⨯ X.obj).hom]
  [Smooth W.hom] [QuasiCompact W.hom] [Smooth W'.hom] [QuasiCompact W'.hom]
  (σ : X.obj ⨯ Y.obj ⟶ W) [IsClosedImmersion σ.left]
  (σ' : Y.obj ⨯ X.obj ⟶ W') [IsClosedImmersion σ'.left]
  [PreservesFiniteLimits (pushforwardDModule σ)] [PreservesFiniteColimits (pushforwardDModule σ)]
  [PreservesFiniteLimits (pushforwardDModule σ')] [PreservesFiniteColimits (pushforwardDModule σ')]
  (g : W ⟶ W') [IsIso g.left] (hsq : σ ≫ g = (prod.braiding X.obj Y.obj).hom ≫ σ')
  [PreservesFiniteLimits (modulePullback g)] [PreservesFiniteColimits (modulePullback g)]
  (v : structureModule W ⟶ (modulePullback g).obj (structureModule W'))

variable {A : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (fA : HA →ₗ[k] ∀ n, Ext (structureModule X.obj) A n)
  (fB : HB →ₗ[k] ∀ n, Ext (structureModule Y.obj) B n)
  (v₀ : structureModule (X.obj ⨯ Y.obj) ≅
    ((externalProduct X.obj Y.obj).obj (structureModule X.obj)).obj (structureModule Y.obj))
  (v₀' : structureModule (Y.obj ⨯ X.obj) ≅
    ((externalProduct Y.obj X.obj).obj (structureModule Y.obj)).obj (structureModule X.obj))

variable (hπA : ∃ π : A ⟶ A, ∀ (p : ℕ) (a : Ext (structureModule X.obj) A p),
    a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0)
  (hπB : ∃ π : B ⟶ B, ∀ (q : ℕ) (b : Ext (structureModule Y.obj) B q),
    b.comp (Ext.mk₀ π) (add_zero q) = if Odd q then b else 0)

variable (γ : ∀ c, Ext (structureModule W)
    ((pushforwardDModule σ).obj (structureModule (X.obj ⨯ Y.obj))) c)
  (hγ : ∀ M : SheafOfModules.{u} (differentialOperatorSheaf (X.obj ⨯ Y.obj)), Function.Bijective
    fun x : ∀ l, Ext (structureModule (X.obj ⨯ Y.obj)) M l =>
      gradedComp γ (gradedMap (pushforwardDModule σ) x))
  (hdeg : ∀ m : ℕ, gradedPost γ
    ((pushforwardDModule σ).map (dimensionProjection (X.obj ⨯ Y.obj) m)) ∈
      degreeClasses (-(m : ℤ)) (structureModule W)
        ((pushforwardDModule σ).obj (structureModule (X.obj ⨯ Y.obj))))
  (γ' : ∀ c, Ext (structureModule W')
    ((pushforwardDModule σ').obj (structureModule (Y.obj ⨯ X.obj))) c)
  (hdeg' : ∀ m : ℕ, gradedPost γ'
    ((pushforwardDModule σ').map (dimensionProjection (Y.obj ⨯ X.obj) m)) ∈
      degreeClasses (-(m : ℤ)) (structureModule W')
        ((pushforwardDModule σ').obj (structureModule (Y.obj ⨯ X.obj))))

variable (e : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext (structureModule W)
    ((pushforwardDModule σ).obj (((externalProduct X.obj Y.obj).obj A).obj B)) n)
  (he : ∀ x y, e (x ⊗ₜ y) = gradedComp γ (gradedMap (pushforwardDModule σ) (gradedPre v₀.hom
    (productClasses.{u, u} k (externalProduct X.obj Y.obj) (structureModule X.obj) A
      (structureModule Y.obj) B (fA x) (fB y)))))
  (e' : HB ⊗[k] HA ≃ₗ[k] ∀ n, Ext (structureModule W')
    ((pushforwardDModule σ').obj (((externalProduct Y.obj X.obj).obj B).obj A)) n)
  (he' : ∀ y x, e' (y ⊗ₜ x) = gradedComp γ' (gradedMap (pushforwardDModule σ') (gradedPre v₀'.hom
    (productClasses.{u, u} k (externalProduct Y.obj X.obj) (structureModule Y.obj) B
      (structureModule X.obj) A (fB y) (fA x)))))

set_option maxHeartbeats 400000 in
-- the instances of the two products are found once for each of the many binders
omit [IsAlgClosed k] [QuasiCompact W.hom] [QuasiCompact W'.hom] in
include hsq hπA hπB hγ hdeg hdeg' he he' in
/-- **The exchange of the Künneth equivalences of two closed immersions.** -/
theorem exists_swap_kunneth :
    ∃ w₀ : (pushforwardDModule σ).obj (((externalProduct X.obj Y.obj).obj A).obj B) ⟶
      (modulePullback g).obj
        ((pushforwardDModule σ').obj (((externalProduct Y.obj X.obj).obj B).obj A)),
      ∀ z, gradedPost (e z) w₀ =
        gradedPre v (gradedMap (modulePullback g) (e' (TensorProduct.comm k _ _ z))) := by
  let f := (prod.braiding X.obj Y.obj).hom
  have : IsIso f := (prod.braiding X.obj Y.obj).isIso_hom
  have : IsIso f.left := (Over.forget _).map_isIso f
  have := preservesFiniteLimits_transferPullback f
  have := preservesFiniteColimits_transferPullback f
  have : CompactSpace (X.obj ⨯ Y.obj).left :=
    (quasiCompact_iff_compactSpace (X.obj ⨯ Y.obj).hom).1 inferInstance
  have : CompactSpace (Y.obj ⨯ X.obj).left :=
    (quasiCompact_iff_compactSpace (Y.obj ⨯ X.obj).hom).1 inferInstance
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (X.obj ⨯ Y.obj))
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (Y.obj ⨯ X.obj))
  obtain ⟨c⟩ := nonempty_pushforwardDModule_restrictDModules_iso σ' σ f g hsq
  let ν : pushforwardDModule σ' ⋙ modulePullback g ≅ modulePullback f ⋙ pushforwardDModule σ :=
    Functor.isoWhiskerLeft _ (sheafTensorTransferIso g) ≪≫ c ≪≫
      Functor.isoWhiskerRight (sheafTensorTransferIso f).symm _
  let η := externalProductSwapIso X.obj Y.obj
  obtain ⟨πA, hπA⟩ := hπA
  obtain ⟨πB, hπB⟩ := hπB
  obtain ⟨w₁, hw₁⟩ := exists_exchange_productClasses (k := k) (externalProduct X.obj Y.obj)
    (externalProduct Y.obj X.obj) (modulePullback f) η πA πB hπA hπB
  exact exists_map_products_exchange (pushforwardDModule σ) (pushforwardDModule σ')
    (modulePullback f) (modulePullback g) ν v γ γ' w₁ exists_natTrans_app_structureModule
    (exists_fundamentalFamily_exchange f g (pushforwardDModule σ) (pushforwardDModule σ') ν v γ γ'
      (fun m => by simpa only [clopenProjection_app_structureModule] using hdeg m) (hγ _)
      fun m => by simpa only [clopenProjection_app_structureModule] using hdeg' m)
    e e' v₀ v₀' ((η.app (structureModule Y.obj)).app (structureModule X.obj)).symm
    (fun x y => productClasses.{u, u} k (externalProduct X.obj Y.obj) (structureModule X.obj) A
      (structureModule Y.obj) B (fA x) (fB y))
    (fun y x => productClasses.{u, u} k (externalProduct Y.obj X.obj) (structureModule Y.obj) B
      (structureModule X.obj) A (fB y) (fA x))
    (fun x y => hw₁ (fA x) (fB y)) he he'

end Swap

end LanglandsSatake

end
