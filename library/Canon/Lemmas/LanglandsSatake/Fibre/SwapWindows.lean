/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.SwapAssembly
import Canon.Lemmas.LanglandsSatake.Fibre.SwapTransport

/-!
# The exchange from the transports of two pairs

Let the monoidal structure of cohomology be read on windows as products of lifts with the classes
of the second object, as the transports of pairs give it. If the classes of the family of a pair
are at the special fibre those of a map to the product and at the generic one come from the classes
of a module of pairs, an exchange of the two families exchanges the factors on cohomology, after
the twists of the transports.

## Main results

* `LanglandsSatake.exists_twisted_swap_of_transports`
-/

universe w w' v u v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory
open CategoryTheory.FibreFunctor
open scoped TensorProduct

namespace LanglandsSatake

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] [F.ReflectsIsomorphisms]
  [∀ A, FiniteDimensional k (F.obj A)]

omit [F.ReflectsIsomorphisms] [∀ A, FiniteDimensional k (F.obj A)] in
/-- The classes of a family at the special fibre are those of the map to the product. -/
theorem map_eq_of_transport {A B N : C} {Q P : Type*} [AddCommGroup Q] [Module k Q]
    [AddCommGroup P] [Module k P] {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {T : FactorTransport.{w, w'} k (F.obj A) Q} {box : Q ⊗[k] (F.obj B : Type w) →ₗ[k] P}
    {jW : W →ₗ[k] P} (S : PairTransport T box jW) (j : F.obj (A ⊗ B) →ₗ[k] P)
    (hj : Function.Injective j) {lA : F.obj A →ₗ[k] Q} {θ : F.obj A ≃ₗ[k] F.obj A}
    (hμ : ∀ t, j ((Functor.LaxMonoidal.μ F A B).hom t) = box (lA.rTensor (F.obj B) t))
    (f : N ⟶ A ⊗ B) (r : W → F.obj N)
    (hres : ∀ v, S.res₀ (S.family v) = j ((F.map f).hom (r v)))
    (R : W → (F.obj A : Type w) ⊗[k] (F.obj B : Type w))
    (hR : ∀ v, S.res₀ (S.family v) =
      box (lA.rTensor (F.obj B) (θ.toLinearMap.rTensor (F.obj B) (R v)))) (v : W) :
    (F.map f).hom (r v) =
      (Functor.LaxMonoidal.μ F A B).hom (θ.toLinearMap.rTensor (F.obj B) (R v)) :=
  hj ((hres v).symm.trans ((hR v).trans (hμ _).symm))

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D]
  {D' : Type u₂} [Category.{v₂} D'] [Preadditive D'] [Linear k D']
  (H : D ⥤ ModuleCat.{w} k) (H' : D' ⥤ ModuleCat.{w} k) [H'.Additive] [H'.Linear k]
  (S : D' ⥤ D) (τ : S ⋙ H ⟶ H')

omit [Preadditive D] [Linear k D] in
/-- **The exchange from the transports of the two pairs**, after their twists. -/
theorem exists_twisted_swap_of_transports {A B N N' : C}
    {Q Q' P P' W W' : Type*} [AddCommGroup Q] [Module k Q] [AddCommGroup Q'] [Module k Q']
    [AddCommGroup P] [Module k P] [AddCommGroup P'] [Module k P']
    [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
    {T : FactorTransport.{w, w'} k (F.obj A) Q} {T' : FactorTransport.{w, w'} k (F.obj B) Q'}
    {box : Q ⊗[k] (F.obj B : Type w) →ₗ[k] P} {box' : Q' ⊗[k] (F.obj A : Type w) →ₗ[k] P'}
    {jW : W →ₗ[k] P} {jW' : W' →ₗ[k] P'}
    (S₁ : PairTransport T box jW) (S₂ : PairTransport T' box' jW')
    (j : F.obj (A ⊗ B) →ₗ[k] P) (hj : Function.Injective j)
    (j' : F.obj (B ⊗ A) →ₗ[k] P') (hj' : Function.Injective j')
    {lA : F.obj A →ₗ[k] Q} {θA : F.obj A ≃ₗ[k] F.obj A} {ξA : F.obj A →ₗ[k] T.classes}
    (hξA₁ : T.res₁ ∘ₗ ξA = T.source) (hξA₀ : T.res₀ ∘ₗ ξA = lA ∘ₗ θA.toLinearMap)
    {lB : F.obj B →ₗ[k] Q'} {θB : F.obj B ≃ₗ[k] F.obj B} {ξB : F.obj B →ₗ[k] T'.classes}
    (hξB₁ : T'.res₁ ∘ₗ ξB = T'.source) (hξB₀ : T'.res₀ ∘ₗ ξB = lB ∘ₗ θB.toLinearMap)
    (hμ : ∀ t, j ((Functor.LaxMonoidal.μ F A B).hom t) = box (lA.rTensor (F.obj B) t))
    (hμ' : ∀ t, j' ((Functor.LaxMonoidal.μ F B A).hom t) = box' (lB.rTensor (F.obj A) t))
    (f : N ⟶ A ⊗ B) (f' : N' ⟶ B ⊗ A) (r : W ≃ₗ[k] F.obj N) (r' : W' → F.obj N')
    (hres : ∀ v, S₁.res₀ (S₁.family v) = j ((F.map f).hom (r v)))
    (hres' : ∀ v, S₂.res₀ (S₂.family v) = j' ((F.map f').hom (r' v)))
    {X : D} {X' : D'} [Module.Finite k (H'.obj X')] (κ : W → H.obj X) (κ' : W' → H'.obj X')
    (φ : H.obj X → (F.obj A : Type w) ⊗[k] (F.obj B : Type w))
    (φ' : H'.obj X' → (F.obj B : Type w) ⊗[k] (F.obj A : Type w))
    (u : X ⟶ X) (u' : X' ⟶ X') (hu' : Function.Bijective (H'.map u').hom)
    (hgen : ∀ v, S₁.res₁ (S₁.family v) =
      S₁.box₁ (T.source.rTensor (F.obj B) (φ ((H.map u).hom (κ v)))))
    (hgen' : ∀ v, S₂.res₁ (S₂.family v) =
      S₂.box₁ (T'.source.rTensor (F.obj A) (φ' ((H'.map u').hom (κ' v)))))
    (hexchange : ∀ w : X ⟶ S.obj X', ∃ (e : N ⟶ N') (g : W → W'), ∀ v,
      r' (g v) = (F.map e).hom (r v) ∧ κ' (g v) = (τ.app X').hom ((H.map w).hom (κ v)))
    (w₀ : X ⟶ S.obj X')
    (hw₀ : ∀ z, φ' ((τ.app X').hom ((H.map w₀).hom z)) = TensorProduct.comm k _ _ (φ z)) :
    ∃ s : A ⊗ B ⟶ B ⊗ A, ∀ x y, (F.map s).hom (tensorImage F A B (θA x) y) =
      tensorImage F B A (θB y) x := by
  obtain ⟨R, hR⟩ := S₁.exists_restriction hξA₁ hξA₀
  obtain ⟨R', hR'⟩ := S₂.exists_restriction hξB₁ hξB₀
  have key : ∀ (v : W) (t : (F.obj A : Type w) ⊗[k] (F.obj B : Type w)),
      S₁.res₁ (S₁.family v) = S₁.box₁ (T.source.rTensor (F.obj B) t) → R v = t := fun v t h => by
    obtain ⟨v', rfl⟩ := R.surjective t
    rw [← (hR v').1] at h
    rw [S₁.family_injective (S₁.res₁_injective h)]
  have key' : ∀ (v : W') (t : (F.obj B : Type w) ⊗[k] (F.obj A : Type w)),
      S₂.res₁ (S₂.family v) = S₂.box₁ (T'.source.rTensor (F.obj A) t) → R' v = t := fun v t h => by
    obtain ⟨v', rfl⟩ := R'.surjective t
    rw [← (hR' v').1] at h
    rw [S₂.family_injective (S₂.res₁_injective h)]
  exact exists_twisted_swap_of_families F H H' S τ θA θB f f' r R r' R'
    (map_eq_of_transport F S₁ j hj hμ f r hres R fun v => (hR v).2)
    (map_eq_of_transport F S₂ j' hj' hμ' f' r' hres' R' fun v => (hR' v).2)
    κ κ' φ φ' u u' hu' (fun v => key v _ (hgen v)) (fun v => key' v _ (hgen' v))
    hexchange w₀ hw₀

end LanglandsSatake
