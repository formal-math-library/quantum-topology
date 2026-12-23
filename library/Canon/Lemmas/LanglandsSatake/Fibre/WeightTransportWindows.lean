/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.SwapWindows

/-!
# Twisted products read in the family of a pair

In the transport of a pair the classes of the family read at the generic fibre as a tensor are
read at the special one as the product of that tensor, after the twist of the first factor.  So
where a piece at the generic fibre is read in a piece at the special one, the twisted product of
the elements of that piece lies in the latter.

## Main results

* `LanglandsSatake.mu_mem_map_of_transport`
-/

universe w w' v u u₁

open CategoryTheory MonoidalCategory
open CategoryTheory.FibreFunctor
open scoped TensorProduct

namespace LanglandsSatake

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] [∀ A, FiniteDimensional k (F.obj A)]

/-- **Twisted products lie where the readings of the family say**: if the classes of the family
read at the generic fibre, after the endomorphism `u` and the comparison `φ`, as `t` are read at
the special fibre in `T`, the twisted product of `t` comes from `T`. -/
theorem mu_mem_map_of_transport {A B N : C} {Q P W : Type*} [AddCommGroup Q] [Module k Q]
    [AddCommGroup P] [Module k P] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {T : FactorTransport.{w, w'} k (F.obj A) Q} {box : Q ⊗[k] (F.obj B : Type w) →ₗ[k] P}
    {jW : W →ₗ[k] P} (S : PairTransport T box jW) (j : F.obj (A ⊗ B) →ₗ[k] P)
    (hj : Function.Injective j) {lA : F.obj A →ₗ[k] Q} {θ : F.obj A ≃ₗ[k] F.obj A}
    {ξ : F.obj A →ₗ[k] T.classes} (hξ₁ : T.res₁ ∘ₗ ξ = T.source)
    (hξ₀ : T.res₀ ∘ₗ ξ = lA ∘ₗ θ.toLinearMap)
    (hμ : ∀ t, j ((Functor.LaxMonoidal.μ F A B).hom t) = box (lA.rTensor (F.obj B) t))
    (f : N ⟶ A ⊗ B) (r : W → F.obj N)
    (hres : ∀ v, S.res₀ (S.family v) = j ((F.map f).hom (r v))) {G : Type u₁} (κ : W → G)
    (φ : G → (F.obj A : Type w) ⊗[k] (F.obj B : Type w))
    (hgen : ∀ v, S.res₁ (S.family v) = S.box₁ (T.source.rTensor (F.obj B) (φ (κ v))))
    (T₀ : Submodule k (F.obj N)) {t : (F.obj A : Type w) ⊗[k] (F.obj B : Type w)}
    (hread : ∀ v, φ (κ v) = t → r v ∈ T₀) :
    (Functor.LaxMonoidal.μ F A B).hom (θ.toLinearMap.rTensor (F.obj B) t) ∈
      T₀.map (F.map f).hom := by
  obtain ⟨R, hR⟩ := S.exists_restriction hξ₁ hξ₀
  have key : ∀ v, φ (κ v) = R v := fun v => by
    obtain ⟨v', hv'⟩ := R.surjective (φ (κ v))
    have h := (hgen v).trans ((congrArg _ (congrArg _ hv'.symm)).trans (hR v').1.symm)
    obtain rfl := S.family_injective (S.res₁_injective h)
    exact hv'.symm
  obtain ⟨v, rfl⟩ := R.surjective t
  exact ⟨r v, hread v (key v), map_eq_of_transport F S j hj hμ f r hres R (fun v => (hR v).2) v⟩

end LanglandsSatake
