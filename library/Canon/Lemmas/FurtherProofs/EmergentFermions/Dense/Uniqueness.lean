/-
Dense local equivalences out of the same monoidal bicategory have monoidally equivalent targets.
-/
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.MonoidalExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.Transformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.Associator

/-!
# Uniqueness of dense local equivalences

Let `H` and `K` be monoidal homomorphisms out of the same monoidal bicategory that are equivalences
on all categories of 1-morphisms and whose images cover. If there are additive pseudofunctors in
both directions between their targets that carry `H` to `K` and `K` to `H`, then the targets are
monoidally equivalent.

## Main results

* `FurtherProofs.EmergentFermions.equivalent_comp_of_images`,
  `FurtherProofs.EmergentFermions.equivalent_comp_of_dense`: the pseudofunctors are inverse.
* `FurtherProofs.EmergentFermions.isMultiplicative_of_localEquivalence`
* `FurtherProofs.EmergentFermions.exists_homomorphism_of_extension`
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Limits Pseudofunctor.StrongTrans HigherFusion
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

open Checks.MonoidalBicategory (recast comp_id)

section Inverse

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] (k : Type w) [Field k] [∀ a b : M, Linear k (a ⟶ b)]
  [LocallyLinear k M] {H : A ⥤ᵖ M} {K : A ⥤ᵖ D} {G : M ⥤ᵖ D} {G' : D ⥤ᵖ M}
  [∀ a b, (G.mapFunctor a b).Additive] [∀ a b, (G'.mapFunctor a b).Additive]
  (hH : ∀ X : M, ∃ c : ObjectCover H.obj X, ∑ i, c.part i = 𝟙 (𝟙 X))
  (hM : ∀ a b : M, IsIdempotentComplete (a ⟶ b)) [∀ a b : M, HasFiniteBiproducts (a ⟶ b)]
  (τ : K ⟶ H.comp G) (hτ : ∀ a, IsEquivalence (τ.app a)) (τ' : H ⟶ K.comp G')
  (hτ' : ∀ a, IsEquivalence (τ'.app a))

include k hH hM hτ hτ'

/-- Two pseudofunctors that are inverse on the 2-morphisms between the values of a dense one are
inverse. -/
theorem equivalent_comp_of_images
    (hmor : ∀ {a b : A} (x : H.obj a ⟶ H.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (H.map f)))
    (h : ∀ {a b : A} {f g : a ⟶ b} (η : H.map f ⟶ H.map g), ∃ ξ : K.map f ⟶ K.map g,
      G.OverCell (τ.naturality f) (τ.naturality g) ξ η ∧
        G'.OverCell (τ'.naturality f) (τ'.naturality g) η ξ) :
    Equivalent (M ⥤ᵖ M) (Pseudofunctor.id M) (G.comp G') := by
  let s : H ⟶ H.comp (G.comp G') := τ' ≫ assocTarget (postWhisker τ G')
  let t : H.comp (Pseudofunctor.id M) ⟶ H.comp (G.comp G') :=
    recast s (comp_id H).symm rfl s.app s.naturality HEq.rfl HEq.rfl
  have ht (a : A) : IsEquivalence (t.app a) :=
    (hτ' a).comp (isEquivalence_map G' (hτ a))
  have hR (X : M) : ∃ c : ObjectCover H.obj X,
      c.Splits (Pseudofunctor.id M) ∧ c.Splits (G.comp G') := by
    obtain ⟨c, hc⟩ := hH X
    have hc' : c.Splits (Pseudofunctor.id M) := hc
    exact ⟨c, hc', (hc'.comp G).comp G'⟩
  obtain ⟨θ, -⟩ := exists_equivalence_of_dense k hR hM t hmor (fun η => by
    obtain ⟨ξ, hξ, hη⟩ := h η
    exact LegsComm.pasteNat hη (G'.mapSquare_legsComm hξ)) ht
  exact ⟨θ.hom, θ.inv, ⟨θ.unit⟩, ⟨θ.counit⟩⟩

/-- Two pseudofunctors that are inverse on the values of a dense local equivalence are inverse. -/
theorem equivalent_comp_of_dense [∀ a b, (H.mapFunctor a b).IsEquivalence] :
    Equivalent (M ⥤ᵖ M) (Pseudofunctor.id M) (G.comp G') :=
  equivalent_comp_of_images k hH hM τ hτ τ' hτ'
    (fun {a b} x => ⟨(H.mapFunctor a b).objPreimage x,
      ⟨Retract.ofIso ((H.mapFunctor a b).objObjPreimageIso x).symm⟩⟩)
    fun {a b f g} η => by
      obtain ⟨κ, rfl⟩ := (H.mapFunctor a b).map_surjective η
      exact ⟨K.map₂ κ, τ.naturality_naturality κ, τ'.naturality_naturality κ⟩

end Inverse

section Monoidal

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MA : MonoidalBicategory A} {MM : MonoidalBicategory M}
  {MD : MonoidalBicategory D} (H : MonoidalHomomorphism MA MM) (K : MonoidalHomomorphism MA MD)

/-- Along a local equivalence, 2-morphisms between images respect tensor products. -/
theorem isMultiplicative_of_localEquivalence
    [∀ a b, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] (G : M ⥤ᵖ D)
    (τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp G) : IsMultiplicative H K G τ := by
  intro a b a' b' f g f' g' η η'
  obtain ⟨η, rfl⟩ := (H.toPseudofunctor.mapFunctor a b).map_surjective η
  obtain ⟨η', rfl⟩ := (H.toPseudofunctor.mapFunctor a' b').map_surjective η'
  let θ : f ×ₘ f' ⟶ g ×ₘ g' := η ×ₘ η'
  exact ⟨K.map₂ η, K.map₂ η', H.map₂ (MA.tensorHom₂ η η'), K.map₂ (MA.tensorHom₂ η η'),
    τ.naturality_naturality η, τ.naturality_naturality η', H.χ.hom.naturality_naturality θ,
    K.χ.hom.naturality_naturality θ, τ.naturality_naturality _⟩

variable {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]

/-- Two dense local equivalences out of a monoidal bicategory have targets that are monoidally
equivalent over it. -/
theorem exists_homomorphism_of_extension
    [∀ a b, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
    [∀ a b, (K.toPseudofunctor.mapFunctor a b).IsEquivalence]
    (hH : ∀ X : M, ∃ c : ObjectCover H.obj X, ∑ i, c.part i = 𝟙 (𝟙 X))
    (hK : ∀ X : D, ∃ c : ObjectCover K.obj X, ∑ i, c.part i = 𝟙 (𝟙 X))
    (hMM : MM.IsLinear k) (hMD : MD.IsLinear k)
    (hM : ∀ a b : M, IsIdempotentComplete (a ⟶ b)) [∀ a b : M, HasFiniteBiproducts (a ⟶ b)]
    (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) [∀ a b : D, HasFiniteBiproducts (a ⟶ b)]
    {G : M ⥤ᵖ D} {G' : D ⥤ᵖ M} [G.IsLinear k] [∀ a b, (G'.mapFunctor a b).Additive]
    (τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp G) (hτ : ∀ a, IsEquivalence (τ.app a))
    (τ' : H.toPseudofunctor ⟶ K.toPseudofunctor.comp G') (hτ' : ∀ a, IsEquivalence (τ'.app a)) :
    ∃ (L : MonoidalHomomorphism MM MD)
      (σ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp L.toPseudofunctor),
      IsLinearBiequivalence k L.toPseudofunctor ∧ (∀ a, IsEquivalence (σ.app a)) ∧
        Nonempty (TensorOver H.toMonoidalHomomorphismData K.toMonoidalHomomorphismData
          L.toMonoidalHomomorphismData σ) := by
  have := hMM.toLocallyLinear
  have := hMD.toLocallyLinear
  have hG : G.IsLinear k := inferInstance
  have := hG.additive
  obtain ⟨L, σ, rfl, hσ, hT⟩ := exists_monoidalHomomorphism_over H K G τ hτ hH
    (fun {a b} x => ⟨(H.toPseudofunctor.mapFunctor a b).objPreimage x,
      ⟨Retract.ofIso ((H.toPseudofunctor.mapFunctor a b).objObjPreimageIso x).symm⟩⟩)
    (isMultiplicative_of_localEquivalence H K G τ) hMM hMD hD
  obtain rfl := eq_of_heq hσ
  exact ⟨L, σ, ⟨hG, G', equivalent_comp_of_dense k hK hD τ' hτ' σ hτ,
    equivalent_comp_of_dense k hH hM σ hτ τ' hτ'⟩, hτ, hT⟩

end Monoidal

end FurtherProofs.EmergentFermions

end
