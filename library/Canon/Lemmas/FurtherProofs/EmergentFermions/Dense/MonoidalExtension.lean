/-
Monoidal structures extend from the images of a dense monoidal homomorphism.
-/
import Canon.Lemmas.FurtherNotions.DeloopingExtension.OverTransformation
import Canon.Lemmas.FurtherNotions.DeloopingExtension.UnitCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.AssociativityOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ComparisonExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PentagonAxiom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PentagonOver
import Canon.TensorCat.Suspension.CompositeHomomorphism

/-!
# Extending monoidal structures

Let `H` and `K` be monoidal homomorphisms out of the same monoidal bicategory and `G` an additive
pseudofunctor between their targets, with an equivalence `τ` from `K` to `H` followed by `G`. If the
images of `H` cover all objects, and every 1-morphism between images is a retract of an image, then
`G` is a monoidal homomorphism.

## Main results

* `FurtherProofs.EmergentFermions.exists_monoidalHomomorphism_over`: the monoidal structure.
* `FurtherProofs.EmergentFermions.exists_monoidalTransformation_of_dense`: `τ` is a monoidal
  transformation for it.
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {MA : MonoidalBicategory A} {MM : MonoidalBicategory M}
  {MD : MonoidalBicategory D} (H : MonoidalHomomorphism MA MM) (K : MonoidalHomomorphism MA MD)
  (G : M ⥤ᵖ D) (τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp G) {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  [∀ a b : M, (G.mapFunctor a b).Additive]

/-- **A pseudofunctor that is monoidal on the images of a dense monoidal homomorphism is monoidal**,
and `K` lies over `H` along it. -/
theorem exists_monoidalHomomorphism_over (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a))
    (hobj : ∀ X : M, ∃ c : ObjectCover H.obj X, ∑ i, c.part i = 𝟙 (𝟙 X))
    (hmor : ∀ {a b : A} (x : H.obj a ⟶ H.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (H.map f)))
    (hm : IsMultiplicative H K G τ) (hMM : MM.IsLinear k) (hMD : MD.IsLinear k)
    (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] :
    ∃ (L : MonoidalHomomorphism MM MD)
      (σ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp L.toPseudofunctor),
      L.toPseudofunctor = G ∧ σ ≍ τ ∧ Nonempty (TensorOver H.toMonoidalHomomorphismData
        K.toMonoidalHomomorphismData L.toMonoidalHomomorphismData σ) := by
  obtain ⟨χ, square, hs⟩ := exists_comparison_over (k := k) H K G τ hτ hobj hmor hm hMM hMD hD
  have hι : IsEquivalence (K.ι.hom ≫ τ.app MA.tensorUnit.unit ≫ G.map H.ι.inv) :=
    IsEquivalence.comp ⟨_, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩ ((hτ _).comp
      (SymBicatGeneral.isEquivalence_pseudofunctor_map G ⟨_, ⟨H.ι.counit.symm⟩, ⟨H.ι.unit.symm⟩⟩))
  obtain ⟨_, ⟨u⟩, ⟨v⟩⟩ := hι
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit u v
  obtain ⟨ω, hω, ⟨T⟩⟩ := exists_assoc_over (k := k) H K G τ hτ hobj hmor hMD χ e square hs
  exact ⟨homomorphismOfTensor χ e ω hω (hta1_of_cover (k := k) G hobj hMD χ.hom hω
    (T.hta1_images hτ H.hta1 K.hta1)), τ, rfl, .rfl, ⟨⟨T.square, T.over_χ, T.over_ω⟩⟩⟩

/-- **The pseudofunctor is monoidal under the dense monoidal homomorphism**: `τ` is a monoidal
transformation from `K` to `H` followed by it. -/
theorem exists_monoidalTransformation_of_dense (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a))
    (hobj : ∀ X : M, ∃ c : ObjectCover H.obj X, ∑ i, c.part i = 𝟙 (𝟙 X))
    (hmor : ∀ {a b : A} (x : H.obj a ⟶ H.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (H.map f)))
    (hm : IsMultiplicative H K G τ) (hMM : MM.IsLinear k) (hMD : MD.IsLinear k)
    (hD : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) [∀ a b : D, HasFiniteBiproducts (a ⟶ b)] :
    ∃ (L : MonoidalHomomorphism MM MD) (hL : L.toPseudofunctor = G)
      (θ : MonoidalTransformation K (FurtherNotions.compHomomorphism H L)),
      (hL ▸ θ.toStrongTrans : K.toPseudofunctor ⟶ H.toPseudofunctor.comp G) = τ := by
  obtain ⟨L, σ, rfl, hσ, ⟨T⟩⟩ :=
    exists_monoidalHomomorphism_over (k := k) H K G τ hτ hobj hmor hm hMM hMD hD
  obtain rfl := eq_of_heq hσ
  obtain ⟨θ, hθ⟩ := MonoidalTransformationData.exists_monoidalTransformation
    (H₁ := K) (H₂ := FurtherNotions.compHomomorphism H L) σ (hτ _) T.tensorMod T.tensorMod_natural
    fun e => T.assocCube e
  exact ⟨L, rfl, θ, hθ⟩

end FurtherProofs.EmergentFermions
