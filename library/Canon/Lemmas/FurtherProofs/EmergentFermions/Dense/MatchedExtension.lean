/-
Comparisons of 2-morphisms between dense images extend to linear pseudofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.MatchedLinear
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.MatchedRestriction
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PointExtension

/-!
# Extension of comparisons between dense images

Let two pseudofunctors start at the same bicategory and end in finite semisimple 2-categories, and
let the 2-morphisms between the images of 1-morphisms under the first be compared linearly with
those under the second. If the images under the first are dense, then the comparison is given by a
linear pseudofunctor between the 2-categories: pass to the bicategory of matched retracts, on which
the first pseudofunctor is an equivalence on 1-morphisms, and extend from there.

## Main results

* `FurtherProofs.EmergentFermions.exists_pseudofunctor_of_images`: the extension.
-/

universe w₀ w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] (k : Type w₀) [Field k] [IsAlgClosed k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

/-- **A comparison of the 2-morphisms between dense images extends to a linear pseudofunctor.** -/
theorem exists_pseudofunctor_of_images (hM : IsFiniteSemisimpleTwoCategory M k)
    (hD : IsFiniteSemisimpleTwoCategory D k) {H : A ⥤ᵖ M} {K : A ⥤ᵖ D}
    (β : ImageComparison H K)
    (hβ : ∀ {a b : A} {f g : a ⟶ b} (φ ψ : H.map f ⟶ H.map g) (c : k),
      β.equiv f g (φ + c • ψ) = β.equiv f g φ + c • β.equiv f g ψ)
    (hmor : ∀ {a b : A} (x : H.obj a ⟶ H.obj b), ∃ f : a ⟶ b, Nonempty (Retract x (H.map f)))
    (hobj : ∀ X : M, Simple (𝟙 X) → ∃ (a : A) (x : H.obj a ⟶ X), ¬ IsZero x) :
    ∃ (G : M ⥤ᵖ D) (τ : K ⟶ H.comp G), G.IsLinear k ∧ (∀ a, Bicategory.IsEquivalence (τ.app a)) ∧
      ∀ {a b : A} {f g : a ⟶ b} (φ : H.map f ⟶ H.map g),
        G.OverCell (τ.naturality f) (τ.naturality g) (β.equiv f g φ) φ := by
  have := Matched.isEquivalence_source (β := β)
    (fun a b => (hD.isFiniteSemisimple a b).1.toIsIdempotentComplete) hmor
  obtain ⟨G, τ, hG, hτ⟩ := exists_pseudofunctor_of_meets hM hD (Matched.source β)
    (Matched.source_locallyLinear k) (Matched.target β) (Matched.target_locallyLinear hβ)
    fun X hX => let ⟨a, x, hx⟩ := hobj X hX; ⟨⟨a⟩, x, hx⟩
  exact ⟨G, Matched.restrict τ, ⟨fun _ _ => ⟨fun {_ _ η θ} => hG.map₂_add η θ⟩,
    fun _ _ => ⟨fun η r => hG.map₂_smul r η⟩⟩, fun a => hτ ⟨a⟩, Matched.restrict_overCell τ⟩

end FurtherProofs.EmergentFermions

end
