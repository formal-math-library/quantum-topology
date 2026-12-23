/-
Simple objects that form a group are invertible.
-/
import Canon.CategoryTheory.Bicategory.TwoCore
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Mathlib.CategoryTheory.Simple

/-!
# Inverses of simple objects

If the classes of simple objects of a monoidal 2-category form a group under the tensor product,
then every simple object is invertible.

* `FurtherProofs.EmergentFermions.exists_inverse_of_group`
-/

universe w v u

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D}
  [∀ a b : D, Preadditive (a ⟶ b)]

/-- **Simple objects that form a group are invertible.** -/
theorem exists_inverse_of_group {Γ : Type*} [Group Γ] {R : Γ → D}
    (hR : ∀ X : D, Simple (𝟙 X) → ∃ g, Nonempty (Bicategory.Equivalence X (R g)))
    (h₁ : ∃ e : MD.tensorUnit.unit ⟶ R 1, Bicategory.IsEquivalence e)
    (p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)) (hp : ∀ a b, Bicategory.IsEquivalence (p a b))
    {X : D} (hX : Simple (𝟙 X)) : ∃ Y : D,
      Nonempty (Bicategory.Equivalence (MD.tensorObj X Y) MD.tensorUnit.unit) ∧
        Nonempty (Bicategory.Equivalence (MD.tensorObj Y X) MD.tensorUnit.unit) := by
  obtain ⟨g, ⟨e⟩⟩ := hR X hX
  have he : Bicategory.IsEquivalence e.hom := ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  have key {a b : Γ} (h : a * b = 1) {A B : D} {f : A ⟶ R a} (hf : Bicategory.IsEquivalence f)
      {f' : B ⟶ R b} (hf' : Bicategory.IsEquivalence f') :
      Nonempty (Bicategory.Equivalence (MD.tensorObj A B) MD.tensorUnit.unit) := by
    obtain ⟨e₁, e', ⟨η⟩, ⟨ε⟩⟩ := h₁
    have h' := hp a b
    generalize p a b = q at h'
    revert q
    rw [h]
    intro q hq
    obtain ⟨r, ⟨η'⟩, ⟨ε'⟩⟩ :=
      (SymBicatGeneral.isEquivalence_tensorHom MD.toTensorAssociator hf hf').comp
        (hq.comp (g := e') ⟨e₁, ⟨ε.symm⟩, ⟨η.symm⟩⟩)
    exact ⟨.mkOfAdjointifyCounit η' ε'⟩
  exact ⟨R g⁻¹, key (mul_inv_cancel g) he (.id _), key (inv_mul_cancel g) (.id _) he⟩

end FurtherProofs.EmergentFermions
