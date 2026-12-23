/-
The completion of a linear monoidal category under direct sums as a product of one factor.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.TensorCat.MatCompletion
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The product of one factor

A product of one object with the unit of the completion stands for a product over `Fin 1`.  The
morphisms between such products are the morphisms of the category, and every object of the
completion is a direct sum of them.

## Main results

* `FurtherTheory.RTDefect.exists_single_homEquiv`
* `FurtherTheory.RTDefect.exists_single_biproduct`
-/

open CategoryTheory MonoidalCategory TensorCat PiTensorProduct
open scoped TensorProduct

noncomputable section

attribute [local instance] Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear

universe w v u

namespace FurtherTheory.RTDefect

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D]

/-- The object of the completion that an object of the category gives, in a product of one
factor. -/
abbrev singleObj (X : D) : Mat_ D :=
  (Mat_.embedding D).obj X ⊗ 𝟙_ (Mat_ D)

/-- The morphisms between products of one factor are the morphisms of the category. -/
theorem exists_single_homEquiv (X Y : Fin 1 → D) :
    ∃ e : (⨂[k] i, (X i ⟶ Y i)) ≃ₗ[k] (singleObj (X 0) ⟶ singleObj (Y 0)),
      ∀ f : ∀ i, X i ⟶ Y i, e (tprod k f) = (Mat_.embedding D).map (f 0) ⊗ₘ 𝟙 (𝟙_ (Mat_ D)) :=
  ⟨((subsingletonEquiv (0 : Fin 1)).trans (embeddingHomLinearEquiv k D (X 0) (Y 0))).trans
      (Linear.homCongr k (ρ_ _).symm (ρ_ _).symm), fun f => by
    change ((ρ_ _).hom ≫ (Mat_.embedding D).map (subsingletonEquiv (0 : Fin 1) (tprod k f))) ≫
      (ρ_ _).inv = _
    rw [subsingletonEquiv_apply_tprod, ← rightUnitor_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, tensorHom_id]⟩

omit k in
/-- Every object of the completion is a direct sum of products of one factor. -/
theorem exists_single_biproduct (Z : Mat_ D) :
    ∃ (m : ℕ) (X : Fin m → Fin 1 → D) (b : Limits.Bicone fun a => singleObj (X a 0)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) := by
  obtain ⟨m, a, b, ⟨hb⟩, hZ⟩ := exists_bicone_embedding Z
  refine ⟨m, fun j _ => a j,
    { pt := b.pt
      π := fun j => b.π j ≫ (ρ_ _).inv
      ι := fun j => (ρ_ _).hom ≫ b.ι j
      ι_π := fun j j' => ?_ }, ⟨Limits.isBilimitOfTotal _ ?_⟩, hZ⟩
  · rw [Category.assoc, ← Category.assoc (b.ι j), b.ι_π]
    split_ifs with h
    · subst h; simp
    · simp
  · simpa using Limits.IsBilimit.total hb

end FurtherTheory.RTDefect

end
