import Canon.Other.Proofs.Lemmas.Category.SplitSimpleFamily
import Canon.TensorCat.SemisimpleSpherical
import Canon.TensorCat.Simples

/-!
# Families of representatives of the simple objects

A split simple family of the proofs is a family of simple objects with scalar endomorphisms that has
exactly one member in each official isomorphism class of simple objects.
-/

open CategoryTheory

universe w v u

namespace Published3.Links.SplitSimpleFamily

variable (k : Type w) [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]

/-- The endomorphisms are scalars in the official sense. -/
theorem hasScalarEnd_iff (X : M) : Canon.HasScalarEnd_o k X ↔ IsSimpleObject k X := by
  have e : (fun c : k => c • 𝟙 X) = algebraMap k (End X) :=
    funext fun c => (Algebra.algebraMap_eq_smul_one (A := End X) c).symm
  rw [IsSimpleObject, ← e]
  exact ⟨fun h => h.1, fun h => ⟨h⟩⟩

/-- **A split simple family has one member in each class of simple objects.** -/
theorem isSplitSimpleFamily_iff {ι : Type} (r : ι → M) :
    Canon.IsSplitSimpleFamily k r ↔ (∀ i, IsSimpleObject k (r i)) ∧
      ∃ _ : ∀ i, Simple (r i), Function.Bijective fun i => TensorCat.SimpleClass.mk (r i) := by
  constructor
  · intro h
    have := h.simple
    refine ⟨fun i => (hasScalarEnd_iff k _).1 (h.hasScalarEnd i), this, fun i j e => ?_,
      fun a => ?_⟩
    · obtain ⟨e⟩ := Quotient.exact e
      by_contra hij
      exact Simple.not_isZero (r i) ((Limits.IsZero.iff_id_eq_zero _).2 (by
        rw [← e.hom_inv_id, h.hom_eq_zero i j hij e.hom, Limits.zero_comp]))
    · obtain ⟨⟨S, hS⟩, rfl⟩ := Quotient.exists_rep a
      obtain ⟨i, hi⟩ := h.exists_iso S hS
      exact ⟨i, Quotient.sound hi⟩
  · rintro ⟨h, hs, hinj, hsurj⟩
    refine ⟨hs, fun i => (hasScalarEnd_iff k _).2 (h i), fun i j hij f => ?_, fun S hS => ?_⟩
    · by_contra hf
      have := isIso_of_hom_simple hf
      exact hij (hinj (Quotient.sound ⟨asIso f⟩))
    · obtain ⟨i, hi⟩ := hsurj (TensorCat.SimpleClass.mk S)
      exact ⟨i, Quotient.exact hi⟩

end Published3.Links.SplitSimpleFamily
