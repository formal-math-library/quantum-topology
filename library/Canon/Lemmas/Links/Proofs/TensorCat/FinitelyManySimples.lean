import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra

/-!
# Finitely many simple objects in a fusion category

A fusion category has finitely many simple objects up to isomorphism. In the definition
`TensorCat.IsFusion` this is the field `finite_simples` of `TensorCat.IsMultifusion`: some finite
list of simple objects meets every isomorphism class. For a fusion category over `ℂ`,
`TensorCat.CanonicalAlgebra.fintypeSimpleClass` says that the type of isomorphism classes of simple
objects is finite. This file shows that the two conditions agree in every category, and that the
number of classes that the second one counts is the rank `TensorCat.rank`.

## Main results

* `Published.Links.FinitelyManySimples.nonempty_fintype_simpleClass_iff`: the two conditions agree.
* `Published.Links.FinitelyManySimples.isFusion_iff_nonempty_fintype_simpleClass`: a category with
  the other properties of a fusion category is a fusion category exactly when the type of classes is
  finite.
* `Published.Links.FinitelyManySimples.card_fintypeSimpleClass`: the number of classes is the rank.
-/

universe v u w

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.FinitelyManySimples

/-- The classes of simple objects form a finite type exactly when some finite list of simple objects
meets every isomorphism class, which is the field `finite_simples` of `TensorCat.IsMultifusion`. -/
theorem nonempty_fintype_simpleClass_iff (C : Type u) [Category.{v} C] [Limits.HasZeroMorphisms C] :
    Nonempty (Fintype (SimpleClass C)) ↔ ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  constructor
  · rintro ⟨h⟩
    refine ⟨Fintype.card (SimpleClass C), fun i => ((Fintype.equivFin (SimpleClass C)).symm i).out,
      fun i => inferInstance, fun X hX => ⟨Fintype.equivFin _ (SimpleClass.mk X), ?_⟩⟩
    simp only [Equiv.symm_apply_apply]
    exact Quotient.exact (Quotient.out_eq (SimpleClass.mk X)).symm
  · rintro ⟨n, S, hS, h⟩
    have : Finite (SimpleClass C) := by
      refine Finite.of_surjective (fun i : Fin n => Quotient.mk (simpleSetoid C) ⟨S i, hS i⟩)
        fun a => ?_
      obtain ⟨⟨X, hX⟩, rfl⟩ := Quotient.exists_rep a
      obtain ⟨i, ⟨e⟩⟩ := h X hX
      exact ⟨i, Quotient.sound ⟨e.symm⟩⟩
    exact ⟨Fintype.ofFinite _⟩

/-- **Finitely many simple objects.** Let a category have the other properties of a fusion category:
it is multitensor and semisimple, has enough projectives, and the endomorphisms of the unit object
are the scalars. It is a fusion category `TensorCat.IsFusion` exactly when the type of classes of
simple objects is finite, which is what `TensorCat.CanonicalAlgebra.fintypeSimpleClass` says of a
fusion category over `ℂ`. -/
theorem isFusion_iff_nonempty_fintype_simpleClass (k : Type w) [Field k] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsMultitensor k C]
    [IsSemisimple C] [EnoughProjectives C] (h : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    IsFusion k C ↔ Nonempty (Fintype (SimpleClass C)) := by
  rw [nonempty_fintype_simpleClass_iff]
  exact ⟨fun hC => hC.finite_simples,
    fun hC => { enoughProjectives := inferInstance, finite_simples := hC, unit_end := h }⟩

/-- For a fusion category over `ℂ` the number of elements of the type of classes of simple objects,
counted by `TensorCat.CanonicalAlgebra.fintypeSimpleClass`, is the rank `TensorCat.rank`. -/
theorem card_fintypeSimpleClass (B : Type u) [Category.{v} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [IsFusion ℂ B] :
    @Fintype.card (SimpleClass B) (CanonicalAlgebra.fintypeSimpleClass B) = rank B :=
  (@Nat.card_eq_fintype_card _ (CanonicalAlgebra.fintypeSimpleClass B)).symm

end Published.Links.FinitelyManySimples
