/-
The partial trace over the last tensor factor kills no nonzero right ideal.
-/
import Canon.Lemmas.KazhdanWenzl.PartialTrace
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.SemisimpleDirectSum

/-!
# Nondegeneracy of the partial trace

In a semisimple tensor category, let `D` be a right dual and a left dual of `X`. The partial
trace `End (Y ⊗ X) → End Y` that closes the last strand with the coevaluation of the first
duality and the evaluation of the second kills no nonzero right ideal
(`KazhdanWenzl.exists_partialTrace_comp_ne_zero`): for every nonzero endomorphism `a` of
`Y ⊗ X` there is `w` with `E (w ≫ a) ≠ 0`. No pivotal structure is used.
-/

namespace KazhdanWenzl

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [IsAlgClosed k] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A nonzero morphism out of a finite direct sum of simple objects is nonzero on a simple
object mapping to the sum. -/
theorem exists_simple_comp_ne_zero {Z Y : C}
    (hZ : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ j, Simple (T j)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Z ≅ b.pt))
    {f : Z ⟶ Y} (hf : f ≠ 0) : ∃ (S : C) (_ : Simple S) (u : S ⟶ Z), u ≫ f ≠ 0 := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := hZ
  by_contra hne
  apply hf
  have h0 : e.inv ≫ f = 0 := hb.isColimit.hom_ext fun ⟨j⟩ => by
    have hj : (b.ι j ≫ e.inv) ≫ f = 0 := by_contra fun hj => hne ⟨T j, hT j, b.ι j ≫ e.inv, hj⟩
    simpa using hj
  rw [← cancel_epi e.inv, h0, comp_zero]

omit [IsAlgClosed k] in
/-- **The partial trace kills no nonzero right ideal.** In a semisimple tensor category, let
`D` be a right dual and a left dual of `X`. For every object `Y` and every nonzero endomorphism
`a` of `Y ⊗ X` there is an endomorphism `w` of `Y ⊗ X` such that the partial trace of `w ≫ a`
is not zero. -/
theorem exists_partialTrace_comp_ne_zero [IsTensor k C] [IsSemisimple C] (X D : C)
    [ExactPairing X D] [ExactPairing D X] (Y : C) {a : Y ⊗ X ⟶ Y ⊗ X} (ha : a ≠ 0) :
    ∃ w : Y ⊗ X ⟶ Y ⊗ X, partialTrace k (η_ X D) (ε_ D X) Y (w ≫ a) ≠ 0 := by
  let := IsLocallyFinite.toAbelian k C
  -- a simple object `S` on which `a` is not zero
  obtain ⟨S, _, u, hu⟩ := exists_simple_comp_ne_zero (exists_bicone_simple k (Y ⊗ X)) ha
  -- the mate `S ⊗ D ⟶ Y` of `u ≫ a`
  have hm : (tensorRightHomEquiv S D X Y).symm (u ≫ a) ≠ 0 := by
    intro h0
    apply hu
    rw [← (tensorRightHomEquiv S D X Y).apply_symm_apply (u ≫ a), h0]
    simp [tensorRightHomEquiv]
  -- a simple object `T` of `S ⊗ D` on which the mate is not zero, and a retraction of `Y` onto it
  obtain ⟨T, _, j, hj⟩ := exists_simple_comp_ne_zero (exists_bicone_simple k (S ⊗ D)) hm
  obtain ⟨p, hp⟩ := exists_retraction_of_bicone (exists_bicone_simple k Y) hj
  refine ⟨(tensorRightHomEquiv Y X D S).symm (p ≫ j) ≫ u, ?_⟩
  rw [Category.assoc, partialTrace_comp_eq, Equiv.apply_symm_apply]
  intro h0
  apply hj
  have h1 : (j ≫ (tensorRightHomEquiv S D X Y).symm (u ≫ a)) ≫
      ((p ≫ j) ≫ (tensorRightHomEquiv S D X Y).symm (u ≫ a)) =
      j ≫ (tensorRightHomEquiv S D X Y).symm (u ≫ a) := by
    rw [← Category.assoc, ← Category.assoc, hp, Category.id_comp]
  rw [← h1, h0, comp_zero]

end KazhdanWenzl
