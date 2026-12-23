import Canon.Lemmas.HigherCat.DiscreteDouble
import Canon.Lemmas.HigherCat.DiscreteNerveComplete

/-!
# A category as a higher category with identity higher arrows

The nerve of a category, spread constantly along all directions but the first, is a complete
`(n + 1)`-fold Segal space when the category has no isomorphisms but identities.

## Main results

* `FurtherTheory.Condensation.isCompleteNFoldSegal_eval_nerve`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace FurtherTheory.Condensation

variable (C : Type u) [Category.{u} C]

/-- A simplicial set in which all maps are isomorphisms is strict Segal, and complete as a
simplicial space with discrete levels. -/
theorem isCompleteSegalSpace_discrete_of_const (A : Type u) :
    IsCompleteSegalSpace ((Functor.const SimplexCategoryᵒᵖ).obj A ⋙ HigherCat.discrete) :=
  ((isCompleteSegalSpace_const_iff _).2 (discrete_kanComplex A)).of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact (HigherCat.discrete.map_id A).symm)

/-- A category without isomorphisms but identities is a complete `(n + 1)`-fold Segal space with
identity higher arrows. -/
theorem isCompleteNFoldSegal_eval_nerve (n : ℕ)
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) :
    IsCompleteNFoldSegal
      (((Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).op ⋙ nerve C) ⋙
        HigherCat.discrete) := by
  let V := (Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).op ⋙ nerve C
  have hfix : ∀ (i : Fin n) (k : Fin (n + 1) → SimplexCategory),
      IsCompleteSegalSpace (((sliceFunctor i.succ k).op ⋙ V) ⋙ HigherCat.discrete) := fun i k =>
    (isCompleteSegalSpace_discrete_of_const ((nerve C).obj (op (k 0)))).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        rfl)
  refine ⟨(isNFoldSegal_comp_discrete_iff _).2 ⟨fun i k => ?_, fun i k l => ?_⟩,
    fun _ => discrete_kanComplex _, fun i => (satisfiesCSS_comp_discrete_iff _ i).2 fun k => ?_⟩
  · induction i using Fin.cases with
    | zero => exact (inferInstance : SSet.IsStrictSegal (nerve C))
    | succ i => exact (isSegalSpace_comp_discrete_iff_isStrictSegal _).1 (hfix i k).1
  · induction i using Fin.cases with
    | zero =>
      have e : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Function.Bijective ((nerve C).map f.op) := fun f => by
        rw [Subsingleton.elim f (𝟙 _), op_id, (nerve C).map_id]
        exact Function.bijective_id
      exact e _
    | succ i => exact (Function.bijective_id : Function.Bijective (id : (nerve C).obj (op (k 0)) →
        _))
  · induction i using Fin.cases with
    | zero => exact (isCompleteSegalSpace_nerve_comp_discrete_iff C).2 hC
    | succ i =>
      have h := hfix i (zeroAfter i.succ k)
      exact h

end FurtherTheory.Condensation
