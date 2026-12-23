/-
Maps of bisimplicial sets with equivalent columns.
-/
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal

/-!
# Bisimplicial sets with equivalent columns

If all columns of a bisimplicial set are weakly equivalent to the first one by the degeneracies,
then so is the diagonal. Hence a map between two such bisimplicial sets that is a weak equivalence
on all rows is one on the first column.

## Main results

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_columnToDiag`: the first column and
  the diagonal.
* `FurtherProofs.MultifusionClassification.isWeakEquivalence_flip_zero`: maps of bisimplicial
  sets.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram.Bisimplicial

namespace FurtherProofs.MultifusionClassification

/-- Maps of simplices are compatible with the maps to the point. -/
theorem const_zero_comp {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') :
    (l.unop.const ⦋0⦌ 0).op ≫ f = (l'.unop.const ⦋0⦌ 0).op :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- The map from the first column of a bisimplicial set to the diagonal. -/
def columnToDiag (Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}) : Z.flip.obj (op ⦋0⦌) ⟶ diag.obj Z where
  app l := (Z.obj l).map (l.unop.const ⦋0⦌ 0).op
  naturality l l' f := by
    change (Z.map f).app _ ≫ (Z.obj l').map _ =
      (Z.obj l).map _ ≫ (Z.map f).app l ≫ (Z.obj l').map f
    rw [NatTrans.naturality_assoc, ← Functor.map_comp, const_zero_comp]

/-- If all columns are equivalent to the first one by the degeneracies, so is the diagonal. -/
theorem isWeakEquivalence_columnToDiag {Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    (hZ : ∀ m : SimplexCategory, IsWeakEquivalence (X := Z.flip.obj (op ⦋0⦌))
      (Y := Z.flip.obj (op m)) (Z.flip.map (m.const ⦋0⦌ 0).op)) :
    IsWeakEquivalence (columnToDiag Z) := by
  let β : (Functor.const SimplexCategoryᵒᵖ).obj (Z.flip.obj (op ⦋0⦌)) ⟶ Z.flip :=
    { app m := Z.flip.map (m.unop.const ⦋0⦌ 0).op
      naturality m m' f := by
        change 𝟙 _ ≫ _ = _
        rw [Category.id_comp, ← Functor.map_comp, const_zero_comp] }
  let e₁ : Z.flip.obj (op ⦋0⦌) ≅ diag.obj ((Functor.const _).obj (Z.flip.obj (op ⦋0⦌))) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  let e₂ : diag.obj Z.flip ≅ diag.obj Z :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => (Z.map f).naturality f
  exact (isWeakEquivalence_of_isIso e₁.hom).comp
    ((isWeakEquivalence_diag_map β fun m => hZ m.unop).comp (isWeakEquivalence_of_isIso e₂.hom))

/-- A map of bisimplicial sets that is a weak equivalence on all rows is one on the first column, if
all columns are equivalent to the first one by the degeneracies. -/
theorem isWeakEquivalence_flip_zero {Z M : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (α : Z ⟶ M)
    (hα : ∀ n, IsWeakEquivalence (α.app n))
    (hZ : ∀ m : SimplexCategory, IsWeakEquivalence (X := Z.flip.obj (op ⦋0⦌))
      (Y := Z.flip.obj (op m)) (Z.flip.map (m.const ⦋0⦌ 0).op))
    (hM : ∀ m : SimplexCategory, IsWeakEquivalence (X := M.flip.obj (op ⦋0⦌))
      (Y := M.flip.obj (op m)) (M.flip.map (m.const ⦋0⦌ 0).op)) :
    IsWeakEquivalence (X := Z.flip.obj (op ⦋0⦌)) (Y := M.flip.obj (op ⦋0⦌))
      (((flipFunctor _ _ _).map α).app (op ⦋0⦌)) := by
  refine (isWeakEquivalence_columnToDiag hM).of_comp_right ?_
  have e : ((flipFunctor _ _ _).map α).app (op ⦋0⦌) ≫ columnToDiag M =
      columnToDiag Z ≫ diag.map α :=
    NatTrans.ext (funext fun l => ((α.app l).naturality _).symm)
  rw [e]
  exact (isWeakEquivalence_columnToDiag hZ).comp (isWeakEquivalence_diag_map α hα)

end FurtherProofs.MultifusionClassification
