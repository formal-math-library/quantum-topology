import Canon.Lemmas.FurtherNotions.RanRepresentations.DisjointSubsets

/-!
# One cluster

The families of disjoint subsets with one cluster are the finite subsets, so the prestack over them
is the prestack `W_Ran` over the Ran space.

## Main results

* `FurtherNotions.isIso_disjointSpread_toRan`: the prestack over families with one cluster.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSpectral
  SatakeTheory

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- The union of one subset is the subset. -/
theorem disjointSubsets.isIso_union : IsIso (disjointSubsets.union X 0) := by
  have hc (c d : LanglandsTheory.RanTuples.Labels.{u} 0) : c = d :=
    ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  have hu (R) (S : (disjointSubsets X 0).toFunctor.obj R) (c) :
      ((disjointSubsets.union X 0).app R S).1 = (S.1 c).1 :=
    Set.Subset.antisymm (Set.iUnion_subset fun d => (congrArg (fun c => (S.1 c).1) (hc d c)).le)
      (Set.subset_iUnion (fun c => (S.1 c).1) c)
  have h : ∀ R, IsIso ((disjointSubsets.union X 0).app R) := fun R =>
    (isIso_iff_bijective _).2 ⟨fun S S' h => Subtype.ext (funext fun c => Subtype.ext
      ((hu R S c).symm.trans ((congrArg Subtype.val h).trans (hu R S' c)))), fun S =>
        ⟨⟨fun _ => S, fun c d h => (h (hc c d)).elim⟩, Subtype.ext (hu R _ ⟨0⟩)⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- A prestack over families that are the finite subsets is the one over the Ran space. -/
theorem spreadOver.isIso_toRan {T : Prestack k} (t : T ⟶ Prestack.ranSpace X) [IsIso t] :
    IsIso (toRan X W t) := by
  refine ⟨lift (𝟙 _) (ranSpreadProj X W ≫ inv t) ?_, hom_ext ?_ ?_, lift_toRan _ _ _⟩
  · rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, lift_toRan, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, lift_toBase, ← Category.assoc, toRan_proj, Category.assoc,
      IsIso.hom_inv_id, Category.id_comp, Category.comp_id]

/-- **With one cluster the prestack is the one over the Ran space.** -/
theorem isIso_disjointSpread_toRan : IsIso (spreadOver.toRan X W (disjointRan.union X 0)) := by
  have := disjointSubsets.isIso_union X
  have : IsIso (disjointRan.union X 0) :=
    inferInstanceAs (IsIso ((functorDeRham k).map (disjointSubsets.union X 0)))
  exact spreadOver.isIso_toRan X W _

end FurtherNotions

end
