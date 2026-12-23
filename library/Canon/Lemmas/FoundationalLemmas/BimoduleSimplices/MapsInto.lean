import Canon.InfinityCat.BimoduleCategory
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Maps into a bimodule category

A family of maps from the simplices of the interval to a symmetric monoidal infinity-category,
indexed by any simplicial set, is a family of bimodules exactly when it lies over the base, is
constant at the two algebras on the ends and is an algebra at every vertex.

## Main results

* `FoundationalLemmas.BimoduleSimplices.range_le_bimoduleCategory_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits Opposite

noncomputable section

namespace FoundationalLemmas.BimoduleSimplices

open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory

variable {S : SymmetricMonoidalInfinityCategory.{u}} (A B : S.AssociativeAlgebraObject)

/-- A map lands in the category of `A`-`B`-bimodules exactly when it is constant over the base
and at the two ends and its values at vertices are algebras. -/
theorem range_le_bimoduleCategory_iff {K : SSet.{u}}
    (g : K ⟶ (ihom (NDelta.over.{u} fun _ : Fin 1 => ⦋1⦌)).obj S.deltaTotal) :
    Subcomplex.range g ≤ S.bimoduleCategory A B ↔
      g ≫ (ihom _).map S.deltaProj =
          SSet.const (homVertexEquiv _ _ (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌)) ∧
        g ≫ (MonoidalClosed.pre (NDelta.endpoint.{u} 0)).app S.deltaTotal =
          SSet.const (homVertexEquiv _ _ A.1) ∧
        g ≫ (MonoidalClosed.pre (NDelta.endpoint.{u} 1)).app S.deltaTotal =
          SSet.const (homVertexEquiv _ _ B.1) ∧
        ∀ v : K _⦋0⦌, IsDeltaAlg (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌) S.deltaProj
          ((homVertexEquiv _ _).symm (g.app _ v)) := by
  constructor
  · intro h
    have hD : Subcomplex.range g ≤ DeltaAlg (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌)
        S.deltaProj := h.trans (inf_le_left.trans inf_le_left)
    refine ⟨?_, ?_, ?_, fun v => ?_⟩
    · rw [← Subcomplex.lift_ι g (hD.trans inf_le_left), Category.assoc, fibre_ι_comp, comp_const]
    · rw [← Subcomplex.lift_ι g (h.trans (inf_le_left.trans inf_le_right)), Category.assoc,
        fibre_ι_comp, comp_const]
    · rw [← Subcomplex.lift_ι g (h.trans inf_le_right), Category.assoc, fibre_ι_comp, comp_const]
    · exact (vertex_mem_fullSubcomplex_iff _).1 ((hD _ ⟨v, rfl⟩).2)
  · rintro ⟨hb, h0, h1, hv⟩
    exact le_inf (le_inf (le_inf (range_le_fibre _ _ g hb) (range_le_fullSubcomplex g hv))
      (range_le_fibre _ _ g h0)) (range_le_fibre _ _ g h1)

end FoundationalLemmas.BimoduleSimplices
