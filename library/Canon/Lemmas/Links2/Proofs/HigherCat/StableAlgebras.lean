import Canon.Bridge.Proofs.HigherCat.Morita.OuterDiagram
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good

/-!
# Stably composite algebras in a relative nerve

The proofs about higher Morita categories turn an `E_n`-monoidal quasicategory `D` into an
infinity-category over `N((Δⁿ)ᵒᵖ)`, the relative nerve of its diagram, and consider the algebras in
it that are given by stably composite sections.  These are the official composite algebras, which
exist only when relative tensor products are good.  So the space of composite algebras of `D` is
then the official one, by the embedding of the proofs.

## Main results

* `Published2.Links.StableAlgebras.isComposite_iff`: the composite algebras.
* `Published2.Links.StableAlgebras.isAlgEmbedding_moritaUpleIncl`,
  `Published2.Links.StableAlgebras.isAlgUple_moritaUple`: their spaces.
-/

open CategoryTheory InfinityCat HigherCat HigherCat.Bridge

universe u

namespace Published2.Links.StableAlgebras

variable {n : ℕ} (D : Canon.EnMonoidalQuasicategory.{u} n)

/-- The relative nerve of `D` has good relative tensor products in every direction, in the official
sense. -/
abbrev IsGood : Prop :=
  ∀ (j : Fin n) (W : SSet.{u}) (r : W ⟶ NDelta.{u} 1),
    IsUnderlyingMonoidal (diagramBase D.diagram) j r → HasGoodRelativeTensorProducts r

variable {D}

/-- Good relative tensor products give bar colimits along lines. -/
theorem IsGood.hasLineBarColimits (h : IsGood D) : D.HasLineBarColimits := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun j => j.elim0
  · refine Canon.EnMonoidalQuasicategory.hasLineBarColimits_of_hasBarColimits hn D fun j => ?_
    have hj : IsUnderlyingMonoidal (diagramBase D.diagram) j
        (diagramBase ((Canon.MultiSimplex.lineThrough j).op ⋙ D.diagram)) :=
      ⟨isDeltaMonoidal_diagramBase D, lineNerve D.diagram j, isPullback_lineNerve D.diagram j⟩
    exact (hasGoodRelativeTensorProducts_iff_hasBarColimits D j hj).1 (h j _ _ hj)

/-- **The official composite algebras are the maps given by stably composite sections**, where
relative tensor products are good.  Elsewhere there are no official composite algebras. -/
theorem isComposite_iff (I : Fin n → SimplexCategory)
    (M : NDelta.over.{u} I ⟶ Canon.relativeNerve D.diagram) :
    DeltaAlg.IsComposite (diagramBase D.diagram) I M ↔ IsGood D ∧ IsStableAlg D.diagram I M := by
  have := isDeltaMonoidal_diagramBase D
  have key (h : IsGood D) (hM : M ≫ diagramBase D.diagram = NDelta.overProj.{u} I) :=
    isComposite_iff_isStableAlg_of_hasLineBarColimits D h.hasLineBarColimits h I M hM
  refine ⟨fun h => ⟨h.2.1, (key h.2.1 h.2.2.1.1).1 h⟩, fun ⟨h, hM⟩ => (key h ?_).2 hM⟩
  obtain ⟨s, -, rfl⟩ := hM
  exact sectionAlg_diagramBase s

/-- **The embedding of the space of composite algebras** of the proofs is an official one, where
relative tensor products are good. -/
theorem isAlgEmbedding_moritaUpleIncl (h : IsGood D) :
    IsAlgEmbedding (diagramBase D.diagram) (moritaUpleIncl D) := fun K => by
  refine ⟨mono_moritaUpleIncl D _, (range_moritaUpleIncl D _).trans ?_⟩
  rw [← range_predIncl_eq]
  have e : IsStableAlg D.diagram = DeltaAlg.IsComposite (diagramBase D.diagram) :=
    funext fun I => funext fun M => propext ((isComposite_iff I M).trans (and_iff_right h)).symm
  rw [e]

/-- The space of composite algebras of `D` is the official one, where relative tensor products are
good. -/
theorem isAlgUple_moritaUple (h : IsGood D) : IsAlgUple (diagramBase D.diagram) D.moritaUple :=
  ⟨_, isAlgEmbedding_moritaUpleIncl h⟩

end Published2.Links.StableAlgebras
