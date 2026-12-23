import Canon.Lemmas.FoundationalLemmas.SiftedComplete.CofinalRestriction
import Canon.Lemmas.InfinityCat.PushToEnd
import Canon.Lemmas.FurtherNotions.PointCompact.ColimitTotals

/-!
# The start of a colimit cocone of spaces

A cocone `h` on `K` in the universe of left families is also a diagram on `K × Δ¹`, which has a
cocone with the same apex.  If that apex is the colimit of the constant diagram on `K`, this cocone
is a colimit cocone together with `h`, as the end of `K × Δ¹` is cofinal.  Hence the total object of
the diagram on `K` is that of the diagram on `K × Δ¹`, up to weak equivalence.

## Main results

* `FurtherNotions.isCofinal_ι₁`: the end of a cylinder is cofinal.
* `FurtherNotions.isWeakEquivalence_start_of_isColimitCocone`: the weak equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat InfinityFoundations CoherentNerve InfinityCat.LeftStraighten
  InfinityCat.LeftStraighten.Family FoundationalLemmas.SigmaInfinity

noncomputable section

namespace FurtherNotions

/-- The end of a cylinder is cofinal. -/
theorem isCofinal_ι₁ (K : SSet.{u}) : IsCofinal (ι₁ : K ⟶ K ⊗ Δ[1]) := by
  obtain ⟨m, h₀, h₁, -, h⟩ := exists_pushToEnd K
  exact isCofinal_of_retraction _ (fst _ _) (ι₁_fst K) m h₀ h₁ h

/-- **The start of a colimit cocone of spaces** is a weak equivalence on total objects, when the
apex is the colimit of the constant diagram. -/
theorem isWeakEquivalence_start_of_isColimitCocone {S : SSet.{u}}
    {h : SSet.uliftFunctor.{u + 1, u}.obj S ⊗ Δ[1] ⟶ leftUniverse.{u}} {x : leftUniverse.{u} _⦋0⦌}
    (hh : InfinityCat.IsColimitCocone h x) (hx : InfinityCat.IsColimitCocone
      (SSet.const x : SSet.uliftFunctor.{u + 1, u}.obj S ⊗ Δ[1] ⟶ leftUniverse.{u}) x) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd spaceFamily.{u}.proj h) ι₀) := by
  have : Quasicategory leftUniverse.{u} := exists_universe_equivalence.1
  obtain ⟨m, hm₀, hm₁, hm, hm'⟩ := exists_pushToEnd (SSet.uliftFunctor.{u + 1, u}.obj S)
  let t := uliftTensorIso S ⦋1⦌
  have t₀ : ι₀ ≫ t.hom = SSet.uliftFunctor.{u + 1, u}.map (ι₀ : S ⟶ S ⊗ Δ[1]) := rfl
  have t₁ : ι₁ ≫ t.hom = SSet.uliftFunctor.{u + 1, u}.map (ι₁ : S ⟶ S ⊗ Δ[1]) := rfl
  let c := t.inv ▷ Δ[1] ≫ m ≫ h
  have hc₁ : ι₁ ≫ c = const x := by
    simp only [c]
    rw [ι₁_comp_assoc, reassoc_of% hm₁, hh.1]
    simp
  have hc₀ : ι₀ ≫ c = t.inv ≫ h := by
    simp only [c]
    rw [ι₀_comp_assoc, reassoc_of% hm₀]
  have r₀ : SSet.uliftFunctor.{u + 1, u}.map (ι₀ : S ⟶ S ⊗ Δ[1]) ▷ Δ[1] ≫ c = h := by
    rw [← t₀]
    simp only [c]
    rw [← comp_whiskerRight_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      reassoc_of% hm]
  have r₁ : SSet.uliftFunctor.{u + 1, u}.map (ι₁ : S ⟶ S ⊗ Δ[1]) ▷ Δ[1] ≫ c = const x := by
    rw [← t₁]
    simp only [c]
    rw [← comp_whiskerRight_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      reassoc_of% hm', hh.1]
    simp
  have hcof : IsCofinal (SSet.uliftFunctor.{u + 1, u}.map (ι₁ : S ⟶ S ⊗ Δ[1])) := by
    rw [← t₁]
    exact (isCofinal_ι₁ _).comp_iso t
  have hc : InfinityCat.IsColimitCocone c x :=
    (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal hcof hc₁).1 (by rwa [r₁])
  have key := isWeakEquivalence_fst_of_isColimitCocone ι₀ hc (by rwa [r₀])
  exact isWeakEquivalence_fst_of_iso t.symm (Iso.refl _) hc₀.symm (by rw [← t₀]; simp) key

end FurtherNotions

end
