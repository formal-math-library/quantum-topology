import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# Connected fibres over the points of a component

The fibres of a Kan fibration over two points of one component have the same components, so
connectedness of one passes to the other; and it passes along a weak equivalence of fibrations.

## Main results

* `HigherCat.subsingleton_π₀_fibre_of_π₀_eq`
* `HigherCat.subsingleton_π₀_fibre_map`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

/-- **Connected fibres are a property of the component** of the point. -/
theorem subsingleton_π₀_fibre_of_π₀_eq {E B : SSet.{u}} [SSet.KanComplex E] [SSet.KanComplex B]
    {p : E ⟶ B} [Fibration p] {b b' : Δ[0] ⟶ B}
    (h : SSet.π₀.mk (SSet.yonedaEquiv b) = SSet.π₀.mk (SSet.yonedaEquiv b'))
    [Subsingleton (SSet.π₀ (pullback p b))] : Subsingleton (SSet.π₀ (pullback p b')) := by
  obtain ⟨e⟩ := SSet.exists_edge_of_π₀_eq h
  have := (isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (IsPullback.of_hasPullback p b)).bijective_mapπ₀.2.subsingleton
  have := (hoPullback.pathEquiv p (SSet.yonedaEquiv.symm e.edge) (g₀ := b) (g₁ := b')
    (by rw [Category.comp_id, intervalVertex_zero_comp_edge]; exact (SSet.yonedaEquiv.symm_apply_apply b).symm.trans (SSet.yonedaEquiv_symm_zero _))
    (by rw [Category.comp_id, intervalVertex_one_comp_edge]; exact (SSet.yonedaEquiv.symm_apply_apply b').symm.trans (SSet.yonedaEquiv_symm_zero _))).surjective.subsingleton
  exact (isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (IsPullback.of_hasPullback p b')).bijective_mapπ₀.1.subsingleton

/-- **Connected fibres pass along a weak equivalence of fibrations.** -/
theorem subsingleton_π₀_fibre_map {E B E' B' : SSet.{u}} [SSet.KanComplex E] [SSet.KanComplex B]
    [SSet.KanComplex E'] [SSet.KanComplex B'] {p : E ⟶ B} {p' : E' ⟶ B'} [Fibration p]
    [Fibration p'] {f : E ⟶ E'} {g : B ⟶ B'} (hf : IsWeakEquivalence f)
    (hg : IsWeakEquivalence g) (h : p ≫ g = f ≫ p') (b : Δ[0] ⟶ B)
    [Subsingleton (SSet.π₀ (pullback p b))] : Subsingleton (SSet.π₀ (pullback p' (b ≫ g))) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact (Export.isWeakEquivalence_pullback_map (g' := b ≫ g) hf (isWeakEquivalence_id _) hg h
    (Category.id_comp _).symm).bijective_mapπ₀.2.subsingleton

end HigherCat

end
