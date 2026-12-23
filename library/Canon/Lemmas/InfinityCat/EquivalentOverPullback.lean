import Canon.Lemmas.InfinityCat.EquivalencePullback

/-!
# Natural equivalences over a base change

Natural equivalence over the base of an inner fibration is reflexive.  Two maps to a base change
that agree over the new base are naturally equivalent over it if they are after the map to the
total space.

## Main results

* `InfinityCat.AreNaturallyEquivalentOver.refl`
* `InfinityCat.AreNaturallyEquivalentOver.of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Natural equivalence over the base of an inner fibration is reflexive. -/
theorem AreNaturallyEquivalentOver.refl {K X S : SSet.{u}} (p : X ⟶ S) [InnerFibration p]
    (F : K ⟶ X) : AreNaturallyEquivalentOver p F F :=
  areNaturallyEquivalentOver_of_transformation (fst K Δ[1] ≫ F) (by rw [ι₀_fst_assoc])
    (by rw [ι₁_fst_assoc]) (by rw [Category.assoc]) fun k =>
    isInvertibleEdge_of_edge_eq (f := Edge.id (F.app _ k)) (component_fst_comp F k).symm
      (isInvertibleEdge_id _)

/-- **Natural equivalences over a base change** are those over the base with the right images. -/
theorem AreNaturallyEquivalentOver.of_isPullback {K X' X S' S : SSet.{u}} {t : X' ⟶ X}
    {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback t p' p g) {F G : K ⟶ X'}
    (hFG : F ≫ p' = G ≫ p') (h : AreNaturallyEquivalentOver p (F ≫ t) (G ≫ t)) :
    AreNaturallyEquivalentOver p' F G := by
  have := h.innerFibration
  have : InnerFibration p' := ⟨MorphismProperty.of_isPullback sq this.1⟩
  obtain ⟨θ, h₀, h₁, hθ, hθi⟩ := h.exists_invertibleTransformation
  have w : θ ≫ p = (fst K Δ[1] ≫ F ≫ p') ≫ g := by
    rw [hθ]
    simp only [Category.assoc, sq.w]
  refine areNaturallyEquivalentOver_of_transformation (sq.lift θ (fst _ _ ≫ F ≫ p') w)
    (sq.hom_ext ?_ ?_) (sq.hom_ext ?_ ?_) (sq.lift_snd _ _ _) fun k => ?_
  · rw [Category.assoc, sq.lift_fst, h₀]
  · rw [Category.assoc, sq.lift_snd, ι₀_fst_assoc]
  · rw [Category.assoc, sq.lift_fst, h₁]
  · rw [Category.assoc, sq.lift_snd, ι₁_fst_assoc, hFG]
  · refine isInvertibleEdge_of_isPullback sq _ (isInvertibleEdge_of_edge_eq ?_ (hθi k))
      (app_component_eq (sq.lift_snd _ _ _) k)
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
    rw [Category.assoc, sq.lift_fst]
    rfl

end InfinityCat
