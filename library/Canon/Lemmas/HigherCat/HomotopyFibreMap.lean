import Canon.Lemmas.HigherCat.HomotopyFibreComparison

/-!
# Equivalences of homotopy fibres

A square of Kan complexes whose vertical maps are weak equivalences gives a weak equivalence from
the homotopy fibre of the top map over a point to that of the bottom map over any point in the
component of the image, over the sources up to homotopy.

## Main results

* `HigherCat.exists_hoPullback_map`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

variable {X X' Z Z' : SSet.{u}} [SSet.KanComplex X] [SSet.KanComplex X'] [SSet.KanComplex Z]
  [SSet.KanComplex Z'] {f : X ⟶ Z} {f' : X' ⟶ Z'} {α : X ⟶ X'} {γ : Z ⟶ Z'}

/-- **Homotopy fibres along a square of weak equivalences**, as spaces over the sources. -/
theorem exists_hoPullback_map (hα : IsWeakEquivalence α) (hγ : IsWeakEquivalence γ)
    (w : f ≫ γ = α ≫ f') {y : Δ[0] ⟶ Z} {y' : Δ[0] ⟶ Z'}
    (hy : SSet.π₀.mk (SSet.yonedaEquiv (y ≫ γ)) = SSet.π₀.mk (SSet.yonedaEquiv y')) :
    ∃ e : hoPullback f y ⟶ hoPullback f' y', IsWeakEquivalence e ∧
      HomotopyClass.mk (e ≫ hoPullback.fst f' y') = HomotopyClass.mk (hoPullback.fst f y ≫ α) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_pathSpace Z'
  obtain ⟨d⟩ := nonempty_edge_of_π₀_mk_eq Z' hy
  obtain ⟨η, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨d⟩
  rw [const_yonedaEquiv] at h₀ h₁
  let g := f' ≫ pathSpace.const Z'
  have hg : ∀ j, g ≫ pathSpace.ev Z' j = 𝟙 X' ≫ f' := fun j => by
    rw [Category.assoc, pathSpace.const_ev, Category.comp_id, Category.id_comp]
  let a := hoPullback.map (f := f) (g := y) (f' := f') (g' := y ≫ γ) α (𝟙 _) γ w
    (Category.id_comp _).symm
  let b₀ := hoPullback.map (f := g) (g := η) (f' := f') (g' := y ≫ γ) (𝟙 _) (𝟙 _)
    (pathSpace.ev Z' 0) (hg 0) (h₀.trans (Category.id_comp _).symm)
  let b₁ := hoPullback.map (f := g) (g := η) (f' := f') (g' := y') (𝟙 _) (𝟙 _)
    (pathSpace.ev Z' 1) (hg 1) (h₁.trans (Category.id_comp _).symm)
  have ha : IsWeakEquivalence a :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hα (isWeakEquivalence_id _) hγ w
      (Category.id_comp _).symm
  have hb₀ : IsWeakEquivalence b₀ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev Z' 0) _ _
  have hb : IsWeakEquivalence b₁ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) (isWeakEquivalence_pathSpace_ev Z' 1) _ _
  have := kanComplex_hoPullback f' (y ≫ γ)
  have := kanComplex_hoPullback g η
  obtain ⟨j, h₁, h₂⟩ := hb₀.exists_homotopyInverse
  refine ⟨a ≫ j ≫ b₁, ha.comp ((isWeakEquivalence_of_homotopyInverse j b₀ h₂ h₁).comp hb), ?_⟩
  have e : (a ≫ j ≫ b₁) ≫ hoPullback.fst f' y' =
      a ≫ (j ≫ b₀) ≫ hoPullback.fst f' (y ≫ γ) := by
    simp only [Category.assoc, b₀, b₁, hoPullback.map_fst]
  rw [e]
  refine (HomotopyClass.mk_comp_congr_right a (HomotopyClass.mk_comp_congr_left h₂ _)).trans ?_
  rw [Category.id_comp, hoPullback.map_fst]

end HigherCat
