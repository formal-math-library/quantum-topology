import Canon.Lemmas.HigherCat.LoopCriterion

/-!
# Weak equivalences detected on a fibre product

Let a map of fibre products along Kan fibrations be a weak equivalence on the two corners and on
the fibre product. Then it is a weak equivalence on the paths of the base between images of points
of the corners, so a weak equivalence of the bases when these are connected.

## Main results

* `HigherCat.isWeakEquivalence_pathsMap_of_fibreProduct`
* `HigherCat.isWeakEquivalence_base_of_fibreProduct`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

variable {T E₁ E₂ B T' E₁' E₂' B' : SSet.{u}} [SSet.KanComplex E₁] [SSet.KanComplex E₂]
  [SSet.KanComplex B] [SSet.KanComplex E₁'] [SSet.KanComplex E₂'] [SSet.KanComplex B']
  {a : T ⟶ E₁} {b : T ⟶ E₂} {p₁ : E₁ ⟶ B} {p₂ : E₂ ⟶ B} [Fibration p₁]
  (sq : IsPullback a b p₁ p₂) {a' : T' ⟶ E₁'} {b' : T' ⟶ E₂'} {p₁' : E₁' ⟶ B'}
  {p₂' : E₂' ⟶ B'} [Fibration p₁'] (sq' : IsPullback a' b' p₁' p₂') {ω : T ⟶ T'}
  {α : E₁ ⟶ E₁'} {β : E₂ ⟶ E₂'} {γ : B ⟶ B'} (ha : ω ≫ a' = a ≫ α) (hb : ω ≫ b' = b ≫ β)
  (hp₁ : p₁ ≫ γ = α ≫ p₁') (hp₂ : p₂ ≫ γ = β ≫ p₂') (hω : IsWeakEquivalence ω)
  (hα : IsWeakEquivalence α) (hβ : IsWeakEquivalence β)

include sq sq' ha hb hp₁ hp₂ hω hα hβ

/-- A weak equivalence of fibre products and of their corners is one on paths of the bases. -/
theorem isWeakEquivalence_pathsMap_of_fibreProduct (e₁ : Δ[0] ⟶ E₁) (e₂ : Δ[0] ⟶ E₂) :
    IsWeakEquivalence (pathsMap γ (e₁ ≫ p₁) (e₂ ≫ p₂)) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback p₁ p₂
  have := kanComplex_hoPullback p₁' p₂'
  have := kanComplex_hoPullback (α ≫ p₁') (β ≫ p₂')
  have := kanComplex_hoPullback (e₁ ≫ p₁) p₂
  have := kanComplex_hoPullback ((e₁ ≫ α) ≫ p₁') (β ≫ p₂')
  have hl := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  have hl' := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq'
  -- the total map
  have hR : IsWeakEquivalence (hoPullback.map α β γ hp₁ hp₂) := by
    refine hl.of_comp_left ?_
    have e : ω ≫ hoPullback.lift sq'.w = hoPullback.lift sq.w ≫ hoPullback.map α β γ hp₁ hp₂ := by
      rw [hoPullback.comp_lift, hoPullback.lift_map]
      exact hoPullback.lift_congr _ ha hb
    exact e ▸ hω.comp hl'
  let φ : hoPullback p₁ p₂ ⟶ hoPullback (α ≫ p₁') (β ≫ p₂') :=
    hoPullback.map (𝟙 _) (𝟙 _) γ (by rw [Category.id_comp, hp₁])
      (by rw [Category.id_comp, hp₂])
  have hφ : IsWeakEquivalence φ := by
    refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_hoPullback_map (Z := B') hα hβ
      (f' := α ≫ p₁') (g' := β ≫ p₂') (f := p₁') (g := p₂') (by simp) (by simp)) ?_
    refine (congrArg IsWeakEquivalence ?_).mp hR
    apply hoPullback.hom_ext <;> simp [φ]
  -- over a point of the first corner
  let φ₁ : hoPullback (e₁ ≫ p₁) p₂ ⟶ hoPullback (e₁ ≫ α ≫ p₁') (β ≫ p₂') :=
    hoPullback.map (𝟙 _) (𝟙 _) γ (by rw [Category.id_comp, Category.assoc, hp₁])
      (by rw [Category.id_comp, hp₂])
  have hφ₁ : IsWeakEquivalence φ₁ := by
    have := fibration_hoPullback_fst p₁ p₂
    have := fibration_hoPullback_fst (α ≫ p₁') (β ≫ p₂')
    refine isWeakEquivalence_of_isPullback_of_isPullback hφ (by simp [φ])
      (isPullback_hoPullback_map_fst e₁ (α ≫ p₁') (β ≫ p₂'))
      (isPullback_hoPullback_map_fst e₁ p₁ p₂) ?_ (by simp [φ₁])
    apply hoPullback.hom_ext <;> simp [φ₁, φ]
  -- over a point of the second corner
  have := fibration_hoPullback_snd (e₁ ≫ p₁) p₂
  have := fibration_hoPullback_snd (e₁ ≫ α ≫ p₁') (β ≫ p₂')
  have := kanComplex_hoPullback (e₁ ≫ α ≫ p₁') (β ≫ p₂')
  have h₂ : IsWeakEquivalence (hoPullback.map (f := e₁ ≫ p₁) (g := e₂ ≫ p₂)
      (f' := e₁ ≫ α ≫ p₁') (g' := e₂ ≫ β ≫ p₂') (𝟙 _) (𝟙 _) γ
      (by rw [Category.id_comp, Category.assoc, hp₁])
      (by rw [Category.id_comp, Category.assoc, hp₂])) := by
    refine isWeakEquivalence_of_isPullback_of_isPullback hφ₁ (by simp [φ₁])
      (isPullback_hoPullback_map_snd e₂ (e₁ ≫ α ≫ p₁') (β ≫ p₂'))
      (isPullback_hoPullback_map_snd e₂ (e₁ ≫ p₁) p₂) ?_ (by simp)
    apply hoPullback.hom_ext <;> simp [φ₁]
  refine (congrArg (fun q : hoPullback (e₁ ≫ p₁) (e₂ ≫ p₂) ⟶ _ ↦ IsWeakEquivalence q) ?_).mp
    (h₂.comp (isWeakEquivalence_hoPullback_map (Z := B') (isWeakEquivalence_id Δ[0])
      (isWeakEquivalence_id Δ[0]) (f' := e₁ ≫ α ≫ p₁') (g' := e₂ ≫ β ≫ p₂')
      (f := (e₁ ≫ p₁) ≫ γ) (g := (e₂ ≫ p₂) ≫ γ) (by simp [hp₁]) (by simp [hp₂])))
  apply hoPullback.hom_ext <;> simp [pathsMap]

/-- **A weak equivalence of fibre products and of their corners is one of connected bases.** -/
theorem isWeakEquivalence_base_of_fibreProduct [Subsingleton (SSet.π₀ B)]
    [Subsingleton (SSet.π₀ B')] (e₁ : Δ[0] ⟶ E₁) (e₂ : Δ[0] ⟶ E₂) : IsWeakEquivalence γ :=
  isWeakEquivalence_of_connected_of_loops γ (x := e₁ ≫ p₁)
    ((isWeakEquivalence_pathsMap_iff γ (e₁ ≫ p₁) (Subsingleton.elim _ _)).1
      (isWeakEquivalence_pathsMap_of_fibreProduct sq sq' ha hb hp₁ hp₂ hω hα hβ e₁ e₂))

end HigherCat

end
