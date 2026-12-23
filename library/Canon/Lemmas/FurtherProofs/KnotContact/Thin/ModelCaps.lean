/-
Capping operators for the structure of the quadric.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CappingExists
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.UniformCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.KnotFamily

/-!
# Capping operators for the model

Linear isometries keep the structure of the quadric, so it has capping operators for the chords of
all knots that turn with the chords.  They serve each family of thin knots.

## Main results

* `KnotContact.Thin.exists_isUniformCapping`: capping operators for all knots.
* `KnotContact.IsUniformCapping.isCapping`: those of a family of thin knots.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- Isometries keep the structure of the quadric. -/
theorem KnotIsometry.carry_quadricStructure {K K' : SpaceKnot} (σ : KnotIsometry K K')
    (k : ℝ → ℝ) :
    σ.carry (quadricStructure fun q => k ‖q‖) = quadricStructure fun q => k ‖q‖ := by
  funext x
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := σ.lift.surjective x
  obtain ⟨v, rfl⟩ := σ.lift.surjective v
  rw [carry_lift, σ.lift_apply x, σ.lift_apply v]
  have h1 : direction (σ.map x.1, σ.map x.2) = σ.map (direction x) := by simp [direction]
  have h2 : level (σ.map x.1, σ.map x.2) = level x := by simp [level, h1]
  have h3 : foot (σ.map x.1, σ.map x.2) = σ.map (foot x) := by simp [foot, h1, h2]
  simp only [quadricStructure, planarStructure, h1, h2, h3, σ.map.norm_map]
  simp [lift_apply]

/-- **Capping operators for the model**, for the chords of all knots. -/
theorem Thin.exists_isUniformCapping : ∃ cap, IsUniformCapping cap modelStructure :=
  KnotContact.exists_isUniformCapping fun _ _ σ =>
    σ.carry_quadricStructure fun r => Real.smoothTransition (5 - r ^ 2)

/-- Capping operators for all knots serve a family of thin knots. -/
theorem IsUniformCapping.isCapping {cap : ∀ K : SpaceKnot, ReebChord K → EndOperator}
    {J : Phase → Phase →L[ℝ] Phase} (h : IsUniformCapping cap J) (hJ : IsCylindrical J)
    {n M q : ℕ} {T : Thin.KnotFamily n M q}
    (hp : ∀ β, β.IsClosed M → HasMorseLinkChords (T.knot β) (T.base β)) :
    T.IsCapping (fun β => cap (T.knot β)) J where
  exists_eq β hβ c := h.exists_eq (nonempty_framedCapping hJ (hp β hβ) c)
  carry _ _ _ _ _ hU c hc := h.eq_of_jet_eq (c.jet_carry hU hc)

end KnotContact

end
