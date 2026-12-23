/-
Fields on the outer ends of two intervals glued to one.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.Arcs

/-!
# Restriction of fields to two glued intervals

## Main result

* `FurtherNotions.GluedState.exists_restriction`: a field on the ends of the glued interval is given by
  fields on the two pieces that vanish at the seam.
-/

open scoped Manifold ContDiff
open Set Manifold
open BVBFV IntervalModel

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.GluedState

/-- Every form on the ends of an interval is smooth. -/
theorem isSmoothForm_ends {q : ℕ} (η : (y : Ends) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ) :
    IsSmoothForm (𝓡 0) η :=
  fun x₀ => (contDiffOn_const (c := formInChartB (𝓡 0) x₀ η 0)).congr fun y _ =>
    congrArg _ (Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) y 0)

/-- The `𝔸`-ends of the glued interval are those of the pieces. -/
theorem mem_gluedPart_iff {s₁ s₂ : Set Ends} (z : EuclideanSpace ℝ (Fin 0)) :
    (Sum.inl z ∈ gluedPart s₁ s₂ ↔ Sum.inl z ∈ s₁) ∧
      (Sum.inr z ∈ gluedPart s₁ s₂ ↔ Sum.inr z ∈ s₂) := by
  constructor <;> simp [gluedPart, outerEnds]

variable {s₁ s₂ : Set Ends} {h₁ : ∀ z, Sum.inr z ∉ s₁} {h₂ : ∀ z, Sum.inl z ∈ s₂}

/-- **Fields on the outer ends restrict to the pieces.** -/
theorem exists_restriction {s t₁ t₂ : Set Ends} (hs₁ : ∀ z, Sum.inl z ∈ s → Sum.inl z ∈ t₁)
    (hs₂ : ∀ z, Sum.inr z ∈ s → Sum.inr z ∈ t₂) {q : ℕ}
    (α : formsOn (interval (gluedPart s₁ s₂)) s q) :
    ∃ (α₁ : formsOn (interval s₁) t₁ q) (α₂ : formsOn (interval s₂) t₂ q),
      (∀ z, α₁.1 ((joined s₁ s₂ h₁ h₂).seam₁ z) = 0 ∧ α₂.1 ((joined s₁ s₂ h₁ h₂).seam₂ z) = 0) ∧
      α.1 = pullback (𝓡 0) (𝓡 0) (joined s₁ s₂ h₁ h₂).outer fun
        | Sum.inl y => (show EuclideanSpace ℝ (Fin 0) [⋀^Fin q]→L[ℝ] ℝ from α₁.1 y)
        | Sum.inr y => (show EuclideanSpace ℝ (Fin 0) [⋀^Fin q]→L[ℝ] ℝ from α₂.1 y) := by
  let η₁ : (y : Ends) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ
    | Sum.inl z => α.1 (Sum.inl z : Ends)
    | Sum.inr _ => 0
  let η₂ : (y : Ends) → TangentSpace (𝓡 0) y [⋀^Fin q]→L[ℝ] ℝ
    | Sum.inl _ => 0
    | Sum.inr z => α.1 (Sum.inr z : Ends)
  refine ⟨⟨η₁, isSmoothForm_ends _, ?_⟩, ⟨η₂, isSmoothForm_ends _, ?_⟩, fun z => ⟨rfl, rfl⟩,
    funext fun y => ContinuousAlternatingMap.ext fun v => ?_⟩
  · rintro (z | z) hz
    exacts [α.2.2 (Sum.inl z : Ends) fun h => hz (hs₁ z h), rfl]
  · rintro (z | z) hz
    exacts [rfl, α.2.2 (Sum.inr z : Ends) fun h => hz (hs₂ z h)]
  · rcases y with z | z
    · exact congrArg (α.1 (Sum.inl z : Ends))
        (funext fun i => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)
    · exact congrArg (α.1 (Sum.inr z : Ends))
        (funext fun i => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _)

end FurtherNotions.GluedState
