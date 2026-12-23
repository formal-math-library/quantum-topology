/-
Stages with the scalar of a framing.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.CarriedStage
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.GenusZero
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.StageStart

/-!
# Stages with the scalar of a framing

A framed diagram which gives the scalar of a framing is made one of positive genus, and then the
cell of a stage. A diffeomorphism carries its base point to a given point.

## Main results

* `exists_isStageValue`: the stage.
-/

open CategoryTheory MonoidalCategory Set Kuperberg FloerAnalysis.MOV
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H L : C} [HopfObj H] {P : TypedIntegrals H L} {k : Type*} [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {X : Canon.ClosedOrientedManifold 3}
  {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {z : k}

/-- **Stages of a framed value.** A framed value of a connected manifold is the value of a stage
whose base point is a given point. -/
theorem exists_isStageValue [ConnectedSpace X.carrier]
    (h : P.IsFramedValue k (.ofOther X.orientation) F z) (w : X.carrier) :
    ∃ A : Stage X, A.IsAtPoint w ∧ IsStageValue P F A (z • 1) := by
  obtain ⟨F', g, f, α, β, χ, hF, hz⟩ := exists_isLooseElement_of_isFramedValue h
  obtain ⟨A, p, hA, hv⟩ : ∃ (A : Stage X) (p : X.carrier), A.IsAtPoint p ∧
      IsStageValue P F A (z • 1) := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · obtain ⟨F₁, f₁, α₁, β₁, χ₁, hF₁, hz₁⟩ := hz.exists_one
      exact ⟨_, _, (exists_isStageValue_of_isLooseElement one_pos (hF.trans hF₁) hz₁).choose_spec⟩
    · exact ⟨_, _, (exists_isStageValue_of_isLooseElement hg hF hz).choose_spec⟩
  obtain ⟨A', hA', hc⟩ := exists_isCarriedKeeping_isAtPoint hA w
  exact ⟨A', hA', hv.carried hc⟩

end FurtherProofs.KuperbergFramed
