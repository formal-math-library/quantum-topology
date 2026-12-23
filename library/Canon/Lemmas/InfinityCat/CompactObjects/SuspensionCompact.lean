import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.Stable.RightExactSuspension
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Suspensions and loops of compact objects

In a stable ∞-category suspension squares are determined by either of the corners `(0, 0)` and
`(1, 1)`, so suspension is an equivalence and one of these corners is compact exactly when the
other is.  Maps that preserve small colimits carry suspension squares to suspension squares.

## Main results

* `InfinityCat.isCardinalCompact_suspension_iff`: suspension and loops of compact objects.
* `InfinityCat.comp_mem_suspensionDiagrams`: images of suspension squares.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C D : SSet.{u}}

/-- **The suspension of an object of a stable ∞-category is compact exactly when the object
is.** -/
theorem isCardinalCompact_suspension_iff (hC : IsStableCategory C) (κ : Cardinal.{w})
    {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌)) :
    SSet.IsCardinalCompact.{w} κ (z.app _ (unitSquareVertex 0 0)) ↔
      SSet.IsCardinalCompact.{w} κ (z.app _ (unitSquareVertex 1 1)) := by
  have h₀ := (isEquivalence_suspensionFirstCorner_of_stable hC).isCardinalCompact_iff κ ⟨_, hz⟩
  have h₁ := (isEquivalence_suspensionLastCorner hC).isCardinalCompact_iff κ ⟨_, hz⟩
  rw [← evalAt_app_diagramVertex z, ← evalAt_app_diagramVertex z]
  exact h₀.trans h₁.symm

/-- A map of stable ∞-categories that preserves small colimits carries suspension squares to
suspension squares. -/
theorem comp_mem_suspensionDiagrams (hC : IsStableCategory C) (hD : IsStableCategory D)
    {F : C ⟶ D} (hF : SSet.PreservesSmallColimits.{w} F) {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hz : diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌)) :
    diagramVertex (z ≫ F) ∈ (suspensionDiagrams D).obj (op ⦋0⦌) := by
  have := hC.quasicategory
  have := hD.quasicategory
  rw [mem_suspensionDiagrams_iff, homOfVertex_diagramVertex_eq] at hz ⊢
  obtain ⟨⟨h₀₁, hpo⟩, h₁₀⟩ := hz
  have hzero : ∀ {x : C _⦋0⦌}, IsZeroVertex C x → IsZeroVertex D (F.app _ x) := fun h =>
    isZeroVertex_of_isStronglyInitial hD.exists_zero
      (isStronglyInitial_of_isHomInitial (isHomInitial_app_of_preservesSmallColimits hF h.1))
  refine ⟨⟨hzero h₀₁, ?_⟩, hzero h₁₀⟩
  rw [isPushoutSquare_iff_isColimitCocone] at hpo ⊢
  rw [NatTrans.comp_app_apply, ← Category.assoc]
  exact (preservesSmallColimits_iff _).1 hF (Λ[2, 0] : SSet.{u}) (fun n => inferInstance) _ _ hpo

/-- Every object of a stable ∞-category is the first and the last corner of suspension
squares. -/
theorem exists_suspensionSquare_corner (hC : IsStableCategory C) (x : C _⦋0⦌) :
    (∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ∧
        z.app _ (unitSquareVertex 0 0) = x) ∧
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
      diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ∧
        z.app _ (unitSquareVertex 1 1) = x := by
  have := hC.quasicategory
  have key : ∀ (q : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) (v : (suspensionDiagrams C : SSet.{u}) _⦋0⦌),
      ((suspensionDiagrams C).ι ≫ evalAt C q).app _ v = x →
        ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C,
          diagramVertex z ∈ (suspensionDiagrams C).obj (op ⦋0⦌) ∧ z.app _ q = x := fun q v hv =>
    ⟨homOfVertex v.1, (diagramVertex_homOfVertex_eq v.1).symm ▸ v.2,
      (evalAt_app_eq_homOfVertex_app _ _).symm.trans hv⟩
  obtain ⟨s, hs⟩ := exists_suspensionSection hC
  obtain ⟨t, -, ht, -⟩ := exists_section_homotopy_over _ (hasLiftingProperty_suspensionLastCorner hC)
  exact ⟨key _ (s.app _ x) (by rw [← NatTrans.comp_app_apply, hs]; rfl),
    key _ (t.app _ x) (by rw [← NatTrans.comp_app_apply, ht]; rfl)⟩

end InfinityCat
