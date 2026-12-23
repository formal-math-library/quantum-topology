import Canon.Lemmas.ComplementaryLemmas.GridSpectra.Restriction
import Canon.Lemmas.InfinityCat.Limits.PullbackDiagrams

/-!
# Restriction of diagrams with prescribed pullback squares

Restriction along maps of the shape that keep the given vertices and squares keeps the diagrams that
carry these to terminal objects and pullback squares.

## Main definitions and results

* `InfinityCat.restrictPullbackDiagrams`: restriction along a family of maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ComplementaryLemmas (restrictDiagrams)

noncomputable section

namespace InfinityCat

variable {J W X : SSet.{u}} {T : Set (J _⦋0⦌)} {Q : Set ((Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ J)}
  {H : J ⊗ W ⟶ J}
  (hT : ∀ (v : W _⦋0⦌), ∀ t ∈ T, (lift (𝟙 _) (const v) ≫ H).app _ t ∈ T)
  (hQ : ∀ (v : W _⦋0⦌), ∀ q ∈ Q, q ≫ lift (𝟙 _) (const v) ≫ H ∈ Q)

include hT hQ in
/-- Restriction along maps that keep the vertices and the squares keeps the diagrams. -/
theorem range_restrictDiagrams_le_pullbackDiagrams :
    Subcomplex.range ((W ◁ (pullbackDiagrams T Q X).ι) ≫ restrictDiagrams H X) ≤
      pullbackDiagrams T Q X := by
  refine range_le_fullSubcomplex _ fun p => ?_
  obtain ⟨v, F⟩ := p
  obtain ⟨h₁, h₂⟩ := (vertex_mem_fullSubcomplex_iff _).1 F.2
  refine (congrArg (· ∈ {F | (∀ t ∈ T, IsHomTerminal X ((evalAt X t).app _ F)) ∧
    ∀ q ∈ Q, IsPullbackSquare ((unitSquareTriangle 0 1).map (q ≫ homOfVertex F))
      ((unitSquareTriangle 1 0).map (q ≫ homOfVertex F))})
        (ComplementaryLemmas.restrictDiagrams_app_vertex H v F.1)).mpr ⟨fun t ht => ?_, fun q hq => ?_⟩
  · have h := h₁ _ (hT v t ht)
    rw [evalAt_app_eq_homOfVertex_app] at h
    rw [evalAt_app_diagramVertex]
    exact h
  · rw [homOfVertex_diagramVertex_eq, ← Category.assoc]
    exact h₂ _ (hQ v q hq)

/-- Restriction of diagrams along a family of maps that keep the vertices and the squares. -/
def restrictPullbackDiagrams :
    W ⊗ (pullbackDiagrams T Q X : SSet.{u}) ⟶ (pullbackDiagrams T Q X : SSet.{u}) :=
  Subcomplex.lift ((W ◁ (pullbackDiagrams T Q X).ι) ≫ restrictDiagrams H X)
    (range_restrictDiagrams_le_pullbackDiagrams hT hQ)

/-- The diagrams of the family. -/
theorem restrictPullbackDiagrams_ι :
    restrictPullbackDiagrams hT hQ ≫ (pullbackDiagrams T Q X).ι =
      (W ◁ (pullbackDiagrams T Q X).ι) ≫ restrictDiagrams H X :=
  Subcomplex.lift_ι _ _

/-- A member of the family is restriction along a map. -/
theorem lift_const_restrictPullbackDiagrams (v : W _⦋0⦌) :
    (lift (const v) (𝟙 _) ≫ restrictPullbackDiagrams hT hQ) ≫ (pullbackDiagrams T Q X).ι =
      (pullbackDiagrams T Q X).ι ≫ (MonoidalClosed.pre (lift (𝟙 _) (const v) ≫ H)).app X := by
  rw [Category.assoc, restrictPullbackDiagrams_ι, ← ComplementaryLemmas.lift_const_restrictDiagrams,
    lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, SSet.comp_const, Category.comp_id]

/-- The values of the family at a diagram. -/
theorem restrictPullbackDiagrams_value (F : (pullbackDiagrams T Q X : SSet.{u}) _⦋0⦌)
    (x : J _⦋0⦌) :
    (lift (𝟙 W) (const F) ≫ restrictPullbackDiagrams hT hQ) ≫ (pullbackDiagrams T Q X).ι ≫
        evalAt X x = (lift (const x) (𝟙 W) ≫ H) ≫ homOfVertex F.1 := by
  rw [Category.assoc, ← Category.assoc (restrictPullbackDiagrams hT hQ),
    restrictPullbackDiagrams_ι, comp_evalAt, MonoidalClosed.uncurry_natural_left, restrictDiagrams,
    MonoidalClosed.uncurry_curry]
  ext m s
  rfl

end InfinityCat
