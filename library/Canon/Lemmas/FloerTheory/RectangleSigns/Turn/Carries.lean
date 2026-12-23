/-
One orientation of the rectangles of a class that the three turns carry with signs.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.FrameDirections
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleTurn
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.GluedFamily
import Canon.Lemmas.FloerTheory.SignedRectangles.TurnedVertices

/-!
# The turns carry the coordinates of the frames

Every rectangle has a height above a fifth or a dual height above a fifth.  So orientations of
these pieces in the frame and in the turned frame that run together up to one sign orient the
class.  When the second and the third turn relate the frames two apart in the same way, the three
turns carry this orientation to families that contain the coordinates of each frame, each turn up
to one sign (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, §8.4.3, with signs).

## Main results

* `FloerTheory.RectangleSigns.isOpenEmbedding_turned_high`: the pieces of the turned frames.
* `FloerTheory.RectangleSigns.exists_carriedCoordinates`: **the carried families**.
-/

open Set Metric Filter Topology HeegaardFloer FloerAnalysis
open FloerTheory.SignedRectangles (CarriesCoordinates fifth_lt_dualHeight)
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {J : ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {Ta Tb Tc Td : Set X} {x y z v : X}

/-- The piece of a turned frame is open in the class. -/
theorem isOpenEmbedding_turned_high (R : RectangleClass Ta Tb Tc Td x y z v) :
    IsOpenEmbedding fun a => (turnHomeomorph (J := J) R).symm
      (inclusion (sep_subset (rectangleModuli (turnedFamily J) (turnClass R))
        fun q => 1 / 5 < q.1) a) :=
  (turnHomeomorph (J := J) R).symm.isOpenEmbedding.comp (isOpenEmbedding_high _)

/-- **The carried families.**  The coordinates of the four frames above the height a fifth lie,
with the sign one, in families that the turns carry up to signs, the first orienting the class. -/
theorem exists_carriedCoordinates (R : RectangleClass Ta Tb Tc Td x y z v)
    {P₀ : Set (Set ↥{q ∈ rectangleModuli J R | 1 / 5 < q.1} × _)}
    {P₁ : Set (Set ↥{q ∈ rectangleModuli (turnedFamily J) (turnClass R) | 1 / 5 < q.1} × _)}
    {P₂ : Set (Set ↥{q ∈ rectangleModuli (turnedFamily (turnedFamily J))
      (turnClass (turnClass R)) | 1 / 5 < q.1} × _)}
    {P₃ : Set (Set ↥{q ∈ rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
      (turnClass (turnClass (turnClass R))) | 1 / 5 < q.1} × _)}
    (h₀ : GLUB.IsOrientingFamily P₀) (h₁ : GLUB.IsOrientingFamily P₁) {η₁ η₂ η₃ : ℤ}
    (hη₁ : η₁ = 1 ∨ η₁ = -1) (hη₂ : η₂ = 1 ∨ η₂ = -1)
    (h₀₁ : RunTogether η₁
      (pushCoordinates (inclusion (sep_subset (rectangleModuli J R) fun q => 1 / 5 < q.1)) 1 P₀)
      (pushCoordinates (fun a => (turnHomeomorph (J := J) R).symm
        (inclusion (sep_subset (rectangleModuli (turnedFamily J) (turnClass R))
          fun q => 1 / 5 < q.1) a)) 1 P₁))
    (h₀₂ : RunTogether η₂
      (pushCoordinates (inclusion (sep_subset (rectangleModuli J R) fun q => 1 / 5 < q.1)) 1 P₀)
      (pushCoordinates (fun a => (turnHomeomorph (J := J) R).symm
        ((turnHomeomorph (J := turnedFamily J) (turnClass R)).symm
          (inclusion (sep_subset (rectangleModuli (turnedFamily (turnedFamily J))
            (turnClass (turnClass R))) fun q => 1 / 5 < q.1) a))) 1 P₂))
    (h₁₃ : RunTogether η₃
      (pushCoordinates (inclusion (sep_subset (rectangleModuli (turnedFamily J) (turnClass R))
        fun q => 1 / 5 < q.1)) 1 P₁)
      (pushCoordinates (fun a => (turnHomeomorph (J := turnedFamily J) (turnClass R)).symm
        ((turnHomeomorph (J := turnedFamily (turnedFamily J)) (turnClass (turnClass R))).symm
          (inclusion (sep_subset (rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
            (turnClass (turnClass (turnClass R)))) fun q => 1 / 5 < q.1) a))) 1 P₃)) :
    ∃ C C₁ C₂ C₃,
      GLUB.IsOrientingFamily C ∧
      CarriesCoordinates (turnHomeomorph (J := J) R) C C₁ η₁ ∧
      CarriesCoordinates (turnHomeomorph (J := turnedFamily J) (turnClass R)) C₁ C₂ (η₁ * η₂) ∧
      CarriesCoordinates
        (turnHomeomorph (J := turnedFamily (turnedFamily J)) (turnClass (turnClass R))) C₂ C₃
        (η₁ * η₂ * η₃) ∧
      pushCoordinates (inclusion (sep_subset (rectangleModuli J R) fun q => 1 / 5 < q.1)) 1 P₀
        ⊆ C ∧
      pushCoordinates (inclusion (sep_subset (rectangleModuli (turnedFamily J) (turnClass R))
        fun q => 1 / 5 < q.1)) 1 P₁ ⊆ C₁ ∧
      pushCoordinates (inclusion (sep_subset (rectangleModuli (turnedFamily (turnedFamily J))
        (turnClass (turnClass R))) fun q => 1 / 5 < q.1)) 1 P₂ ⊆ C₂ ∧
      pushCoordinates (inclusion (sep_subset
        (rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
          (turnClass (turnClass (turnClass R)))) fun q => 1 / 5 < q.1)) 1 P₃ ⊆ C₃ := by
  set f₁ := turnHomeomorph (J := J) R
  set f₂ := turnHomeomorph (J := turnedFamily J) (turnClass R)
  set f₃ := turnHomeomorph (J := turnedFamily (turnedFamily J)) (turnClass (turnClass R))
  set ι₀ := inclusion (sep_subset (rectangleModuli J R) fun q => 1 / 5 < q.1)
  set ι₁ := inclusion (sep_subset (rectangleModuli (turnedFamily J) (turnClass R))
    fun q => 1 / 5 < q.1)
  set ι₂ := inclusion (sep_subset (rectangleModuli (turnedFamily (turnedFamily J))
    (turnClass (turnClass R))) fun q => 1 / 5 < q.1)
  set ι₃ := inclusion (sep_subset (rectangleModuli (turnedFamily (turnedFamily (turnedFamily J)))
    (turnClass (turnClass (turnClass R)))) fun q => 1 / 5 < q.1)
  set C := pushCoordinates ι₀ 1 P₀ ∪ pushCoordinates (fun a => f₁.symm (ι₁ a)) η₁ P₁
  set C₁ := pushCoordinates f₁ η₁ C ∪ pushCoordinates ι₁ 1 P₁
  set C₂ := pushCoordinates f₂ (η₁ * η₂) C₁ ∪ pushCoordinates ι₂ 1 P₂
  set C₃ := pushCoordinates f₃ (η₁ * η₂ * η₃) C₂ ∪ pushCoordinates ι₃ 1 P₃
  have hη : η₁ * η₂ = 1 ∨ η₁ * η₂ = -1 := by
    rcases hη₁ with rfl | rfl <;> rcases hη₂ with rfl | rfl <;> simp
  refine ⟨C, C₁, C₂, C₃, ?_, ?_, ?_, ?_, subset_union_left, subset_union_right,
    subset_union_right, subset_union_right⟩
  · refine isOrientingFamily_glue (isOpenEmbedding_high _) (isOpenEmbedding_turned_high R) h₀ h₁
      hη₁ (fun b => ?_) h₀₁
    rcases lt_or_ge (1 / 5 : ℝ) b.1.1 with h | h
    · exact Or.inl ⟨⟨b.1, b.2, h⟩, rfl⟩
    · exact Or.inr ⟨⟨(f₁ b).1, (f₁ b).2, fifth_lt_dualHeight b.2.1 h⟩, f₁.symm_apply_apply b⟩
  · exact carriesCoordinates_union (carriesCoordinates_push f₁)
      (carriesCoordinates_mono (carriesCoordinates_piece f₁ (inclusion_injective _) hη₁)
        subset_union_right)
  · refine carriesCoordinates_union (carriesCoordinates_push f₂)
      (carriesCoordinates_mono (carriesCoordinates_of_runTogether f₁ f₂ (inclusion_injective _)
        hη₁ (fun u a h => ?_) h₀₂) ((image_mono subset_union_left).trans subset_union_left))
    have e := congrArg (fun w => w.1.1) h
    simp only [f₁, f₂, coe_turnHomeomorph] at e
    obtain ⟨c, hc, hu⟩ := h₀.exists_mem ⟨u.1, u.2,
      by rw [← fst_turnPair_twice u.2.1, ← e]; exact a.2.2⟩
    exact ⟨_, ⟨c, hc, rfl⟩, _, hu, rfl⟩
  · refine carriesCoordinates_union (carriesCoordinates_push f₃)
      (carriesCoordinates_mono (carriesCoordinates_of_runTogether f₂ f₃ (inclusion_injective _)
        hη (fun u a h => ?_) h₁₃) ((image_mono subset_union_right).trans subset_union_left))
    have e := congrArg (fun w => w.1.1) h
    simp only [f₂, f₃, coe_turnHomeomorph] at e
    obtain ⟨c, hc, hu⟩ := h₁.exists_mem ⟨u.1, u.2,
      by rw [← fst_turnPair_twice u.2.1, ← e]; exact a.2.2⟩
    exact ⟨_, ⟨c, hc, rfl⟩, _, hu, rfl⟩

end FloerTheory.RectangleSigns

end
