/-
Maps that slide the points of a diagram along its free arcs.
-/
import Canon.Lemmas.FloerLinks.SameLink.Events
import Canon.Lemmas.FloerLinks.SameLink.FinalStage
import Canon.Lemmas.FloerLinks.SameLink.Stretch
import Canon.Lemmas.FloerLinks.TraceMatching.FreeArcs

/-!
# Slides along free arcs

A map slides the points of a diagram if it leaves every free point on its arc of free points.  A
homeomorphism that fixes the corners and keeps every segment does so.

## Main definitions

* `FloerLinks.InnerMoves.Slides`: such maps.

## Main results

* `FloerLinks.InnerMoves.Slides.comp`: composites slide.
* `FloerLinks.InnerMoves.slides_of_keeps`: keeping the segments is sliding.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink TraceMatching

variable {D : DrawnDiagram}

/-- Every free point and its image are joined by free points. -/
def Slides (D : DrawnDiagram) (φ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ x ∈ freeSupport D, JoinedIn (freeSupport D) (φ x) x

/-- One slide after another. -/
theorem Slides.comp {φ χ : ℝ × ℝ → ℝ × ℝ} (hφ : Slides D φ) (hχ : Slides D χ) :
    Slides D (φ ∘ χ) := fun x hx =>
  (hφ _ (hχ x hx).source_mem).trans (hχ x hx)

/-- Free points of a segment are off the crossing on it. -/
theorem point_mem_freeSupport {e : Fin D.numEdges} {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (h : ∀ c, ∀ r ∈ Icc (0 : ℝ) 1, point D e r = crossPt D c → y ≠ r) :
    point D e y ∈ freeSupport D :=
  ⟨point_mem_diagramSupport hy, fun c hc => h c y hy (eq_crossPt hc.1 hc.2) rfl⟩

/-- **Keeping the segments is sliding.** -/
theorem slides_of_keeps {G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hG : ∀ e, G (D.tail e) = D.tail e ∧
      G '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e)) :
    Slides D G := by
  intro x hx
  obtain ⟨e, he⟩ := mem_iUnion.1 hx.1
  obtain ⟨a, ha, rfl⟩ := mem_segment_iff.1 he
  obtain ⟨g, -, hm, h₀, h₁, heq⟩ := exists_segment_param hG e
  have hga := mapsTo_of_ends hm h₀ h₁ ha
  -- the crossing on the segment is fixed
  have hfix : ∀ c, ∀ r ∈ Icc (0 : ℝ) 1, point D e r = crossPt D c → g r = r := fun c r hr hrc => by
    have hX : G (crossPt D c) = crossPt D c := eq_crossPt
      ((hG _).2.subset (mem_image_of_mem G (crossPt_mem c).1))
      ((hG _).2.subset (mem_image_of_mem G (crossPt_mem c).2))
    exact point_injective e ((heq r hr).symm.trans ((congrArg G hrc).trans (hX.trans hrc.symm)))
  have hfree : ∀ y ∈ segment ℝ (g a) a, point D e y ∈ freeSupport D := by
    intro y hy
    rw [segment_eq_uIcc] at hy
    have hyI : y ∈ Icc (0 : ℝ) 1 := ordConnected_Icc.uIcc_subset hga ha hy
    refine point_mem_freeSupport hyI fun c r hr hrc hyr => ?_
    subst hyr
    have hne : a ≠ y := fun h => hx.2 c (h ▸ hrc ▸ crossPt_mem c)
    have hyf := hfix c y hr hrc
    rcases hne.lt_or_gt with h | h
    · have := hm ha hr h
      rw [hyf] at this
      rcases le_total (g a) a with h' | h'
      · rw [uIcc_of_le h'] at hy
        linarith [hy.2]
      · rw [uIcc_of_ge h'] at hy
        linarith [hy.2]
    · have := hm hr ha h
      rw [hyf] at this
      rcases le_total (g a) a with h' | h'
      · rw [uIcc_of_le h'] at hy
        linarith [hy.1]
      · rw [uIcc_of_ge h'] at hy
        linarith [hy.1]
  rw [heq a ha]
  have hpc : IsPathConnected (point D e '' segment ℝ (g a) a) :=
    ((convex_segment _ _).isPathConnected ⟨_, left_mem_segment ℝ _ _⟩).image
      AffineMap.lineMap_continuous
  exact (hpc.joinedIn _ (mem_image_of_mem _ (left_mem_segment ℝ _ _)) _
    (mem_image_of_mem _ (right_mem_segment ℝ _ _))).mono (image_subset_iff.2 hfree)

end FloerLinks.InnerMoves
