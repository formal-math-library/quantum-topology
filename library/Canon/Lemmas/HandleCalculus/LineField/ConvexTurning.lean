/-
Turning along segments of convex sets.
-/
import Canon.Lemmas.HandleCalculus.LineField.TriangleTurning

/-!
# Turning in convex sets

On a convex set on which a function is continuous and has no zero the turning along segments is
the difference of one function, so it adds up, and along the image of a segment in such a set it
only depends on the ends.

## Main results

* `Complex.segTurn_add`: it adds up.
* `Complex.segTurn_comp`: it depends only on the ends of a path in a convex set.
* `Complex.segTurn_mul_exp`: a factor with a logarithm adds its change.
-/

open Set

namespace Complex

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V]
  [ContinuousSMul ℝ V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
  [ContinuousSMul ℝ W] {F : V → ℂ} {C : Set V}

/-- A function without zeros on a convex set has a logarithm there, which gives the turning. -/
theorem exists_log_segTurn (hC : Convex ℝ C) (hF : ContinuousOn F C) (h0 : ∀ x ∈ C, F x ≠ 0) :
    ∃ l : V → ℂ, ContinuousOn l C ∧ (∀ x ∈ C, exp (l x) = F x) ∧
      ∀ x ∈ C, ∀ y ∈ C, segTurn F x y = (l y).im - (l x).im := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, continuousOn_empty _, by simp, by simp⟩
  obtain ⟨l, hl, hle⟩ := exists_continuousOn_log_of_starConvex (hC.starConvex ha) ha hF h0
  exact ⟨l, hl, hle, fun x hx y hy => by
    rw [segTurn_eq (hC.segment_subset hx hy) hl hle, sub_im]⟩

/-- Turnings add up on a convex set without zeros. -/
theorem segTurn_add (hC : Convex ℝ C) (hF : ContinuousOn F C) (h0 : ∀ x ∈ C, F x ≠ 0) {x y z : V}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) :
    segTurn F x y + segTurn F y z = segTurn F x z := by
  obtain ⟨l, -, -, hl⟩ := exists_log_segTurn hC hF h0
  rw [hl x hx y hy, hl y hy z hz, hl x hx z hz]
  ring

/-- Along a path in a convex set without zeros the turning depends only on the ends. -/
theorem segTurn_comp (hC : Convex ℝ C) (hF : ContinuousOn F C) (h0 : ∀ x ∈ C, F x ≠ 0)
    {g : W → V} {a b : W} (hg : ContinuousOn g (segment ℝ a b))
    (hgC : MapsTo g (segment ℝ a b) C) : segTurn (F ∘ g) a b = segTurn F (g a) (g b) := by
  obtain ⟨l, hl, hle, hlt⟩ := exists_log_segTurn hC hF h0
  rw [segTurn_eq (F := F ∘ g) subset_rfl (hl.comp hg hgC) fun x hx => hle _ (hgC hx),
    hlt _ (hgC (left_mem_segment ℝ a b)) _ (hgC (right_mem_segment ℝ a b))]
  simp

/-- Turnings of products add up. -/
theorem segTurn_mul {G : V → ℂ} {a b : V} (hF : ContinuousOn F (segment ℝ a b))
    (hG : ContinuousOn G (segment ℝ a b)) (hF0 : ∀ x ∈ segment ℝ a b, F x ≠ 0)
    (hG0 : ∀ x ∈ segment ℝ a b, G x ≠ 0) :
    segTurn (fun x => F x * G x) a b = segTurn F a b + segTurn G a b := by
  obtain ⟨l, hl, hle, hlt⟩ := exists_log_segTurn (convex_segment a b) hF hF0
  obtain ⟨k, hk, hke, hkt⟩ := exists_log_segTurn (convex_segment a b) hG hG0
  rw [hlt _ (left_mem_segment ℝ a b) _ (right_mem_segment ℝ a b),
    hkt _ (left_mem_segment ℝ a b) _ (right_mem_segment ℝ a b),
    segTurn_eq subset_rfl (l := fun x => l x + k x) (hl.add hk) fun x hx => by
      rw [exp_add, hle x hx, hke x hx]]
  simp
  ring

/-- A factor with a logarithm adds the change of its imaginary part. -/
theorem segTurn_mul_exp {G l : V → ℂ} {a b : V} (hF : ContinuousOn F (segment ℝ a b))
    (hF0 : ∀ x ∈ segment ℝ a b, F x ≠ 0) (hl : ContinuousOn l (segment ℝ a b))
    (hG : ∀ x ∈ segment ℝ a b, G x = F x * exp (l x)) :
    segTurn G a b = segTurn F a b + ((l b).im - (l a).im) := by
  obtain ⟨k, hk, hke, hkt⟩ := exists_log_segTurn (convex_segment a b) hF hF0
  rw [hkt _ (left_mem_segment ℝ a b) _ (right_mem_segment ℝ a b),
    segTurn_eq subset_rfl (l := fun x => k x + l x) (hk.add hl) fun x hx => by
      rw [exp_add, hke x hx, hG x hx]]
  simp
  ring

end Complex
