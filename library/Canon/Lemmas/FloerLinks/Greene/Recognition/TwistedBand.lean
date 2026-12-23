/-
A two-handle reparametrised by turning its annulus.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoHandle

/-!
# Turning the annulus of a two-handle

Turning an annulus `n` times across its width, and the handle with it, changes neither the piece,
the handle as a set, nor the new boundary.

## Main results

* `FloerLinks.Greene.IsHandleAttached.twist`: the turned handle is attached along the turned
  annulus.
* `FloerLinks.Greene.handleBoundary_twist`: the new boundary is the same.
-/

open Set Metric
open scoped Real

noncomputable section

namespace FloerLinks.Greene

/-- The closed unit disc. -/
private abbrev D : Set ℂ := closedBall (0 : ℂ) 1

variable {Y X : Type*}

/-- The annulus turned `n` times across its width. -/
def twistBand (a : ℝ → ℝ → Y) (n : ℤ) (t x : ℝ) : Y :=
  a (t + π * n * (x + 1)) x

/-- The handle turned `n` times along its height. -/
def twistHandle (n : ℤ) (p : D × Icc (-1 : ℝ) 1) : D × Icc (-1 : ℝ) 1 :=
  (⟨(Circle.exp (π * n * ((p.2 : ℝ) + 1)) : ℂ) * p.1, by
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 p.1.2⟩, p.2)

/-- Turning by `-n` and then by `n` changes nothing. -/
theorem twistHandle_neg (n : ℤ) (p : D × Icc (-1 : ℝ) 1) :
    twistHandle n (twistHandle (-n) p) = p := by
  refine Prod.ext (Subtype.ext ?_) rfl
  show (Circle.exp _ : ℂ) * ((Circle.exp _ : ℂ) * p.1) = p.1
  rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
  simp [twistHandle]

/-- Turning the handle is a homeomorphism. -/
def twistHomeomorph (n : ℤ) : D × Icc (-1 : ℝ) 1 ≃ₜ D × Icc (-1 : ℝ) 1 where
  toFun := twistHandle n
  invFun := twistHandle (-n)
  left_inv p := by simpa using twistHandle_neg (-n) p
  right_inv p := twistHandle_neg n p
  continuous_toFun := by unfold twistHandle; fun_prop
  continuous_invFun := by unfold twistHandle; fun_prop

variable [TopologicalSpace Y] [TopologicalSpace X] {H : Set Y} {a : ℝ → ℝ → Y} {g : H → X}
  {d : D × Icc (-1 : ℝ) 1 → X}

/-- **The turned handle is attached along the turned annulus.** -/
theorem IsHandleAttached.twist (h : IsHandleAttached H a g d) (n : ℤ) :
    IsHandleAttached H (twistBand a n) g (d ∘ twistHandle n) where
  isClosedEmbedding_piece := h.isClosedEmbedding_piece
  isClosedEmbedding_handle :=
    h.isClosedEmbedding_handle.comp (twistHomeomorph n).isClosedEmbedding
  glue t x y z hy hz := h.glue _ x y _ hy (by
    show (Circle.exp (π * n * ((x : ℝ) + 1)) : ℂ) * z = _
    rw [hz, ← Circle.coe_mul, ← Circle.exp_add, add_comm])
  meet y z x hyz := by
    obtain ⟨t, hy, hz⟩ := h.meet y _ x hyz
    refine ⟨t - π * n * ((x : ℝ) + 1), by simpa [twistBand] using hy, ?_⟩
    have hz' : (Circle.exp (π * n * ((x : ℝ) + 1)) : ℂ) * z = Circle.exp t := hz
    refine mul_left_cancel₀ (Circle.coe_ne_zero (Circle.exp (π * n * ((x : ℝ) + 1)))) ?_
    rw [hz', ← Circle.coe_mul, ← Circle.exp_add, add_sub_cancel]

omit [TopologicalSpace X] in
/-- **The new boundary of the turned handle is the same.** -/
theorem handleBoundary_twist (n : ℤ) :
    handleBoundary H (twistBand a n) g (d ∘ twistHandle n) = handleBoundary H a g d := by
  unfold handleBoundary
  congr 1
  · refine congrArg _ (Set.ext fun y => and_congr_right fun _ => ⟨fun h t x hx e => ?_,
      fun h t x hx => h _ x hx⟩)
    exact h (t - π * n * (x + 1)) x hx (by simpa [twistBand] using e)
  · rw [image_comp]
    refine congrArg _ (Subset.antisymm ?_ fun p hp =>
      ⟨twistHandle (-n) p, hp, twistHandle_neg n p⟩)
    rintro _ ⟨p, hp, rfl⟩
    exact hp

end FloerLinks.Greene
