/-
Good position of a handle slide.
-/
import Canon.Lemmas.Kirby.DiskValue.Chain

/-!
# Good position of a handle slide

A component of a Kirby tangle slides over a closed one.  In a tube round the closed component an
annulus leads to a parallel of it.  The Kirby tangle is in good position when the tube passes
through the windows of the disks, and through one more window in the box of the slide, in a standard
way.

## Main definitions

* `Kirby.DiskValue.slideWindow`, `Kirby.DiskValue.slideDisk`: the window in the box of the slide.
* `Kirby.DiskValue.IsInPosition`: good position.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace Kirby.DiskValue

/-- The window in the box of a slide, in the coordinates of the cube. -/
def slideWindow (c d r s h : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + s / 2 * (q.1 - 1 / 2), c - 15 / 4 * r + 11 / 2 * r * q.2.1, d + 3 * h * (q.2.2 - 1 / 2))

/-- The round disk in the middle of this window. -/
def slideDisk (c d r s h : ℝ) : Set (ℝ × ℝ × ℝ) :=
  slideWindow c d r s h ''
    {x | (x.1 - 1 / 2) ^ 2 + (x.2.1 - 1 / 2) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 ∧ x.2.2 = 1 / 2}

/-- **Good position** of a tube `A` of period `T` round a closed curve, which is drawn by `G`.  The
curve passes through the windows `Ω` at the crossings `ψ` only. -/
structure IsInPosition {ι : Type*} (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (T : ℝ) {n : ℕ} (i : Fin (n + 1) → ι) (dir : Fin (n + 1) → Bool)
    (y μ : Fin (n + 1) → ℝ) (β : ι → ℝ) (ψ : Fin (n + 1) → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ A
  periodic : ∀ t p, A (t + T, p) = A (t, p)
  injOn : InjOn (fun s => A (s, 0, 0)) (Ico 0 T)
  det_neg : ∀ s, det3 (fderiv ℝ A (s, 0, 0) (1, 0, 0)) (fderiv ℝ A (s, 0, 0) (0, 1, 0))
    (fderiv ℝ A (s, 0, 0) (0, 0, 1)) < 0
  isPassage : ∀ j, IsPassage (G ∘ A) Ω (i j) (dir j) (y j) (μ j) (β (i j)) (ψ j)
  zero : ψ 0 0 = 0
  lt : ∀ j : Fin n, ψ j.castSucc (7 / 12) < ψ j.succ (-7 / 12)
  lt_last : ψ (Fin.last n) (7 / 12) < ψ 0 (-7 / 12) + T
  exists_eq : ∀ s ∈ Icc 0 T, ∀ l, G (A (s, 0, 0)) ∈ Ω l '' Icc 0 1 →
    (∃ j, ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ j v) ∨ ∃ v ∈ Icc (-1 / 2 : ℝ) (1 / 2), s = ψ 0 v + T

/-- A passage some periods later. -/
theorem IsPassage.add_zsmul {ι : Type*} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {T : ℝ} {i : ι} {dir : Bool} {y μ β : ℝ} {ψ : ℝ → ℝ}
    (h : IsPassage (G ∘ A) Ω i dir y μ β ψ) (hA : ∀ t p, A (t + T, p) = A (t, p)) (m : ℤ) :
    IsPassage (G ∘ A) Ω i dir y μ β fun v => ψ v + m • T := by
  refine ⟨h.contDiff.add contDiff_const, fun v hv => ?_, h.pos, h.mem, ?_⟩
  · rw [deriv_add_const]
    exact h.deriv_pos v hv
  · obtain ⟨τ, hτ, h1⟩ := h.eq
    refine ⟨τ, hτ, fun v hv u w hu hw => ?_⟩
    rw [← h1 v hv u w hu hw]
    exact congrArg G (Function.Periodic.zsmul (f := fun t => A (t, u, w)) (fun t => hA t _) m _)

end Kirby.DiskValue

end
