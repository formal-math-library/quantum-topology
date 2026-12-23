/-
The exterior of a closed tangle in a solid torus, seen in the cover `ℂ × ℝ`, and straight pairs of
sheets in it.
-/
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Sheet

/-!
# The lifted exterior of a closed tangle

A solid torus is covered by the closed cylinder over a disc, with the raise by one as deck
transformation.  In it a closed tangle has tubes about its lifted strands, and the exterior is a
compact side whose edge is made of the unit tori of the tubes and the wall.  The manifold contains
no core of a tube, so maps to the circle of any degree about the strands live on it; the covering
map has no meaning on the cores.  A map to the circle is
straight in the class `k θ + ε v` when near the edge it is linear in the coordinates of the tubes
and of the wall: `θ` is the height, and `v` has degree one on the meridians of the strands and no
longitude part.

## Main definitions

* `FloerLinks.GrigsbyNi.LiftedExterior`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraight`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair`

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.proj_add_int`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.symm`
-/

noncomputable section

open Set Metric Function Topology Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon Manifold3.DoubleSum

/-- A solid torus in `N` covered by the cylinder of radius `radius` over the height, with tubes
about the lifted strands of a closed tangle, and its exterior as the compact side `0 ≤ side`. -/
structure LiftedExterior (N : Type) [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (n : ℕ) where
  /-- The covering map of the solid torus. -/
  proj : ℂ × ℝ → N
  /-- The function whose non-negative set is the exterior. -/
  side : N → ℝ
  /-- The radius of the wall. -/
  radius : ℝ
  /-- The tubes, with the parameter of the strand first. -/
  tube : Fin n → ℝ × ℂ → ℂ × ℝ
  /-- The strand that continues a strand. -/
  next : Equiv.Perm (Fin n)
  radius_pos : 0 < radius
  radius_lt_one : radius < 1
  contMDiffOn_proj : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ proj
    {p | ‖p.1‖ < 1 ∧ ∀ i s, tube i (s, 0) ≠ p}
  proj_add_one : ∀ p : ℂ × ℝ, proj (p.1, p.2 + 1) = proj p
  bijective_mfderiv : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ radius → (∀ i s, tube i (s, 0) ≠ p) →
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) proj p)
  exists_raise : ∀ p q : ℂ × ℝ, ‖p.1‖ ≤ radius → (∀ i s, tube i (s, 0) ≠ p) →
    ‖q.1‖ ≤ radius → (∀ i s, tube i (s, 0) ≠ q) → proj p = proj q →
    ∃ j : ℤ, q = (p.1, p.2 + j)
  contDiff_tube : ∀ i, ContDiff ℝ ∞ (tube i)
  tube_add_one : ∀ i s w, tube i (s + 1, w) =
    ((tube (next i) (s, w)).1, (tube (next i) (s, w)).2 + 1)
  norm_tube_lt : ∀ i (q : ℝ × ℂ), ‖q.2‖ < 2 → ‖(tube i q).1‖ < radius
  tube_injective : ∀ i j (q q' : ℝ × ℂ), ‖q.2‖ < 2 → ‖q'.2‖ < 2 → tube i q = tube j q' →
    i = j ∧ q = q'
  det_tube_pos : ∀ i (q : ℝ × ℂ), ‖q.2‖ < 2 →
    0 < ((fderiv ℝ (tube i) q).comp
      (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ : ℂ × ℝ →L[ℝ] ℝ × ℂ)).det
  isCompactSide : Chartwise.IsCompactSide side
  side_iff : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ radius → (∀ i s, tube i (s, 0) ≠ p) →
    (0 ≤ side (proj p) ↔ ∀ i (q : ℝ × ℂ), ‖q.2‖ < 1 → tube i q ≠ p)
  edge_iff : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ radius → (∀ i s, tube i (s, 0) ≠ p) →
    (side (proj p) = 0 ↔ ‖p.1‖ = radius ∨ ∃ i, ∃ q : ℝ × ℂ, ‖q.2‖ = 1 ∧ tube i q = p)
  exists_lift : ∀ x, 0 ≤ side x →
    ∃ p : ℂ × ℝ, ‖p.1‖ ≤ radius ∧ (∀ i s, tube i (s, 0) ≠ p) ∧ proj p = x

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n)

/-- The closed cylinder without the open tubes. -/
def liftedSide : Set (ℂ × ℝ) :=
  {p | ‖p.1‖ ≤ X.radius ∧ ∀ i (q : ℝ × ℂ), ‖q.2‖ < 1 → X.tube i q ≠ p}

/-- Where the covering map is meaningful. -/
def domain : Set (ℂ × ℝ) := {p | ‖p.1‖ < 1 ∧ ∀ i s, X.tube i (s, 0) ≠ p}

/-- A map to the circle of degree `k` in the height which, near the edge, is linear of degree `ε`
about every strand and `ε n` along the circles of the wall. -/
structure IsStraight (φ : N → ℂ) (k : ℕ) (ε : ℤ) : Prop where
  exists_tube : ∃ δ > (0 : ℝ), ∀ i, ∃ α : ℝ, ∀ s : ℝ, ∀ w : ℂ, |‖w‖ - 1| < δ →
    φ (X.proj (X.tube i (s, w))) =
      (Circle.exp (2 * π * (k * s + α)) : ℂ) * (w / (‖w‖ : ℂ)) ^ ε
  exists_wall : ∃ δ > (0 : ℝ), ∃ α : ℝ, ∀ z : ℂ, ∀ t : ℝ, |‖z‖ - X.radius| < δ →
    φ (X.proj (z, t)) = (Circle.exp (2 * π * (k * t + α)) : ℂ) * (z / (‖z‖ : ℂ)) ^ (ε * n)

/-- Two crossing sheets, straight in the classes `k θ + ε v` and `k θ - ε v`. -/
structure IsStraightPair (φ ψ : N → ℂ) (k : ℕ) (ε : ℤ) : Prop where
  pos : 0 < k
  sign : ε = 1 ∨ ε = -1
  isCrossing : IsCrossing X.side φ ψ
  left : X.IsStraight φ k ε
  right : X.IsStraight ψ k (-ε)

/-- The projection does not see whole raises. -/
theorem proj_add_int (p : ℂ × ℝ) (j : ℤ) : X.proj (p.1, p.2 + j) = X.proj p := by
  have h : Function.Periodic (fun t => X.proj (p.1, t)) 1 := fun t => X.proj_add_one (p.1, t)
  simpa using h.int_mul j p.2

variable {X} in
/-- The two sheets of a straight pair may be exchanged. -/
theorem IsStraightPair.symm {φ ψ : N → ℂ} {k : ℕ} {ε : ℤ} (h : X.IsStraightPair φ ψ k ε) :
    X.IsStraightPair ψ φ k (-ε) :=
  ⟨h.pos, by rcases h.sign with rfl | rfl <;> simp, h.isCrossing.symm, h.right,
    by rw [neg_neg]; exact h.left⟩

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
