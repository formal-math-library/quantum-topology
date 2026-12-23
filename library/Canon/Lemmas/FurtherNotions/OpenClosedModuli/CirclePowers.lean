/-
Boundaries as unions of circles and open boundaries.
-/
import Canon.ChainFactorization.OpenClosedMonoidal
import Canon.Lemmas.CategoryTheory.Twisted.Powers
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.BlockCell

/-!
# Boundaries as unions of circles and open boundaries

## Main definitions

* `FurtherNotions.OpenClosedModuli.withCircles`: a boundary with another number of circles.

## Main results

* `FurtherNotions.OpenClosedModuli.bijective_power_circle`: every boundary is the union of circles and
  an open boundary, in one way.
-/

universe u

namespace FurtherNotions.OpenClosedModuli

open CategoryTheory DGSymmetricMonoidalCategory ChainFactorization

variable {L : Type u}

/-- The boundary with `n` circles in place of its circles. -/
def withCircles (α : OpenClosedBoundary L) (n : ℕ) : OpenClosedBoundary L :=
  { α with numClosed := n }

theorem circle_union (α : OpenClosedBoundary L) :
    (circleBoundary L).union α = withCircles α (1 + α.numClosed) :=
  congrArg (fun X : OpenClosed ℚ 0 L => withCircles X.boundary (1 + α.numClosed))
    (StrictUnitalDGSymmetricMonoidalCategory.unit_tensor (R := ℚ) (⟨α⟩ : OpenClosed ℚ 0 L))

variable {R : Type*} [CommRing R] {C : Type*} [Category* C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C] [DGSymmetricMonoidalCategory R C] {F : OpenClosedBoundary L → C}
  (hF : ∀ α β, tensorObj (F α) (F β) = F (α.union β))

include hF

/-- Unions with circles add circles. -/
theorem power_circle (α : OpenClosedBoundary L) (n : ℕ) :
    power (R := R) (F (circleBoundary L)) n (F (withCircles α 0)) = F (withCircles α n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power, ih, hF, circle_union, Nat.add_comm]
    rfl

/-- Every boundary is the union of circles and an open boundary, in one way. -/
theorem bijective_power_circle (h : Function.Bijective F) :
    Function.Bijective fun α : OpenClosedBoundary L =>
      power (R := R) (F (circleBoundary L)) α.numClosed (F (withCircles α 0)) := by
  simp only [power_circle hF]
  exact h

end FurtherNotions.OpenClosedModuli
