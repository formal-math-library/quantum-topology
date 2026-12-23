/-
The family of operators along which the official sign of a trajectory is transported.
-/
import Canon.InstantonFloer.Admissible.Orientation.PathOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ShiftedBorders

/-!
# Switched operators

The official sign of a trajectory compares two pairs of borders by transport along operators in
which the trajectory and the switch to the complex linear operator move in opposite directions.  So
these operators depend on two times.  At infinite times they are the operators of the four borders.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.switchedOperator`: operators with two times.
* `FurtherProofs.InstantonKnot.Official.closedPath`: a path of connections with its ends.

## Main results

* `FurtherProofs.InstantonKnot.Official.pathOperator_shift`: operators along moved paths.
* `FurtherProofs.InstantonKnot.Official.switchedOperator_top_zero`,
  `FurtherProofs.InstantonKnot.Official.switchedOperator_bot_zero`,
  `FurtherProofs.InstantonKnot.Official.switchedOperator_zero_bot`,
  `FurtherProofs.InstantonKnot.Official.switchedOperator_zero_top`: infinite times.
-/

open Set InstantonWeb
open InstantonFloer.Admissible (UnitField timeDeriv pathOperator endOperator FramePairPath shift)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {g : BifoldMetric A} {P : BifoldBundle A} {w : Set M} (ξ : UnitField g)
  (π : InstantonWeb.Perturbation A univ w) (L : SpinLift P (univ \ (S ∪ w)))

/-- The value of an operator at a time. -/
private theorem pathOperator_apply {B : ℝ → FrameOneForm A} {s : ℝ → ℝ} {u : FramePairPath A}
    {t r : ℝ} {α : FrameOneForm A} {p q} (hB : B t = α) (hs : s t = r) (hp : timeDeriv u t = p)
    (hq : u t = q) : pathOperator ξ π L B s u t = InstantonFloer.Admissible.restrictPair
      (p + InstantonFloer.Admissible.deformedHessian ξ π L r α q) := by
  subst hB hs hp hq
  rfl

/-- **Operators along moved paths.** -/
theorem pathOperator_shift (B : ℝ → FrameOneForm A) (s : ℝ → ℝ) (c : ℝ) (v : FramePairPath A) :
    pathOperator ξ π L B s (shift c v) =
      shift c (pathOperator ξ π L (fun t => B (t + c)) (fun t => s (t + c)) v) := by
  have h (t : ℝ) : timeDeriv (shift c v) t = timeDeriv v (t - c) :=
    Prod.ext (funext fun i => funext fun x => deriv_comp_sub_const (f := fun s => (v s).1 i x) c t)
      (funext fun i => funext fun x => funext fun μ =>
        deriv_comp_sub_const (f := fun s => (v s).2 i x μ) c t)
  funext t
  have ht : t - c + c = t := sub_add_cancel t c
  have h₁ := pathOperator_apply ξ π L (B := B) (s := s) rfl rfl (h t) (rfl : _ = v (t - c))
  have h₂ := pathOperator_apply ξ π L (B := fun t => B (t + c)) (s := fun t => s (t + c)) (u := v)
    (congrArg B ht) (congrArg s ht) rfl rfl
  exact h₁.trans h₂.symm

/-- The path `B` of connections with its ends `α` and `β`. -/
def closedPath (α β : FrameOneForm A) (B : ℝ → FrameOneForm A) (t : EReal) : FrameOneForm A :=
  EReal.rec α B β t

variable (C : EReal → FrameOneForm A)

/-- The operator that runs along `C` from the time `q` on and is switched from the time `p` on. -/
def switchedOperator (p q : EReal) : FramePairPath A → FramePairPath A :=
  pathOperator ξ π L (fun t => C (t + q)) fun t => switchTime (t + p)

/-- The operators for finite times. -/
theorem switchedOperator_coe (p q : ℝ) : switchedOperator ξ π L C p q =
    pathOperator ξ π L (fun t => C (t + q : ℝ)) fun t => Real.smoothTransition (-(t + p)) := by
  simp only [switchedOperator, ← EReal.coe_add]
  rfl

/-- The linearised operator. -/
theorem switchedOperator_top_zero :
    switchedOperator ξ π L C ⊤ 0 = pathOperator ξ π L (fun t : ℝ => C t) fun _ => 0 := by
  simp only [switchedOperator, EReal.coe_add_top, add_zero]
  rfl

/-- The complex linear operator. -/
theorem switchedOperator_bot_zero :
    switchedOperator ξ π L C ⊥ 0 = pathOperator ξ π L (fun t : ℝ => C t) fun _ => 1 := by
  simp only [switchedOperator, EReal.add_bot, add_zero]
  rfl

/-- The operator of the start. -/
theorem switchedOperator_zero_bot :
    switchedOperator ξ π L C 0 ⊥ = endOperator ξ π L (C ⊥) := by
  simp only [switchedOperator, EReal.add_bot, add_zero]
  rfl

/-- The operator of the end. -/
theorem switchedOperator_zero_top :
    switchedOperator ξ π L C 0 ⊤ = endOperator ξ π L (C ⊤) := by
  simp only [switchedOperator, EReal.coe_add_top, add_zero]
  rfl

end FurtherProofs.InstantonKnot.Official
