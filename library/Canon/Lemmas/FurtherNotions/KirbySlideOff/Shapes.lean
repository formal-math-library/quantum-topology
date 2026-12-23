/-
The normal forms before and after the slide of one foot of a 1-handle over another 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.NormalForm
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Front
import Canon.Lemmas.Tangle.BendMap

/-!
# A 1-handle slides over another one

The strands of the right foot of a standing 1-handle are joined by nested maxima to the first
strands on the left foot of the next 1-handle.  So this foot runs along its own strands, over the
maxima and through the other handle, and comes out of its right foot.  The same place is reached in
front of the other handle.  Here are the two normal forms and the two ways.

## Main definitions

* `FurtherNotions.KirbySlideOff.joined`, `FurtherNotions.KirbySlideOff.crossed`: the normal forms.
* `FurtherNotions.KirbySlideOff.bentPoint`: the way over the maxima.
* `FurtherNotions.KirbySlideOff.frontPoint`: the way in front of the other handle.
-/

open CategoryTheory MonoidalCategory
open FurtherNotions.AdjoinedStates FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted
open FurtherNotions.RelativeHandlebody (Space)

noncomputable section

namespace FurtherNotions.KirbySlideOff

variable {s t : ℕ}

/-- The normal form before the slide: the strands on the right foot of the last handle but one are
joined to the first strands on the left foot of the last handle. -/
def joined (l : List ℕ) (m n : ℕ) (T : withStates legs (bundle (2 * s)) l ⊗
    (bundle n ⊗ bundle m ⊗ bundle (n + m)) ⟶ bundle (2 * t)) : NormalForm (2 * s) (2 * t) :=
  ⟨(n + m) :: n :: l, (α_ _ (legs n) (legs (n + m))).hom ≫ _ ◁ ((α_ _ _ _).hom ≫
    bundle n ◁ ((α_ _ _ _).inv ≫
      ((α_ (bundle n) (bundle n) (bundle m)).inv ≫ maxima n ▷ bundle m ≫ (λ_ _).hom) ▷
        bundle (n + m))) ≫ T⟩

/-- The normal form after the slide: the strands on the right foot of the last handle but one run in
front of those on the last handle. -/
def crossed (l : List ℕ) (m n : ℕ) (T : withStates legs (bundle (2 * s)) l ⊗
    (bundle n ⊗ bundle m ⊗ bundle (n + m)) ⟶ bundle (2 * t)) : NormalForm (2 * s) (2 * t) :=
  ⟨m :: n :: l, (α_ _ (legs n) (legs m)).hom ≫ _ ◁ ((α_ _ _ _).hom ≫
    bundle n ◁ ((β_ (bundle n) (legs m)).hom ≫ (α_ _ _ _).hom ≫
      bundle m ◁ (eqToHom (congrArg PROB.Presented.mk (Nat.add_comm m n))))) ≫ T⟩

/-- The place at the height `t` of a strand that runs from `x` to `x'`, in front of other
strands. -/
def frontStrand (x x' t : ℝ) : ℝ × ℝ :=
  (x + TangleB.Curve.smoothStep (t - 2) * (x' - x),
    -(2 / 3) * (TangleB.Curve.smoothStep (t - 1) - TangleB.Curve.smoothStep (t - 3)))

/-- The point at the distance `q.2` from the right foot of the standing handle `v - 1`, and over the
point `q.1` of the cross-section, on the way to the left foot of the handle `v`. -/
def bentPoint (f : ℝ → ℝ) (v : ℕ) (q : (ℝ × ℝ) × ℝ) : Space :=
  !₂[(TangleB.bendMap f (2 * v) (2 * v - 1 / 2 + q.1.1, q.2 - 1 / 2)).1, q.1.2,
    1 + (TangleB.bendMap f (2 * v) (2 * v - 1 / 2 + q.1.1, q.2 - 1 / 2)).2]

/-- The point at the height `q.2` above the right foot of the standing handle `v - 1`, and over the
point `q.1` of the cross-section, on the way in front of the handle `v`. -/
def frontPoint (f : ℝ → ℝ) (v : ℕ) (q : (ℝ × ℝ) × ℝ) : Space :=
  !₂[(frontStrand (2 * v - 1 / 2 + q.1.1) (4 * v + 2 - f (2 * v + 1 / 2 - q.1.1)) (q.2 - 1 / 2)).1,
    q.1.2 + (frontStrand (2 * v - 1 / 2 + q.1.1) (4 * v + 2 - f (2 * v + 1 / 2 - q.1.1))
      (q.2 - 1 / 2)).2, q.2 + 1 / 2]

end FurtherNotions.KirbySlideOff

end
