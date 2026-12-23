/-
Two contractions at two points.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.Arcs

/-!
# Wick's rule at two seam points

For two pairs of arcs side by side the seam has two points.  As a function of two fields on the
seam, the product of the two values of `𝔹` is a sum of two products of integrals over the seam.

## Main results

* `FurtherNotions.GluedState.mul_valueB_eq_sum`: the representation.
* `FurtherNotions.GluedState.sum_mul_valueA`: the values of `𝔸 𝔸` on the forms that occur in it.
-/

open scoped Manifold ContDiff
open Set Manifold
open BVBFV IntervalModel QuantisationTheory.BVBFV.DisjointUnion

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.GluedState

local instance : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))

/-- The end `0` of the first arc of a pair. -/
abbrev pointZero₁ : (arc.disjointUnion arc).N := (Sum.inl pointZero : Ends ⊕ Ends)

/-- The end `0` of the second arc. -/
abbrev pointZero₂ : (arc.disjointUnion arc).N := (Sum.inr pointZero : Ends ⊕ Ends)

/-- The end `1` of the first arc of a pair. -/
abbrev pointOne₁ : (arc.disjointUnion arc).N := (Sum.inl pointOne : Ends ⊕ Ends)

/-- The end `1` of the second arc. -/
abbrev pointOne₂ : (arc.disjointUnion arc).N := (Sum.inr pointOne : Ends ⊕ Ends)

/-- The function on the seam that is one at a point, in the degree complementary to `m`. -/
def seamUnit (m : Fin (0 + 1)) (y : (arc.disjointUnion arc).N) :
    formsOn (arc.disjointUnion arc) (range twoArcs.seam₂) (0 - (m : ℕ)) :=
  match m with
  | ⟨0, _⟩ => unitAt _ y

/-- The two points `0` of a pair of arcs lie on the seam. -/
theorem pointZero_mem : pointZero₁ ∈ range twoArcs.seam₂ ∧ pointZero₂ ∈ range twoArcs.seam₂ :=
  ⟨⟨Sum.inl (0 : EuclideanSpace ℝ (Fin 0)), rfl⟩, ⟨Sum.inr (0 : EuclideanSpace ℝ (Fin 0)), rfl⟩⟩

/-- The two points `0` of a pair of arcs are different. -/
theorem pointZero_ne : pointZero₁ ≠ pointZero₂ :=
  Sum.inl_ne_inr

/-- The values of the two functions. -/
theorem seamUnit_apply :
    ((seamUnit 0 pointZero₁).1 pointZero₁ ![], (seamUnit 0 pointZero₁).1 pointZero₂ ![]) =
        ((1 : ℝ), (0 : ℝ)) ∧
      ((seamUnit 0 pointZero₂).1 pointZero₁ ![], (seamUnit 0 pointZero₂).1 pointZero₂ ![]) =
        ((0 : ℝ), (1 : ℝ)) :=
  ⟨Prod.ext (unitAt_self pointZero_mem.1) (unitAt_of_ne pointZero_ne.symm),
    Prod.ext (unitAt_of_ne pointZero_ne) (unitAt_self pointZero_mem.2)⟩

/-- The integral over the seam of the product with one of them is a value. -/
theorem integral_seamUnit (β : formsOn (arc.disjointUnion arc) (range twoArcs.seam₁) 0) :
    (fun y => integral (𝓡 0) twoArcs.seamOrientation (wedgeForms
      (pullback (𝓡 0) (𝓡 0) twoArcs.seam₁ β.1)
        (pullback (𝓡 0) (𝓡 0) twoArcs.seam₂ (seamUnit 0 y).1))) pointZero₁ = β.1 pointOne₁ ![] ∧
    (fun y => integral (𝓡 0) twoArcs.seamOrientation (wedgeForms
      (pullback (𝓡 0) (𝓡 0) twoArcs.seam₁ β.1)
        (pullback (𝓡 0) (𝓡 0) twoArcs.seam₂ (seamUnit 0 y).1))) pointZero₂ = β.1 pointOne₂ ![] := by
  constructor
  · refine (integral_twoArcs β.1 (unitAt _ pointZero₁).1).trans ?_
    exact (congrArg (fun s : ℝ × ℝ => β.1 pointOne₁ ![] * s.1 + β.1 pointOne₂ ![] * s.2)
      seamUnit_apply.1).trans (by ring)
  · refine (integral_twoArcs β.1 (unitAt _ pointZero₂).1).trans ?_
    exact (congrArg (fun s : ℝ × ℝ => β.1 pointOne₁ ![] * s.1 + β.1 pointOne₂ ![] * s.2)
      seamUnit_apply.2).trans (by ring)

/-- The coefficients of the two products. -/
def wickCoefficient (k : ℕ) : Fin 2 → ℂ :=
  if k = 2 then ![1, -1] else 0

/-- The forms in the two products. -/
def wickForm {k : ℕ} (q : Fin k → Fin (0 + 1)) (t : Fin 2) (i : Fin k) :
    formsOn (arc.disjointUnion arc) (range twoArcs.seam₂) (0 - (q i : ℕ)) :=
  seamUnit (q i) (if (i : ℕ) = t then pointZero₁ else pointZero₂)

/-- **The product of two values of `𝔹`** as a sum of products of integrals over the seam. -/
theorem mul_valueB_eq_sum {k : ℕ} (q : Fin k → Fin (0 + 1))
    (β : ∀ i, formsOn (arc.disjointUnion arc) (range twoArcs.seam₁) (q i : ℕ)) :
    mul (valueB _ pointOne₁) (valueB _ pointOne₂)
        (List.ofFn (fun i => fieldB twoArcs.seam₁_spec.2.2.2.2 (β i)) ++ []) =
      ∑ t, wickCoefficient k t * ∏ i, ((integral (𝓡 0) twoArcs.seamOrientation (wedgeForms
        (pullback (𝓡 0) (𝓡 0) twoArcs.seam₁ (β i).1)
          (pullback (𝓡 0) (𝓡 0) twoArcs.seam₂ (wickForm q t i).1)) : ℝ) : ℂ) := by
  rcases eq_or_ne k 2 with rfl | hk
  · obtain rfl : q = fun _ => 0 := funext fun i => Subsingleton.elim (α := Fin 1) _ _
    refine (mul_valueB pointOne₁ pointOne₂ (fieldB twoArcs.seam₁_spec.2.2.2.2 (β 0)).2
      (fieldB twoArcs.seam₁_spec.2.2.2.2 (β 1)).2).trans (Eq.symm ((Fin.sum_univ_two _).trans ?_))
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    refine (congrArg₂ (· + ·) (congrArg₂ (fun s t : ℝ => (1 * (s * t) : ℂ))
      (integral_seamUnit (β 0)).1 (integral_seamUnit (β 1)).2)
      (congrArg₂ (fun s t : ℝ => (-1 * (s * t) : ℂ))
      (integral_seamUnit (β 0)).2 (integral_seamUnit (β 1)).1)).trans ?_
    show _ = (((β 0).1 pointOne₁ ![] * (β 1).1 pointOne₂ ![] -
      (β 1).1 pointOne₁ ![] * (β 0).1 pointOne₂ ![] : ℝ) : ℂ)
    push_cast
    ring
  · exact (mul_valueB_of_length _ _ (by simpa using hk)).trans
      (Finset.sum_eq_zero fun t _ => mul_eq_zero_of_left (congrFun (if_neg hk) t) _).symm

/-- **The product of two values of `𝔸`** on the forms of this sum. -/
theorem sum_mul_valueA {k : ℕ} (q : Fin k → Fin (0 + 1)) :
    ∑ t, wickCoefficient k t * mul (valueA _ pointZero₁) (valueA _ pointZero₂)
        (List.ofFn (fun i => fieldA twoArcs.seam₂_spec.2.2.2.2 (wickForm q t i)) ++ []) =
      if k = 2 then 2 else 0 := by
  rcases eq_or_ne k 2 with rfl | hk
  · obtain rfl : q = fun _ => 0 := funext fun i => Subsingleton.elim (α := Fin 1) _ _
    have h12 := mul_valueA (V := ResidualFields (arc.disjointUnion arc)) pointZero₁ pointZero₂
      (fieldA twoArcs.seam₂_spec.2.2.2.2 (seamUnit 0 pointZero₁)).2
      (fieldA twoArcs.seam₂_spec.2.2.2.2 (seamUnit 0 pointZero₂)).2
    have h21 := mul_valueA (V := ResidualFields (arc.disjointUnion arc)) pointZero₁ pointZero₂
      (fieldA twoArcs.seam₂_spec.2.2.2.2 (seamUnit 0 pointZero₂)).2
      (fieldA twoArcs.seam₂_spec.2.2.2.2 (seamUnit 0 pointZero₁)).2
    refine (Fin.sum_univ_two _).trans ((congrArg₂ (fun s t : ℂ => 1 * s + -1 * t)
      (h12.trans (congrArg₂ (fun s t : ℝ × ℝ => ((s.1 * t.2 - t.1 * s.2 : ℝ) : ℂ))
        seamUnit_apply.1 seamUnit_apply.2))
      (h21.trans (congrArg₂ (fun s t : ℝ × ℝ => ((s.1 * t.2 - t.1 * s.2 : ℝ) : ℂ))
        seamUnit_apply.2 seamUnit_apply.1))).trans ?_)
    norm_num
  · rw [if_neg hk]
    exact Finset.sum_eq_zero fun t _ => mul_eq_zero_of_left (congrFun (if_neg hk) t) _

end FurtherNotions.GluedState
