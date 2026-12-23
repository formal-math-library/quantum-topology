/-
The operator of a connection with zero components on the flat three-torus.
-/
import Canon.InstantonFloer.Admissible.KnotHomology
import Canon.Lemmas.GaugeAnalysis.TorusFraming.Rotation
import Canon.Lemmas.GaugeAnalysis.TorusParity
import Canon.Lemmas.GaugeAnalysis.WebIndexValue.TwistedTorus

/-!
# The operator of a connection with zero components on the flat three-torus

For the field along the first axis the operator of a connection with zero components on a bundle
over the flat torus is, in each component of `so(3)`, `cylinderOp + switch J`.

## Main result

* `GaugeAnalysis.TorusFraming.endOperator_pairOf`: **the operator.**
-/

open Set
open scoped ContDiff
open InstantonWeb InstantonWeb.FlatModel
open InstantonFloer.Admissible hiding valueAt
open GaugeAnalysis.WebIndexValue
open InstantonFloer.Admissible.TorusModel (Torus atlas metric)
open GaugeAnalysis.TorusParity (axisField pairI_axisField pairI_pairI extendedHessian_pairI
  extendedHessian_apply)

noncomputable section

namespace GaugeAnalysis.TorusFraming

/-- The switched operator in all three components. -/
def switchedOf (F : Quadruples) : Quadruples := fun k l => switchedOp (fun j => F j l) k

variable {w : Set Torus} {P : BifoldBundle atlas} (L : SpinLift P (univ \ (∅ ∪ w)))

/-- The deformed Hessian of a connection is the Hessian plus the switched structure. -/
theorem deformedHessian_eq_add (s : ℝ) (B : FrameOneForm atlas) (u : FramePair atlas) :
    deformedHessian axisField ([] : Perturbation atlas univ w) L s B u =
      extendedHessian metric ([] : Perturbation atlas univ w) L B u + s • axisField.pairI u := by
  change (1 - s / 2) • _ -
    (s / 2) • axisField.pairI (extendedHessian metric _ L B (axisField.pairI u)) +
    s • axisField.pairI u = _
  rw [extendedHessian_pairI, pairI_pairI]
  module

/-- **The operator at zero components** is `switchedOf` in the components. -/
theorem endOperator_pairOf {F : Quadruples} (hF : ∀ k l, ContDiff ℝ ∞ (F k l)) :
    endOperator axisField ([] : Perturbation atlas univ w) L 0 (pairOf F) =
      pairOf (switchedOf F) := by
  funext t
  simp only [endOperator, pathOperator]
  rw [deformedHessian_eq_add, pairI_axisField]
  have hsp : ∀ k μ {i : atlas.Index} {x : Coord 3}, x ∈ atlas.domain i →
      pderiv μ (fieldOf (F k) t i) x =
        ofEntries fun l => spaceDiff μ (F k l) (toPlain (t, x)) :=
    fun k μ {_ _} hx => pderiv_fieldOf (hF k) hx μ
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  all_goals by_cases hx : x ∈ atlas.domain i
  · simp only [restrictPair, if_pos hx]
    change deriv (fun s => fieldOf (F 0) s i x) t + ((extendedHessian metric
      ([] : Perturbation atlas univ w) L 0 (pairOf F t)).1 i x +
        switch t • -fieldOf (F 1) t i x) = fieldOf (switchedOf F 0) t i x
    rw [(extendedHessian_apply L 0 _ i x).1]
    simp only [TorusParity.along, Pi.zero_apply, zero_mul, mul_zero, sub_zero, add_zero, pairOf,
      hsp _ _ hx, deriv_fieldOf (hF 0) hx]
    simp only [fieldOf, if_pos hx, valueAt, ← map_sum, ← map_neg, ← map_smul, ← map_add]
    refine congrArg ofEntries (funext fun l => ?_)
    have hs : (switchedOf F 0 l) (toPlain (t, x)) = cylinderOp (fun j => F j l) 0 (toPlain (t, x)) +
      switch t * -F 1 l (toPlain (t, x)) := rfl
    obtain ⟨e0, -⟩ := cylinderOp_components (fun j => F j l) (toPlain (t, x))
    rw [hs, e0]
    simp [Fin.sum_univ_three]
    ring
  · simp [restrictPair, hx, pairOf, fieldOf]
  · simp only [restrictPair, if_pos hx]
    change deriv (fun s => fieldOf (F μ.succ) s i x) t + ((extendedHessian metric
      ([] : Perturbation atlas univ w) L 0 (pairOf F t)).2 i x μ +
        switch t • ![fieldOf (F 0) t i x, -fieldOf (F 3) t i x, fieldOf (F 2) t i x] μ) =
      fieldOf (switchedOf F μ.succ) t i x
    rw [(extendedHessian_apply L 0 _ i x).2 μ]
    simp only [TorusParity.along, Pi.zero_apply, zero_mul, mul_zero, sub_zero, add_zero, pairOf,
      hsp _ _ hx, deriv_fieldOf (hF _) hx]
    have hJ : ![fieldOf (F 0) t i x, -fieldOf (F 3) t i x, fieldOf (F 2) t i x] μ =
        ofEntries fun l => quadTurn (fun j => F j l) μ.succ (toPlain (t, x)) := by
      simp only [fieldOf, if_pos hx, valueAt, ← map_neg]
      fin_cases μ <;> rfl
    rw [hJ]
    simp only [fieldOf, if_pos hx, valueAt, ← map_sub, ← map_smul, ← map_add]
    refine congrArg ofEntries (funext fun l => ?_)
    have hs : (switchedOf F μ.succ l) (toPlain (t, x)) =
        timeDiff (F μ.succ l) (toPlain (t, x)) - spaceDiff μ (F 0 l) (toPlain (t, x)) +
          (spaceDiff (μ + 1) (F (μ + 2).succ l) (toPlain (t, x)) -
            spaceDiff (μ + 2) (F (μ + 1).succ l) (toPlain (t, x))) +
          switch t * quadTurn (fun j => F j l) μ.succ (toPlain (t, x)) := rfl
    rw [hs]
    simp
    ring
  · simp [restrictPair, hx, pairOf, fieldOf]

end GaugeAnalysis.TorusFraming

end
