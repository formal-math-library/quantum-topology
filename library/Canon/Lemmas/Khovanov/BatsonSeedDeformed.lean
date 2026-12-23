/-
The differential of Batson and Seed as the matrix of the deformed cube.
-/
import Canon.Khovanov.BatsonSeed
import Canon.Lemmas.Khovanov.DeformedCube
import Canon.Lemmas.Khovanov.EdgeMapCommute
import Canon.Lemmas.Diagram.MergeSplit

/-!
# The differential of Batson and Seed as a deformed cube

On a planar diagram the reverse edge maps are the edges of the abstract cube of resolutions read
backwards, so the differential of Batson and Seed is the map of the deformed matrix.

## Main results

* `KhovanovB.edgeIncidence_reverse_eq_reverseEntry`: one reversed edge.
* `KhovanovB.batsonSeedDifferential_eq_deformedMatrix`: the differential.
-/

namespace KhovanovB

open Diagram

variable {D : PD}

/-- The incidence numbers with the structure constants read backwards are those of Khovanov with
the two labels exchanged. -/
theorem edgeIncidence_reverse_eq_flipLabels (c : D.Crossing) (x y : EnhancedState D) :
    edgeIncidence (fun a b e => comulCoeff e a b) (fun a b e => mulCoeff b e a) D c x y =
      edgeIncidence mulCoeff comulCoeff D c ⟨x.state, fun C => !x.label C⟩
        ⟨y.state, fun C => !y.label C⟩ := by
  have hm : ∀ a b e, comulCoeff e a b = mulCoeff (!a) (!b) (!e) := by decide
  have hΔ : ∀ a b e, mulCoeff b e a = comulCoeff (!a) (!b) (!e) := by decide
  unfold edgeIncidence
  refine if_congr (and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_) ?_ rfl
  · exact forall_congr' fun d => imp_congr_right fun _ => imp_congr_right fun _ =>
      Bool.not_inj_iff.symm
  · exact forall_congr' fun l => Bool.not_inj_iff.symm
  · refine if_congr Iff.rfl (hm _ _ _) (if_congr Iff.rfl (hΔ _ _ _) rfl)

/-- **A reversed edge.**  On a planar diagram the incidence number with the structure constants
read backwards, from `x` to `y`, is the coefficient of `x` in the edge of the cube read backwards
at `y`. -/
theorem edgeIncidence_reverse_eq_reverseEntry (hD : D.IsPlanar) (c : D.Crossing)
    (x y : EnhancedState D) :
    edgeIncidence (fun a b e => comulCoeff e a b) (fun a b e => mulCoeff b e a) D c x y =
      CubeCommutes.reverseEntry D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        CubeCommutes.mulCoeff CubeCommutes.comulCoeff c (EnhancedState.equivSigma D y)
        (EnhancedState.equivSigma D x) := by
  rw [edgeIncidence_reverse_eq_flipLabels, edgeIncidence_eq_edgeEntry hD,
    CubeCommutes.reverseEntry_eq_edgeEntry_flipLabels
      (CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) fun st c hc => hD.circleOf_merge_or_split st c hc)]
  rfl

/-- At a crossing `c` the sign of an edge read backwards may be taken at either of its ends. -/
theorem edgeSign_mul_reverseEntry (c : D.Crossing) (x y : Σ s : D.State, D.Circle s → Bool) :
    edgeSign y.1 c * CubeCommutes.reverseEntry D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff c x y =
      CubeCommutes.edgeSign x.1 c * CubeCommutes.reverseEntry D.circleOf
        (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff
        CubeCommutes.comulCoeff c x y := by
  by_cases h : CubeCommutes.reverseEntry D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) CubeCommutes.mulCoeff CubeCommutes.comulCoeff c x y = 0
  · rw [h, mul_zero, mul_zero]
  · rw [CubeCommutes.reverseEntry_ne_zero_state h]
    exact congrArg (· * _) (CubeCommutes.edgeSign_update_self x.1 c (!x.1 c))

/-- **The differential of Batson and Seed** is the map of the deformed matrix of the cube of
resolutions, for the coefficients `KhovanovB.batsonSeedWeight s w`. -/
theorem batsonSeedDifferential_eq_deformedMatrix {R : Type*} [CommRing R] (hD : D.IsPlanar)
    (s : D.Crossing → ℤˣ) (w : D.Component → R) :
    batsonSeedDifferential R D s w = ((CubeCommutes.deformedMatrix D.circleOf
      (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) (batsonSeedWeight s w)).submatrix
        (EnhancedState.equivSigma D) (EnhancedState.equivSigma D)).vecMulLinear := by
  refine LinearMap.ext fun f => funext fun y => ?_
  simp only [batsonSeedDifferential, batsonSeedPerturbation, differential, reverseEdgeMap,
    LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct,
    Matrix.of_apply, Matrix.submatrix_apply, CubeCommutes.deformedMatrix_apply]
  simp only [Finset.mul_sum, Int.cast_sum, CubeCommutes.deformedEntry]
  rw [Finset.sum_comm (γ := D.Crossing) (α := EnhancedState D), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [edgeIncidence_eq_edgeEntry hD, edgeIncidence_reverse_eq_reverseEntry hD]
  have h := congrArg (Int.cast : ℤ → R) (edgeSign_mul_reverseEntry c
    (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D y))
  push_cast at h ⊢
  rw [show CubeCommutes.edgeSign (EnhancedState.equivSigma D x).1 c = edgeSign x.state c from rfl,
    show edgeSign (EnhancedState.equivSigma D y).1 c = edgeSign y.state c from rfl] at *
  linear_combination (f x * batsonSeedWeight s w c) * h

end KhovanovB
