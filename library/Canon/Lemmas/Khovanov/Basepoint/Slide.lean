/-
Marked arcs on one component act alike on Khovanov homology in characteristic two.
-/
import Canon.Lemmas.Khovanov.Basepoint.Cancellation
import Canon.Lemmas.Khovanov.DeformedWeights
import Canon.Lemmas.Lee.Pattern
import Canon.Khovanov.BasepointAction

/-!
# Sliding a marked point through a crossing

The reverse edge map at a crossing is a homotopy between the sum of the actions of the two arcs
at the ends of a strand of the crossing and zero.  Where `2 = 0` the two arcs therefore act alike
on homology, and the action of an arc depends only on its component.

## Main results

* `KhovanovB.markMatrix_sub_mem_range_of_edgeComponent`: on cycles, arcs of one component act
  alike up to boundaries.
* `KhovanovB.basepointAction_congr`: the actions on homology of arcs of one component are equal.
-/

namespace KhovanovB

open Diagram CubeCommutes Cancellation
open ReidemeisterII (Gen)

variable {R : Type*} [CommRing R] (D : PD)

/-- The reverse edge map at the crossing `c` with the sign of the edge, as a matrix. -/
def reverseMatrix (R : Type*) [CommRing R] (c : D.Crossing) :
    Matrix (Gen D.Circle) (Gen D.Circle) R :=
  Matrix.of fun x y => (CubeCommutes.edgeSign x.1 c : R) *
    (reverseEntry D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2)) CubeCommutes.mulCoeff
      CubeCommutes.comulCoeff c x y : R)

variable {D}

/-- Multiplication by `x` at an arc is multiplication by the variable of its circle. -/
theorem markMatrix_apply_eq_pointCoeff (a : D.Edge) (s : D.State) (ℓ ℓ' : D.Circle s → Bool) :
    markMatrix R D a ⟨s, ℓ⟩ ⟨s, ℓ'⟩ = (pointCoeff (D.circleOf s) a ℓ ℓ' : R) := by
  rw [markMatrix, Matrix.of_apply, lowerEntry_markWeight]
  unfold pointCoeff
  congr 1
  refine if_congr (and_congr_right fun hl => ⟨fun h => ?_, fun h => ?_⟩) rfl rfl
  · obtain rfl := eq_of_heq (Sigma.mk.inj h).2
    exact ⟨Function.update_self .., fun z hz => Function.update_of_ne hz _ _⟩
  · refine congrArg (Sigma.mk s) (funext fun C => ?_)
    obtain ⟨z, rfl⟩ := D.circleOf_surjective s C
    by_cases hz : D.circleOf s z = D.circleOf s a
    · simp only [hz, h.1, Function.update_self]
    · simp only [h.2 z hz, Function.update_of_ne hz]

/-- Multiplication by `x` at an arc keeps the state. -/
theorem markMatrix_eq_zero_of_state (a : D.Edge) {x y : Gen D.Circle} (h : y.1 ≠ x.1) :
    markMatrix R D a x y = 0 := by
  rw [markMatrix, Matrix.of_apply, WeightedCube.lowerEntry_eq_zero_of_state h, Int.cast_zero]

/-- **The homotopy of a crossing.**  Khovanov's differential and the reverse edge map at a
crossing anticommute up to the sum of the multiplications by the variables of the two ends of a
strand there. -/
theorem khovanovMatrix_mul_reverseMatrix_add (c : D.Crossing) :
    khovanovMatrix R D * reverseMatrix D R c + reverseMatrix D R c * khovanovMatrix R D =
      markMatrix R D (D.edgeOf (c, 0)) + markMatrix R D (D.edgeOf (c, 2)) := by
  classical
  have hMS := mergeOrSplit_of_forall D.circleOf (fun k => D.edgeOf (k, 0))
    (fun k => D.edgeOf (k, 2)) fun st k hk => D.isPlanar.circleOf_merge_or_split st k hk
  have hM : deformedMatrix D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2))
      (Pi.single c (1 : R)) = khovanovMatrix R D + reverseMatrix D R c := by
    ext x y
    simp only [deformedMatrix_apply, deformedEntry, mul_add, Finset.sum_add_distrib,
      Matrix.add_apply, khovanovMatrix, reverseMatrix, Matrix.of_apply, cubeIncidence_eq,
      Int.cast_sum, Int.cast_mul]
    congr 1
    rw [Finset.sum_eq_single c (fun k _ hk => by simp [hk])
      fun h => absurd (Finset.mem_univ c) h, Pi.single_eq_same, one_mul]
  have hN : reverseMatrix D R c * reverseMatrix D R c = 0 := by
    ext x z
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp only [reverseMatrix, Matrix.of_apply, reverseEntry]
    split_ifs with h1 h2 <;> try simp only [Int.cast_zero, mul_zero, zero_mul]
    exact absurd h2.1 (by rw [h1.2, Function.update_self]; exact Bool.false_ne_true)
  have key : deformedMatrix D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2))
        (Pi.single c (1 : R)) *
      deformedMatrix D.circleOf (fun k => D.edgeOf (k, 0)) (fun k => D.edgeOf (k, 2))
        (Pi.single c (1 : R)) =
      markMatrix R D (D.edgeOf (c, 0)) + markMatrix R D (D.edgeOf (c, 2)) := by
    ext x z
    rw [deformedMatrix_mul_self_apply D.circleOf_surjective hMS, Matrix.add_apply]
    obtain ⟨s, ℓ⟩ := x
    obtain ⟨t, ℓ'⟩ := z
    by_cases h : t = s
    · subst h
      simp only [sum_deformedEntry_mul_self D.circleOf_surjective hMS,
        markMatrix_apply_eq_pointCoeff]
      rw [Finset.sum_eq_single c (fun k _ hk => by simp [hk])
        fun h => absurd (Finset.mem_univ c) h, Pi.single_eq_same, one_mul, Int.cast_add]
    · rw [markMatrix_eq_zero_of_state (x := ⟨s, ℓ⟩) (y := ⟨t, ℓ'⟩) _ h,
        markMatrix_eq_zero_of_state (x := ⟨s, ℓ⟩) (y := ⟨t, ℓ'⟩) _ h, add_zero]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun y _ =>
        deformedEntry_mul_eq_zero ?_
      simpa using h
  rw [← key, hM, add_mul, mul_add, mul_add, khovanovMatrix_sq, hN]
  abel

/-- At a crossing the actions of the ends `1` and `3` add up to those of the ends `0` and `2`. -/
theorem markMatrix_add_eq (c : D.Crossing) :
    markMatrix R D (D.edgeOf (c, 1)) + markMatrix R D (D.edgeOf (c, 3)) =
      markMatrix R D (D.edgeOf (c, 0)) + markMatrix R D (D.edgeOf (c, 2)) := by
  ext x z
  simp only [Matrix.add_apply]
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨t, ℓ'⟩ := z
  by_cases h : t = s
  · subst h
    simp only [markMatrix_apply_eq_pointCoeff, ← Int.cast_add, PD.pointCoeff_add_eq]
  · simp only [markMatrix_eq_zero_of_state (x := ⟨s, ℓ⟩) (y := ⟨t, ℓ'⟩) _ h]

variable [CharP R 2]

/-- On cycles, the two ends of a strand of a crossing act alike up to boundaries. -/
theorem markMatrix_opp_sub_mem_range (d : D.Dart) {z : Gen D.Circle → R}
    (hz : (khovanovMatrix R D).vecMulLinear z = 0) :
    (markMatrix R D (D.edgeOf (D.opp d))).vecMulLinear z -
        (markMatrix R D (D.edgeOf d)).vecMulLinear z ∈
      LinearMap.range (khovanovMatrix R D).vecMulLinear := by
  obtain ⟨c, i⟩ := d
  have h02 : (markMatrix R D (D.edgeOf (c, 0))).vecMulLinear z +
      (markMatrix R D (D.edgeOf (c, 2))).vecMulLinear z ∈
      LinearMap.range (khovanovMatrix R D).vecMulLinear := by
    refine ⟨(reverseMatrix D R c).vecMulLinear z, ?_⟩
    simp only [Matrix.vecMulLinear_apply] at hz ⊢
    rw [← Matrix.vecMul_add, ← khovanovMatrix_mul_reverseMatrix_add, Matrix.vecMul_add,
      ← Matrix.vecMul_vecMul, hz, Matrix.zero_vecMul, zero_add, Matrix.vecMul_vecMul]
  have h13 : (markMatrix R D (D.edgeOf (c, 1))).vecMulLinear z +
      (markMatrix R D (D.edgeOf (c, 3))).vecMulLinear z ∈
      LinearMap.range (khovanovMatrix R D).vecMulLinear := by
    simp only [Matrix.vecMulLinear_apply, ← Matrix.vecMul_add, markMatrix_add_eq] at h02 ⊢
    exact h02
  have hsub : ∀ u v : Gen D.Circle → R, u - v = u + v := fun u v =>
    funext fun g => CharTwo.sub_eq_add (u g) (v g)
  rw [hsub]
  show (markMatrix R D (D.edgeOf (c, i + 2))).vecMulLinear z +
    (markMatrix R D (D.edgeOf (c, i))).vecMulLinear z ∈ _
  have h20 : (2 : ZMod 4) + 2 = 0 := by decide
  have h31 : (3 : ZMod 4) + 2 = 1 := by decide
  have h02' : (0 : ZMod 4) + 2 = 2 := by decide
  have h13' : (1 : ZMod 4) + 2 = 3 := by decide
  fin_cases i
  · show (markMatrix R D (D.edgeOf (c, (0 : ZMod 4) + 2))).vecMulLinear z + _ ∈ _
    rw [h02', add_comm]
    exact h02
  · show (markMatrix R D (D.edgeOf (c, (1 : ZMod 4) + 2))).vecMulLinear z + _ ∈ _
    rw [h13', add_comm]
    exact h13
  · show (markMatrix R D (D.edgeOf (c, (2 : ZMod 4) + 2))).vecMulLinear z + _ ∈ _
    rw [h20]
    exact h02
  · show (markMatrix R D (D.edgeOf (c, (3 : ZMod 4) + 2))).vecMulLinear z + _ ∈ _
    rw [h31]
    exact h13

/-- **On cycles, arcs of one component act alike up to boundaries.** -/
theorem markMatrix_sub_mem_range_of_edgeComponent {a b : D.Edge}
    (h : D.edgeComponent a = D.edgeComponent b) {z : Gen D.Circle → R}
    (hz : (khovanovMatrix R D).vecMulLinear z = 0) :
    (markMatrix R D a).vecMulLinear z - (markMatrix R D b).vecMulLinear z ∈
      LinearMap.range (khovanovMatrix R D).vecMulLinear := by
  rw [← Submodule.Quotient.eq]
  rcases a with ⟨⟨d⟩⟩ | l <;> rcases b with ⟨⟨d'⟩⟩ | l'
  · exact D.eq_of_componentOf_eq
      (fun x => (Submodule.Quotient.mk ((markMatrix R D (D.edgeOf x)).vecMulLinear z) :
        (Gen D.Circle → R) ⧸ LinearMap.range (khovanovMatrix R D).vecMulLinear))
      (fun x => by simp only [D.edgeOf_edge])
      (fun x => (Submodule.Quotient.eq _).2 (markMatrix_opp_sub_mem_range x hz)) h
  · exact absurd h (by exact Sum.inl_ne_inr)
  · exact absurd h (by exact Sum.inr_ne_inl)
  · obtain rfl := Sum.inr_injective h
    rfl

/-- **The actions on homology of arcs of one component are equal.** -/
theorem basepointAction_congr {a b : D.Edge} (h : D.edgeComponent a = D.edgeComponent b) :
    basepointAction R D a = basepointAction R D b := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨⟨f, hf⟩, rfl⟩ := TotalHomology.mk_surjective R D c
  rw [basepointAction_mk, basepointAction_mk]
  refine (Submodule.Quotient.eq _).2 ?_
  show basepointMap R D a f - basepointMap R D b f ∈ LinearMap.range (differential R D)
  have hz : (khovanovMatrix R D).vecMulLinear (BasepointEquiv.chainsEquiv R D f) = 0 := by
    rw [← BasepointEquiv.chainsEquiv_differential, LinearMap.mem_ker.1 hf, map_zero]
  obtain ⟨u, hu⟩ := markMatrix_sub_mem_range_of_edgeComponent h hz
  refine ⟨(BasepointEquiv.chainsEquiv R D).symm u,
    (BasepointEquiv.chainsEquiv R D).injective ?_⟩
  rw [BasepointEquiv.chainsEquiv_differential, LinearEquiv.apply_symm_apply, hu, map_sub,
    BasepointEquiv.chainsEquiv_basepointMap, BasepointEquiv.chainsEquiv_basepointMap]

end KhovanovB
