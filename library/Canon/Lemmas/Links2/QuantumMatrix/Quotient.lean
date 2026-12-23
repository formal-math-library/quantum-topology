/-
The kernel of the map from the quantum matrix algebra onto O_q(SL_n).
-/
import Canon.Published2.QuantumMatrix.Hom
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# The kernel of the map from `O_q(M_n)` onto `O_q(SL_n)`

The map from the quantum matrix algebra onto `O_q(SL_n)` induces an isomorphism on the quotient by
the ideal that `det_q - 1` generates.

## Main results

* `Published2.QuantumMatrix.toOqSL_det`: the map sends the quantum determinant to `1`.
* `Published2.QuantumMatrix.bijective_liftₐ_toOqSL`: the induced map is bijective.
-/

open QuantumGroup

universe u v

namespace Published2.QuantumMatrix

@[simp]
theorem lift_gen {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ} {B : Type v} [Ring B] [Algebra R B]
    (X : Matrix (Fin n) (Fin n) B) (hX : IsQuantumMatrix q X) (i j : Fin n) :
    lift X hX (FRTBialgebra.gen _ i j) = X i j :=
  FRTBialgebra.lift_gen X _ i j

variable (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ)

theorem toOqSL_gen (i j : Fin n) : toOqSL R q n (FRTBialgebra.gen _ i j) = OqSL.x i j :=
  lift_gen _ _ i j

/-- The map onto `O_q(SL_n)` sends the quantum determinant to `1`. -/
theorem toOqSL_det : toOqSL R q n (det R q n) = 1 :=
  (map_qdet (toOqSL R q n) q _).trans <|
    (congrArg (qdet q) (funext₂ (toOqSL_gen R q n))).trans OqSL.qdet_x

/-- Elements that are congruent modulo `det_q - 1` have the same image in `O_q(SL_n)`. -/
theorem ringCon_detIdeal_le_ker :
    (detIdeal R q n).ringCon ≤ RingCon.ker (toOqSL R q n).toRingHom := by
  intro a b h
  have h' : detIdeal R q n ≤ TwoSidedIdeal.ker (toOqSL R q n) :=
    TwoSidedIdeal.span_le.2 (Set.singleton_subset_iff.2 ((TwoSidedIdeal.mem_ker _).2 (by
      rw [map_sub, toOqSL_det, map_one, sub_self])))
  exact TwoSidedIdeal.ringCon_le_iff.1 h' h

/-- The classes of the generators of `O_q(M_n)` modulo `det_q - 1` satisfy the defining relations of
`O_q(SL_n)`. -/
theorem rel_mk_gen ⦃a b : (detIdeal R q n).ringCon.Quotient⦄
    (h : Rel q (fun i j => RingCon.mkₐ R (detIdeal R q n).ringCon
      (FRTBialgebra.gen (glRMatrix q⁻¹ n) i j)) a b) : a = b := by
  refine rel_iff.2 ⟨(isQuantumMatrix_iff_isQMatrix.1
    (isRTT_iff_isQuantumMatrix.1 (FRTBialgebra.isRTT_gen _))).map _, ?_⟩ h
  refine (map_qdet (RingCon.mkₐ R (detIdeal R q n).ringCon) q _).symm.trans ?_
  exact Quotient.sound ((TwoSidedIdeal.rel_iff _ _ _).2 (TwoSidedIdeal.subset_span rfl))

/-- The map that the quotient map induces on the quotient of `O_q(M_n)` by `det_q - 1` is
bijective. -/
theorem bijective_liftₐ_toOqSL : Function.Bijective
    (RingCon.liftₐ _ (toOqSL R q n) (ringCon_detIdeal_le_ker R q n)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨OqSL.lift _ (rel_mk_gen R q n), fun a => ?_, fun a => ?_⟩
  · refine DFunLike.congr_fun (f := (OqSL.lift _ (rel_mk_gen R q n)).comp
      (RingCon.liftₐ _ (toOqSL R q n) (ringCon_detIdeal_le_ker R q n)))
      (g := AlgHom.id R _) ?_ a
    exact RingCon.Quotient.hom_extₐ (FRTBialgebra.hom_ext fun i j => by simp [toOqSL_gen])
  · refine DFunLike.congr_fun (f := (RingCon.liftₐ _ (toOqSL R q n)
      (ringCon_detIdeal_le_ker R q n)).comp (OqSL.lift _ (rel_mk_gen R q n)))
      (g := AlgHom.id R _) ?_ a
    refine OqSL.hom_ext fun i j => ?_
    rw [AlgHom.comp_apply, OqSL.lift_x]
    exact toOqSL_gen R q n i j

end Published2.QuantumMatrix
