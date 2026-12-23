import Canon.Lemmas.Soergel.Singular.Base.SingleStrand
import Canon.Soergel.Singular.Crossing

/-!
# The two differentials of a crossing with a strand of colour one

For a crossing of a strand of any colour with a strand of colour one the differentials `M_1 → M_0`
and `M_0 → M_1` compose, in either order, to the difference of the variables of the two ends of the
strand of colour one.

## Main results

* `FurtherTheory.SingularSoergel.positiveD_add_negativeD`.
* `FurtherTheory.SingularSoergel.positiveD_single_succ`,
  `FurtherTheory.SingularSoergel.negativeD_single_castSucc`: the values on generators.
-/

noncomputable section

namespace FurtherTheory.SingularSoergel

open Soergel.Singular Soergel.Singular.Base

variable {k : Type} [CommRing k]

section Maps

variable {a b i : ℕ} (ha : i < a) (hb : i < b)

theorem squareDown_leftValue_mul (y : Fin a ⊕ Fin b) (x : SquareRing k a b (i + 1)) :
    squareDown k ha hb (leftValue k a b (i + 1) y * x) =
      leftValue k a b i y * squareDown k ha hb x := by
  have h := squareDown_mul k ha hb (downClass_mul_leftValue k ha y) x
  rwa [mk_freeLeftValue] at h

theorem squareDown_rightValue_mul (y : Fin b ⊕ Fin a) (x : SquareRing k a b (i + 1)) :
    squareDown k ha hb (rightValue k a b (i + 1) y * x) =
      rightValue k a b i y * squareDown k ha hb x := by
  have h := squareDown_mul k ha hb (downClass_mul_rightValue k hb y) x
  rwa [mk_freeRightValue] at h

theorem squareUp_leftValue_mul (y : Fin a ⊕ Fin b) (x : SquareRing k a b i) :
    squareUp k ha hb (leftValue k a b i y * x) =
      leftValue k a b (i + 1) y * squareUp k ha hb x :=
  squareUp_mul k ha hb (upHom_leftValue k ha hb y) x

theorem squareUp_rightValue_mul (y : Fin b ⊕ Fin a) (x : SquareRing k a b i) :
    squareUp k ha hb (rightValue k a b i y * x) =
      rightValue k a b (i + 1) y * squareUp k ha hb x :=
  squareUp_mul k ha hb (upHom_rightValue k ha hb y) x

end Maps

variable {n i : ℕ}

/-- The values of the variables generate the bimodules of a crossing with a strand of colour one. -/
theorem strand_induction (hn : i ≤ n) (hi : i ≤ 1) {motive : SquareRing k n 1 i → Prop}
    (one : motive 1) (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : k) x, motive x → motive (c • x))
    (left : ∀ y x, motive x → motive (leftValue k n 1 i y * x))
    (right : ∀ y x, motive x → motive (rightValue k n 1 i y * x)) (x : SquareRing k n 1 i) :
    motive x := by
  have hx : x ∈ Algebra.adjoin k (Set.range (leftValue k n 1 i) ∪ Set.range (rightValue k n 1 i)) :=
    adjoin_strandValues (k := k) hn hi ▸ Algebra.mem_top
  suffices ∀ y, motive y → motive (x * y) from mul_one x ▸ this 1 one
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    exacts [left y, right y]
  | algebraMap c => exact fun y hy => Algebra.smul_def c y ▸ smul c y hy
  | add u v _ _ hu hv => exact fun y hy => add_mul u v y ▸ add _ _ (hu y hy) (hv y hy)
  | mul u v _ _ hu hv => exact fun y hy => mul_assoc u v y ▸ hu _ (hv y hy)

theorem squareDown_squareUp (hn : 0 < n) (x : SquareRing k n 1 0) :
    squareDown k hn one_pos (squareUp k hn one_pos x) =
      (leftValue k n 1 0 (.inr 0) - rightValue k n 1 0 (.inl 0)) * x := by
  induction x using strand_induction (k := k) (Nat.zero_le n) zero_le_one with
  | one => rw [squareUp_one hn, squareDown_one hn, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | smul c x hx => rw [map_smul, map_smul, hx, mul_smul_comm]
  | left y x hx => rw [squareUp_leftValue_mul, squareDown_leftValue_mul, hx, mul_left_comm]
  | right y x hx => rw [squareUp_rightValue_mul, squareDown_rightValue_mul, hx, mul_left_comm]

theorem squareUp_squareDown (hn : 0 < n) (x : SquareRing k n 1 1) :
    squareUp k hn one_pos (squareDown k hn one_pos x) =
      (leftValue k n 1 1 (.inr 0) - rightValue k n 1 1 (.inl 0)) * x := by
  induction x using strand_induction (k := k) hn le_rfl with
  | one =>
    rw [squareDown_one hn, ← mul_one (_ - _), sub_mul, map_sub, squareUp_leftValue_mul,
      squareUp_rightValue_mul, squareUp_one hn, sub_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | smul c x hx => rw [map_smul, map_smul, hx, mul_smul_comm]
  | left y x hx => rw [squareDown_leftValue_mul, squareUp_leftValue_mul, hx, mul_left_comm]
  | right y x hx => rw [squareDown_rightValue_mul, squareUp_rightValue_mul, hx, mul_left_comm]

/-- The two differentials compose to the difference of the variables of the two ends of the strand
of colour one. -/
theorem positiveD_add_negativeD (m : CrossingModule k n 1) :
    positiveD k n 1 (negativeD k n 1 m) + negativeD k n 1 (positiveD k n 1 m) =
      crossingMul k n 1 (fun i => leftValue k n 1 i (.inr 0)) m -
        crossingMul k n 1 (fun i => rightValue k n 1 i (.inl 0)) m := by
  funext i
  refine Eq.trans ?_ (sub_mul _ _ (m i))
  change positiveD k n 1 (negativeD k n 1 m) i + negativeD k n 1 (positiveD k n 1 m) i = _
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    have h := strand_relation (k := k) (n := 0) le_rfl zero_le_one
    rw [leftBlock, rightBlock, monicOf_empty, monicOf_empty, one_mul, mul_one,
      add_right_inj] at h
    rw [negativeD_zero, add_zero]
    refine (positiveD_last k 0 1 _).trans (Eq.symm ?_)
    exact mul_eq_zero_of_left (sub_eq_zero_of_eq (Polynomial.C_injective h)) _
  · obtain ⟨_ | _ | i, hi⟩ := i
    · exact (congrArg₂ (fun x y : SquareRing k n 1 0 => x + y)
        ((positiveD_castSucc k n 1 (negativeD k n 1 m) ⟨0, by omega⟩).trans
          ((congrArg _ (negativeD_succ k n 1 m ⟨0, by omega⟩)).trans (squareDown_squareUp hn _)))
        (negativeD_zero k n 1 _)).trans (add_zero _)
    · have hlast : Fin.last (min n 1) = ⟨0 + 1, hi⟩ := Fin.ext (by
        simp only [Fin.val_last]
        omega)
      have h : positiveD k n 1 (negativeD k n 1 m) ⟨0 + 1, hi⟩ = 0 := hlast ▸ positiveD_last k n 1 _
      exact (congrArg₂ (fun x y : SquareRing k n 1 1 => x + y) h
        ((negativeD_succ k n 1 (positiveD k n 1 m) ⟨0, by omega⟩).trans
        ((congrArg _ (positiveD_castSucc k n 1 m ⟨0, by omega⟩)).trans
          (squareUp_squareDown hn _)))).trans (zero_add _)
    · omega

/-- The differential of the negative crossing sends the generator of `M_0` to that of `M_1`. -/
theorem negativeD_single_castSucc (j : Fin (min n 1)) :
    negativeD k n 1 (Pi.single j.castSucc 1) = Pi.single j.succ 1 := by
  have hn : 0 < min n 1 := j.pos
  have hj : ∀ l : Fin (min n 1), l = ⟨0, hn⟩ := fun l => Fin.ext (by
    have := l.isLt
    simp only
    omega)
  obtain rfl := hj j
  funext i
  induction i using Fin.cases with
  | zero =>
    rw [negativeD_zero]
    exact (Pi.single_eq_of_ne (M := fun t : Fin (min n 1 + 1) => SquareRing k n 1 t)
      (Fin.succ_ne_zero _).symm 1).symm
  | succ l =>
    obtain rfl := hj l
    rw [negativeD_succ, Pi.single_eq_same, Pi.single_eq_same]
    exact squareUp_one (lt_min_iff.mp hn).1

/-- The differential of the positive crossing vanishes on `M_0`. -/
theorem positiveD_single_castSucc (j : Fin (min n 1)) :
    positiveD k n 1 (Pi.single j.castSucc 1) = 0 := by
  funext i
  induction i using Fin.lastCases with
  | last => exact positiveD_last k n 1 _
  | cast l =>
    rw [positiveD_castSucc]
    refine (congrArg _ (Pi.single_eq_of_ne (M := fun t : Fin (min n 1 + 1) => SquareRing k n 1 t)
      (fun h => ?_) 1)).trans (map_zero _)
    have := congrArg Fin.val h
    simp only [Fin.val_succ, Fin.val_castSucc] at this
    omega

/-- The differential of the positive crossing sends the generator of `M_1` to the difference of the
variables of the two ends of the strand of colour one. -/
theorem positiveD_single_succ (j : Fin (min n 1)) :
    positiveD k n 1 (Pi.single j.succ 1) =
      crossingMul k n 1 (fun i => leftValue k n 1 i (.inr 0)) (Pi.single j.castSucc 1) -
        crossingMul k n 1 (fun i => rightValue k n 1 i (.inl 0)) (Pi.single j.castSucc 1) := by
  rw [← positiveD_add_negativeD, positiveD_single_castSucc, map_zero, add_zero,
    negativeD_single_castSucc]

end FurtherTheory.SingularSoergel
