/-
The lift of series of unframed chord diagrams to series of chord diagrams.
-/
import Canon.Kontsevich.Framed
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.Completion

/-!
# The lift of series of unframed chord diagrams

The section of the projection onto unframed chord diagrams that the deframing operator induces
is a homomorphism of algebras on one circle and respects connected sums along a circle of
diagrams on several circles. The lift `Kontsevich.framedIntegral.toFramed` of series of unframed
chord diagrams to series of chord diagrams, which applies the section degree by degree,
therefore respects products, powers, inverses and connected sums.

## Main results

* `Kontsevich.framedIntegral.toFramed_mul`, `toFramed_one`, `toFramed_pow`,
  `toFramed_ringInverse`: the lift is multiplicative on one circle.
* `Kontsevich.framedIntegral.toFramed_connectedSum`, `toFramed_foldr_connectedSum`: the lift
  respects connected sums along a circle, and iterated ones.
* `Kontsevich.framedIntegral_hump_zero_eq_toFramed`: the framed integral of the hump with framing
  zero is the lift of its Kontsevich integral.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

/-- On one circle the section induced by the deframing operator is multiplicative. -/
theorem unframedSection_mul (a b : ReducedSpace ℂ 1) :
    unframedSection ℂ 1 (a * b) = unframedSection ℂ 1 a * unframedSection ℂ 1 b := by
  obtain ⟨a, rfl⟩ := Space.toReduced_surjective ℂ a
  obtain ⟨b, rfl⟩ := Space.toReduced_surjective ℂ b
  rw [← Space.toReduced_mul, unframedSection_toReduced, unframedSection_toReduced,
    unframedSection_toReduced, deframe_mul]

/-- The lift of series of unframed chord diagrams on a circle respects products. -/
theorem framedIntegral.toFramed_mul (x y : Completed ℂ 1) :
    framedIntegral.toFramed (x * y) = framedIntegral.toFramed x * framedIntegral.toFramed y := by
  funext d
  apply Subtype.ext
  change unframedSection ℂ 1 ((x * y) d) = ((framedIntegral.toFramed x
    * framedIntegral.toFramed y) d : Space ℂ 1)
  rw [Completed.mul_apply, Space.Completed.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [unframedSection_mul]
  rfl

/-- The lift of the unit series of unframed chord diagrams on a circle is the unit. -/
theorem framedIntegral.toFramed_one : framedIntegral.toFramed (1 : Completed ℂ 1) = 1 := by
  funext d
  apply Subtype.ext
  change unframedSection ℂ 1 ((1 : Completed ℂ 1) d) = ((1 : Space.Completed ℂ 1) d : Space ℂ 1)
  rw [Completed.one_apply, Space.Completed.one_apply]
  split_ifs
  · exact unframedSection_one ℂ
  · exact map_zero _

/-- The lift of series of unframed chord diagrams on a circle respects powers. -/
theorem framedIntegral.toFramed_pow (x : Completed ℂ 1) (m : ℕ) :
    framedIntegral.toFramed (x ^ m) = framedIntegral.toFramed x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, framedIntegral.toFramed_one]
  | succ m ih => rw [pow_succ, pow_succ, framedIntegral.toFramed_mul, ih]

/-- The lift of an invertible series of unframed chord diagrams on a circle is invertible, and
the lift of its inverse is the inverse of its lift. -/
theorem framedIntegral.toFramed_ringInverse {x : Completed ℂ 1} (hx : IsUnit x) :
    framedIntegral.toFramed (Ring.inverse x) = Ring.inverse (framedIntegral.toFramed x) := by
  have h : framedIntegral.toFramed x * framedIntegral.toFramed (Ring.inverse x) = 1 := by
    rw [← framedIntegral.toFramed_mul, Ring.mul_inverse_cancel _ hx, framedIntegral.toFramed_one]
  have hu : IsUnit (framedIntegral.toFramed x) := IsUnit.of_mul_eq_one _ h
  rw [← mul_one (Ring.inverse (framedIntegral.toFramed x)), ← h, ← mul_assoc,
    Ring.inverse_mul_cancel _ hu, one_mul]

variable {n : ℕ}

/-- The section induced by the deframing operator respects connected sums along a circle. -/
theorem unframedSection_connectedSum (i : Fin n) (a : ReducedSpace ℂ 1) (x : ReducedSpace ℂ n) :
    unframedSection ℂ n (ReducedSpace.connectedSum i a x)
      = Space.connectedSum i (unframedSection ℂ 1 a) (unframedSection ℂ n x) := by
  obtain ⟨a, rfl⟩ := Space.toReduced_surjective ℂ a
  obtain ⟨x, rfl⟩ := Space.toReduced_surjective ℂ x
  rw [← Space.toReduced_connectedSum, unframedSection_toReduced, unframedSection_toReduced,
    unframedSection_toReduced, deframe_connectedSum]

/-- The lift of series of unframed chord diagrams respects connected sums along a circle. -/
theorem framedIntegral.toFramed_connectedSum (i : Fin n) (a : Completed ℂ 1)
    (x : Completed ℂ n) :
    framedIntegral.toFramed (Completed.connectedSum i a x)
      = Space.Completed.connectedSum i (framedIntegral.toFramed a)
          (framedIntegral.toFramed x) := by
  funext d
  apply Subtype.ext
  change unframedSection ℂ n (Completed.connectedSum i a x d)
    = (Space.Completed.connectedSum i (framedIntegral.toFramed a)
        (framedIntegral.toFramed x) d : Space ℂ n)
  rw [Completed.connectedSum_apply, Space.Completed.connectedSum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [unframedSection_connectedSum]
  rfl

/-- The lift of an iterated connected sum along the circles of a list is the iterated connected
sum of the lifts. -/
theorem framedIntegral.toFramed_foldr_connectedSum (a : Fin n → Completed ℂ 1)
    (l : List (Fin n)) (x : Completed ℂ n) :
    framedIntegral.toFramed (l.foldr (fun i y => Completed.connectedSum i (a i) y) x)
      = l.foldr (fun i y => Space.Completed.connectedSum i (framedIntegral.toFramed (a i)) y)
          (framedIntegral.toFramed x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, framedIntegral.toFramed_connectedSum, ih]

/-- The framed integral of the hump with framing zero is the lift of its Kontsevich integral. -/
theorem framedIntegral_hump_zero_eq_toFramed :
    framedIntegral hump 0 = framedIntegral.toFramed (integral hump) := by
  rw [framedIntegral_eq_mul]
  have h0 : framedIntegral.expTheta (((0 : Fin 1 → ℤ) 0 : ℂ) / 2) = 1 := by
    funext d
    apply Subtype.ext
    change ((((0 : Fin 1 → ℤ) 0 : ℂ) / 2) ^ d / (d.factorial : ℂ))
      • Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d = _
    rw [Space.Completed.one_apply]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [if_pos rfl, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
    · rw [if_neg hd.ne']
      simp [zero_pow hd.ne']
  rw [h0, mul_one]

end Kontsevich

end
