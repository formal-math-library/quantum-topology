import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Twist

/-!
# Traces for a sum of copies

If a twisted piece is a sum of shifted copies of a second one, and the automorphism permutes the
copies, the traces are the sums of the shifted traces of the second one over the copies that do not
move.

* `QuantumGroup.PositivityRoute.TwistedPiece.twistTrace_eq_sum_of_copies`.
-/

namespace QuantumGroup.PositivityRoute.TwistedPiece

variable {O A : Type} [Ring A] [Algebra ℝ A] {H : GradedHoms O A} {τ : Twist H}
  {Q R : TwistedPiece τ} {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → ℤ} {a b : ι → A}
  {κ : Equiv.Perm ι}

/-- **The traces for a sum of copies** that the automorphism permutes. -/
theorem twistTrace_eq_sum_of_copies (ha : ∀ i, a i ∈ R.homs Q.toPiece (s i))
    (hb : ∀ i, b i ∈ Q.homs R.toPiece (-s i)) (hba : ∀ i j, b i * a j = if i = j then R.idem else 0)
    (hab : ∑ i, a i * b i = Q.idem) (hκ : ∀ i, Q.inv * τ.map (a i) * R.iso = a (κ i))
    (hκ' : ∀ i, R.inv * τ.map (b i) * Q.iso = b (κ i)) (S : TwistedPiece τ) (N : ℤ) :
    S.twistTrace Q N = ∑ i with κ i = i, S.twistTrace R (N - s i) ∧
      Q.twistTrace S N = ∑ i with κ i = i, R.twistTrace S (N + s i) := by
  constructor
  · rw [twistTrace, trace_eq_sum_trace _
      (fun i => Piece.postcomp S.toPiece (ha i) (sub_add_cancel N (s i)))
      (fun i => Piece.postcomp S.toPiece (hb i) (sub_eq_add_neg N (s i)).symm) fun f =>
        Subtype.ext ?_, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h : ∀ g : S.homs R.toPiece (N - s i), b i * (Q.inv * τ.map (a i * g) * S.iso) =
          if κ i = i then R.inv * τ.map g * S.iso else 0 := fun g => by
        have h1 : τ.map (g : A) = R.iso * (R.inv * τ.map g) := by
          rw [← mul_assoc, R.iso_mul_inv, ← map_mul, g.2.2.1]
        calc b i * (Q.inv * τ.map (a i * g) * S.iso)
            = b i * (Q.inv * τ.map (a i) * R.iso) * (R.inv * τ.map g * S.iso) := by
              conv_lhs => rw [map_mul, h1]
              simp only [mul_assoc]
          _ = _ := by
              rw [hκ, hba]
              by_cases hi : κ i = i
              · rw [if_pos hi, if_pos hi.symm, ← mul_assoc, ← mul_assoc, R.inv_mem.2.1]
              · rw [if_neg hi, if_neg (Ne.symm hi), zero_mul]
      split_ifs with hi
      · exact congrArg _ (LinearMap.ext fun g => Subtype.ext ((h g).trans (if_pos hi)))
      · exact (congrArg _ (LinearMap.ext fun g => Subtype.ext ((h g).trans (if_neg hi)))).trans
          (map_zero _)
    · refine (AddSubmonoidClass.coe_finsetSum _ _).trans ?_
      exact (Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm).trans
        ((Finset.sum_mul _ _ _).symm.trans (by rw [hab, f.2.2.1]))
  · rw [twistTrace, trace_eq_sum_trace _
      (fun i => Piece.precomp S.toPiece (hb i) (show -s i + (N + s i) = N by ring))
      (fun i => Piece.precomp S.toPiece (ha i) (add_comm (s i) N)) fun f =>
        Subtype.ext ?_, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h : ∀ g : R.homs S.toPiece (N + s i), S.inv * τ.map (g * b i) * Q.iso * a i =
          if κ i = i then S.inv * τ.map g * R.iso else 0 := fun g => by
        have h1 : τ.map (g : A) = τ.map g * R.iso * R.inv := by
          rw [mul_assoc, R.iso_mul_inv, ← map_mul, g.2.2.2]
        calc S.inv * τ.map (g * b i) * Q.iso * a i
            = S.inv * τ.map g * R.iso * (R.inv * τ.map (b i) * Q.iso) * a i := by
              conv_lhs => rw [map_mul, h1]
              simp only [mul_assoc]
          _ = _ := by
              rw [hκ', mul_assoc, hba]
              by_cases hi : κ i = i
              · rw [if_pos hi, if_pos hi, mul_assoc, R.iso_mem.2.2]
              · rw [if_neg hi, if_neg hi, mul_zero]
      split_ifs with hi
      · exact congrArg _ (LinearMap.ext fun g => Subtype.ext ((h g).trans (if_pos hi)))
      · exact (congrArg _ (LinearMap.ext fun g => Subtype.ext ((h g).trans (if_neg hi)))).trans
          (map_zero _)
    · refine (AddSubmonoidClass.coe_finsetSum _ _).trans ?_
      exact (Finset.sum_congr rfl fun i _ => mul_assoc _ _ _).trans
        ((Finset.mul_sum _ _ _).symm.trans (by rw [hab, f.2.2.2]))

end QuantumGroup.PositivityRoute.TwistedPiece
