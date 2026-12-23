import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Rotation
import Canon.Lemmas.FurtherTheorems.CanonicalBasis.Folding.Twist
import Canon.Lemmas.QuantumGroup.Positivity.Objects.LawsProofs

/-!
# The rotation as a twist

The rotation of the fibres is an automorphism of finite order of the system of words of the
unfolded datum, and every word of fibres is a twisted piece.

* `FurtherTheorems.CanonicalBasis.wordTwist`: the automorphism.
* `FurtherTheorems.CanonicalBasis.fibrePiece`: a word of fibres.
-/

namespace FurtherTheorems.CanonicalBasis

open QuantumGroup QuantumGroup.PositivityRoute

variable {I : Type} [LinearOrder I] [Fintype I] (C : CartanDatum I) (ν : I → ℕ)

/-- The operators between the words of the unfolded datum. -/
noncomputable abbrev foldHoms :
    GradedHoms (Word (foldWeight C ν)) (Module.End ℝ (Pol (foldWeight C ν))) :=
  (operatorLaws (unfold C) (pairing_unfold_self C)).wordHoms (foldWeight C ν)

/-- The rotation as an automorphism of finite order. -/
noncomputable def wordTwist : Twist (foldHoms C ν) where
  map := rotate C ν
  obj := rotateWord C
  map_mem := rotate_mem_gradedOperators C
  order := orderOf (rotateVar C ν) * orderOf (rotation C)
  order_pos := Nat.mul_pos (orderOf_pos _) (orderOf_pos _)
  map_pow := by rw [← map_pow, pow_mul, pow_orderOf_eq_one, one_pow, map_one]
  iterate_obj := by
    have h : ∀ (n : ℕ) (u : Word (foldWeight C ν)),
        ((rotateWord C)^[n] u).1 = u.1.map (rotation C ^ n) := by
      intro n
      induction n with
      | zero => exact fun u => (List.map_id _).symm
      | succ n ih =>
        intro u
        rw [Function.iterate_succ_apply, ih, pow_succ, rotateWord, List.map_map]
        rfl
    refine funext fun u => Subtype.ext ?_
    rw [h, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    exact List.map_id _

variable {ν}

/-- A word of fibres as a twisted piece. -/
noncomputable def fibrePiece (w : Word ν) : TwistedPiece (wordTwist C ν) where
  toPiece := (operatorLaws (unfold C) (pairing_unfold_self C)).wordPiece (foldWord C w)
  iso := 1
  inv := 1
  iso_mem := ⟨(one_mem_rotateWord C w).1, by simp, by simp⟩
  inv_mem := ⟨(one_mem_rotateWord C w).2, by simp, by simp⟩
  inv_mul_iso := mul_one 1
  iso_mul_inv := by simp
  exists_iterate := ⟨1, one_pos, by simp⟩

end FurtherTheorems.CanonicalBasis
