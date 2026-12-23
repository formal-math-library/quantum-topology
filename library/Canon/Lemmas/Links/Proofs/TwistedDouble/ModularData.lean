import Canon.Lemmas.TensorCat.MignardSchauenburg.ModularData

/-!
# The modular data of the twisted doubles of a group of order `pq` in terms of labels

For a non-abelian group `G` of order `pq` with `p` odd, the simple objects of the centre of the
graded vector spaces twisted by a 3-cocycle inflated from the quotient of order `p` have labels, and
the S-matrix and the twists have been written down as functions of the labels. For the cocycles
whose exponents are squares prime to `p` these functions are the S-matrix and the twists of the
centre.

For `p = 2` they are not: some simple object has a twist that no label has.

## Main results

* `Published.Links.TwistedDouble.labelS_eq`: the function of the labels is the S-matrix.
* `Published.Links.TwistedDouble.labelTwist_eq`: the function of the labels is the twist.
* `Published.Links.TwistedDouble.exists_twistScalar_ne_labelTwist`: the case `p = 2` is different.
-/

open CategoryTheory TensorCat TensorCat.MignardSchauenburg TensorCat.DrinfeldCenter TensorCat.VecG

namespace Published.Links.TwistedDouble

variable {G : Type} [Group G] [Finite G] {q : ℕ} [Fact q.Prime]

section Odd

variable {p : ℕ} [Fact p.Prime] (F : Frame G p q) (hp : p ≠ 2) {s : ℕ} (hs : (s : ZMod p) ≠ 0)

/-- **The S-matrix in terms of labels.** The matrix `TensorCat.MignardSchauenburg.Frame.labelS` is
the S-matrix `TensorCat.sMatrix` of the centre of the graded vector spaces twisted by the cocycle
with exponent `s ^ 2`, its rows and columns being indexed by the labels of the simple objects. -/
theorem labelS_eq : F.labelS =
    (sMatrix ℂ (centerTwist ℂ (inflCocycle F.proj (s ^ 2)))).submatrix (F.labelEquiv hp hs)
      (F.labelEquiv hp hs) :=
  funext₂ fun a b => (F.sMatrix_labelClass hp hs a b).symm

/-- **The twists in terms of labels.** The value of `TensorCat.MignardSchauenburg.Frame.labelTwist`
at a label is the scalar `TensorCat.twistScalar` by which the twist of the centre acts on the simple
objects with this label. -/
theorem labelTwist_eq (a : F.Label) (X : DrinfeldCenter (VecG ℂ (inflCocycle F.proj (s ^ 2))))
    [Simple X] (hX : F.labelEquiv hp hs a = SimpleClass.mk X) :
    F.labelTwist a = twistScalar ℂ (centerTwist ℂ (inflCocycle F.proj (s ^ 2))) X := by
  rw [← F.twistScalar_labelClass hp hs a, hX]
  exact twistScalar_eq_of_iso ℂ _ (SimpleClass.nonempty_out_mk_iso X).some

end Odd

/-- For `p = 2` the twists of the simple objects are not the values of
`TensorCat.MignardSchauenburg.Frame.labelTwist`: one of them is `-i`, which is the twist of no
label. -/
theorem exists_twistScalar_ne_labelTwist (F : Frame G 2 q) :
    ∃ X : DrinfeldCenter (VecG ℂ (inflCocycle F.proj (1 ^ 2))), Simple X ∧
      ∀ a, F.labelTwist a ≠ twistScalar ℂ (centerTwist ℂ (inflCocycle F.proj (1 ^ 2))) X := by
  refine ⟨F.pObj (1 ^ 2) 1 1, F.simple_pObj _ _ _, fun a h => ?_⟩
  have h2 : rootChar 2 (1 * 1) = rootChar (2 ^ 2) 2 := (rootChar_sq_mul (p := 2) 1).symm
  have h3 : rootChar (2 ^ 2) ((1 ^ 2 * (1 : ZMod 2).val * (1 : ZMod 2).val : ℕ) : ZMod (2 ^ 2)) *
      rootChar 2 (1 * 1) = rootChar (2 ^ 2) 3 := by
    rw [h2, ← AddChar.map_add_eq_mul]
    rfl
  rw [F.twistScalar_pObj, h3] at h
  cases a with
  | inl K =>
    have hK : ∀ K : ZMod (2 ^ 2), K ^ 2 ≠ 3 := by decide
    exact hK K (rootChar_injective (Units.ext h))
  | inr o =>
    have h4 := congrArg (· ^ q) (Units.ext h : rootChar q _ = rootChar (2 ^ 2) 3)
    simp only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      AddChar.map_zero_eq_one] at h4
    have h5 : ((q * 3 : ℕ) : ZMod (2 ^ 2)) = 0 := by
      refine rootChar_injective ?_
      rw [AddChar.map_zero_eq_one, h4]
      push_cast
      rfl
    have h6 : 2 ^ 2 ∣ q := (Nat.Coprime.dvd_mul_right (by norm_num)).1
      ((ZMod.natCast_eq_zero_iff _ _).1 h5)
    have h7 := (Nat.Prime.eq_one_or_self_of_dvd Fact.out 2 ((dvd_pow_self 2 two_ne_zero).trans h6))
    omega

end Published.Links.TwistedDouble
