/-
The images of the PBW monomials of Lusztig's algebra `f` in the quantized enveloping algebra, and
Lusztig's form on them.
-/
import Canon.Lemmas.QuantumGroup.LusztigPBW.Opposition
import Canon.Lemmas.QuantumGroup.LusztigPBW.Orthogonal
import Canon.Published.QuantumGroup.PBWMonomial

/-!
# Images and orthogonality of the PBW monomials

For a reduced word of a Cartan datum of finite type:

* `Published.QuantumGroup.toUqPos_pbwMonomial`: the image of the PBW monomial with exponents `c` in
  the quantized enveloping algebra is `E^(c)`;
* `Published.QuantumGroup.range_star_pbwMonomial`: with every product reversed, the PBW monomials
  are the members of the set `QuantumGroup.LusztigAlgebraB.pbwMonomials`;
* `Published.QuantumGroup.form_pbwMonomial`: they are pairwise orthogonal for Lusztig's form, and
  their norms are products.

For a longest word:

* `Published.QuantumGroup.range_pbwMonomial`: the PBW monomials are the members of the set
  `QuantumGroup.LusztigAlgebraB.pbwMonomials` of the opposite word;
* `Published.QuantumGroup.span_range_pbwMonomial`: they span `f`.
-/

namespace Published.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
  {w : List I}

section

variable (hw : C.IsReducedWord w)

/-- The image of a PBW monomial of `f` in the quantized enveloping algebra is the monomial with the
same exponents. -/
theorem toUqPos_pbwMonomial (c : Fin w.length → ℕ) :
    LusztigAlgebraB.toUqPos C (pbwMonomial hC hw c) =
      Uq.posDividedMonomial (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ C w c :=
  (existsUnique_toUqPos_eq_posDividedMonomial hC hw c).exists.choose_spec

/-- A PBW monomial is the only element of `f` with its image in the quantized enveloping
algebra. -/
theorem eq_pbwMonomial_iff (c : Fin w.length → ℕ) (x : LusztigAlgebraB C) :
    x = pbwMonomial hC hw c ↔ LusztigAlgebraB.toUqPos C x =
      Uq.posDividedMonomial (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ C w c :=
  have h := toUqPos_pbwMonomial hC hw c
  ⟨fun hx => hx ▸ h, fun hx =>
    (existsUnique_toUqPos_eq_posDividedMonomial hC hw c).unique hx h⟩

/-- With every product reversed, the PBW monomials with all exponents are the members of
`LusztigAlgebraB.pbwMonomials`. -/
theorem range_star_pbwMonomial :
    Set.range (fun c => LusztigAlgebraB.star C (pbwMonomial hC hw c)) =
      LusztigAlgebraB.pbwMonomials C w := by
  ext x
  rw [LusztigAlgebraB.mem_pbwMonomials_iff_toUq_star hC]
  refine exists_congr fun c => ⟨?_, fun h => ?_⟩
  · rintro rfl
    rw [LusztigAlgebraB.star_star]
    exact toUqPos_pbwMonomial hC hw c
  · exact (congrArg _ ((eq_pbwMonomial_iff hC hw c _).2 h).symm).trans
      (LusztigAlgebraB.star_star C x)

/-- **Orthogonality and norms of the PBW monomials.**  Lusztig's form of two PBW monomials is `0` if
their exponents differ, and `∏_r ∏_(s = 1)^(c_r) (1 - q_(i_r) ^ (2 s))⁻¹` if not. -/
theorem form_pbwMonomial (c c' : Fin w.length → ℕ) :
    LusztigAlgebraB.form C (pbwMonomial hC hw c) (pbwMonomial hC hw c') =
      if c = c' then ∏ r : Fin w.length, ∏ s ∈ Finset.range (c r),
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d (w.get r)) ^ (2 * (s + 1)))⁻¹ else 0 := by
  have key (c : Fin w.length → ℕ) := (congrArg (LusztigAlgebraB.toUq hC)
    (LusztigAlgebraB.star_star C (pbwMonomial hC hw c))).trans (toUqPos_pbwMonomial hC hw c)
  exact (LusztigAlgebraB.form_star C _ _).symm.trans
    (LusztigAlgebraB.form_eq_of_toUq_star_eq hC hw (key c) (key c'))

/-- The norm of a PBW monomial does not vanish. -/
theorem form_pbwMonomial_self_ne_zero (c : Fin w.length → ℕ) :
    LusztigAlgebraB.form C (pbwMonomial hC hw c) (pbwMonomial hC hw c) ≠ 0 := by
  rw [form_pbwMonomial, if_pos rfl]
  refine Finset.prod_ne_zero_iff.mpr fun r _ => Finset.prod_ne_zero_iff.mpr fun s _ =>
    inv_ne_zero fun h => ?_
  have h1 := LusztigAlgebraB.inv_mk0_X_pow_ne_one (C.d (w.get r) * (2 * (s + 1)))
    (Nat.mul_ne_zero (C.d_pos _).ne' (by omega))
  rw [inv_pow, ne_eq, inv_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_mk0,
    Units.val_one, pow_mul] at h1
  exact h1 (sub_eq_zero.mp h).symm

/-- The PBW monomials of a reduced word are linearly independent. -/
theorem linearIndependent_pbwMonomial :
    LinearIndependent (RatFunc ℚ) (pbwMonomial hC hw) := by
  rw [linearIndependent_iff']
  intro s g hg c hc
  have h := congrArg (LusztigAlgebraB.form C (pbwMonomial hC hw c)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single c] at h
  · rw [map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (form_pbwMonomial_self_ne_zero hC hw c)
  · intro c' _ hne
    rw [map_smul, form_pbwMonomial, if_neg hne.symm, smul_zero]
  · exact fun h0 => absurd hc h0

end

section

variable (hw : C.IsLongestWord w)

/-- **The monomials of Lusztig.**  Let a longest word `w` send every simple root `α_i` to
`-α_(σ i)`.  The PBW monomials of `w` are the members of `LusztigAlgebraB.pbwMonomials` for the word
`w` read backwards with `σ` applied to its letters. -/
theorem range_pbwMonomial {σ : I → I}
    (hσ : ∀ i, C.wordProd w (Finsupp.single i 1) = -Finsupp.single (σ i) 1) :
    Set.range (pbwMonomial hC hw.1) = LusztigAlgebraB.pbwMonomials C (w.map σ).reverse := by
  refine Set.image_injective.2 (LusztigAlgebraB.toUq_injective hC) (Eq.trans ?_
    (LusztigAlgebraB.image_toUq_pbwMonomials_reverse_map hC hw hσ).symm)
  rw [← Set.range_comp]
  exact congrArg Set.range (funext (toUqPos_pbwMonomial hC hw.1))

/-- The PBW monomials of a longest word span `f`. -/
theorem span_range_pbwMonomial :
    Submodule.span (RatFunc ℚ) (Set.range (pbwMonomial hC hw.1)) = ⊤ := by
  obtain ⟨σ, hσ⟩ := CartanDatum.IsLongestWord.exists_opposition C hw
  rw [range_pbwMonomial hC hw hσ]
  exact LusztigAlgebraB.span_pbwMonomials hC (CartanDatum.IsLongestWord.reverse C
    (CartanDatum.IsLongestWord.map hσ hw))

end

end Published.QuantumGroup
