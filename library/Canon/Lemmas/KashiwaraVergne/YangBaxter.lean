import Canon.Lemmas.KashiwaraVergne.Cosimplicial

/-!
# The Yang–Baxter equation for `R = exp r`

Propositions 8.2 and 8.3 of Alekseev and Torossian for the tangential automorphism `R = exp r`
of the tuple `r = (y, 0)` in two variables, in three strands `x`, `y`, `z`:

* `KV.tanExp_r_yangBaxter`: `R^{1,2} R^{1,3} R^{2,3} = R^{2,3} R^{1,3} R^{1,2}`;
* `KV.tanExp_r_coproduct_left`: `R^{12,3} = R^{1,3} R^{2,3}`;
* `KV.tanExp_conj_r_coproduct_right'`: `F^{3,2} R^{1,23} (F^{3,2})⁻¹ = R^{1,3} R^{1,2}` for a
  tangential automorphism `F = exp u` with `F (x + y) = ch(x, y)`, which is the second part of
  Proposition 8.3 with the strands `2` and `3` exchanged.

All the maps are filtered algebra maps, so they are compared on the three variables. The
automorphism `R^s` attached to a partial map `s` of strands conjugates the variables of the
strands that `s` sends to the first strand by the exponential of the sum `h` of the variables
that `s` sends to the second strand, and fixes the other variables: `R^{1,2}` sends `x` to
`e^{-y} x e^{y}`, `R^{1,3}` sends `x` to `e^{-z} x e^{z}`, `R^{2,3}` sends `y` to
`e^{-z} y e^{z}`, and `R^{1,23}` sends `x` to `e^{-(y + z)} x e^{y + z}`. The automorphism
`F^{2,3}` fixes `x` and sends `y + z` to `ch(y, z)`, whose exponential is `e^{y} e^{z}`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-! ### Exponentials and conjugation -/

section Exp

variable [CharZero K] {X Y : Type*}

/-- `exp h * (exp (-h) * w) = w` for a series `h` without constant term. -/
private theorem exp_mul_exp_neg_mul {h : Ass K X} (hh : coeff [] h = 0) (w : Ass K X) :
    GradedCompletion.exp h * (GradedCompletion.exp (-h) * w) = w := by
  rw [← mul_assoc, exp_mul_exp_neg hh, one_mul]

/-- The exponential of a conjugate `e^{-h} f e^{h}` is the conjugate of the exponential. -/
private theorem exp_conj {h f : Ass K X} (hh : coeff [] h = 0) (hf : coeff [] f = 0) :
    GradedCompletion.exp (GradedCompletion.exp (-h) * f * GradedCompletion.exp h) =
      GradedCompletion.exp (-h) * GradedCompletion.exp f * GradedCompletion.exp h := by
  have hc := (isFilteredAlgHom_conj (exp_neg_mul_exp hh) (exp_mul_exp_neg hh)).map_exp hf
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hc
  rw [mul_assoc, mul_assoc, hc]

/-- The exponential of the opposite of a conjugate `e^{-h} f e^{h}`. -/
private theorem exp_neg_conj {h f : Ass K X} (hh : coeff [] h = 0) (hf : coeff [] f = 0) :
    GradedCompletion.exp (-(GradedCompletion.exp (-h) * f * GradedCompletion.exp h)) =
      GradedCompletion.exp (-h) * GradedCompletion.exp (-f) * GradedCompletion.exp h := by
  have e : -(GradedCompletion.exp (-h) * f * GradedCompletion.exp h) =
      GradedCompletion.exp (-h) * -f * GradedCompletion.exp h := by
    rw [mul_neg (α := Ass K X), neg_mul (α := Ass K X)]
  rw [e, exp_conj hh (by rw [map_neg, hf, neg_zero])]

/-- `exp (-ch(a, b)) = exp (-b) * exp (-a)` for series `a`, `b` without constant term. -/
private theorem exp_neg_ch {a b : Ass K X} (ha : coeff [] a = 0) (hb : coeff [] b = 0) :
    GradedCompletion.exp (-ch a b) = GradedCompletion.exp (-b) * GradedCompletion.exp (-a) := by
  have h1 : GradedCompletion.exp (-ch a b) * (GradedCompletion.exp a * GradedCompletion.exp b) =
      1 := by
    rw [← exp_ch, exp_neg_mul_exp (coeff_nil_ch a b)]
  calc GradedCompletion.exp (-ch a b)
      = GradedCompletion.exp (-ch a b) * (GradedCompletion.exp a * (GradedCompletion.exp b *
          (GradedCompletion.exp (-b) * GradedCompletion.exp (-a)))) := by
        rw [exp_mul_exp_neg_mul hb, exp_mul_exp_neg ha, mul_one]
    _ = GradedCompletion.exp (-ch a b) * (GradedCompletion.exp a * GradedCompletion.exp b) *
          (GradedCompletion.exp (-b) * GradedCompletion.exp (-a)) := by
        simp only [mul_assoc]
    _ = GradedCompletion.exp (-b) * GradedCompletion.exp (-a) := by rw [h1, one_mul]

/-- A filtered algebra map sends a conjugate `e^{-h} f e^{h}` to the conjugate of the image of
`f` by the exponential of the image of `h`. -/
private theorem Ass.IsFilteredAlgHom.map_conj {T : Ass K X →ₗ[K] Ass K Y} (hT : IsFilteredAlgHom T)
    {h : Ass K X} (hh : coeff [] h = 0) (f : Ass K X) :
    T (GradedCompletion.exp (-h) * f * GradedCompletion.exp h) =
      GradedCompletion.exp (-T h) * T f * GradedCompletion.exp (T h) := by
  rw [hT.2.1, hT.2.1, hT.map_exp hh, hT.map_exp (by rw [map_neg, hh, neg_zero]), map_neg]

end Exp

/-! ### The automorphisms `R^s` on the generators -/

section

variable {n : ℕ}

/-- The derivation of `r^s` kills the sum of the new variables that `s` sends to the second
strand. -/
private theorem tupleDer_ins_r_strandSum (s : Fin n → Option (Fin 2)) :
    tupleDer (ins s (rTuple K)) (strandSum K s 1) = 0 := by
  rw [strandSum, map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [tupleDer_gen, ins_apply_of_eq_some _ (Finset.mem_filter.mp hi).2]
  simp [rTuple]

/-- The automorphism `R^s` fixes the variables of the strands that `s` does not send to the
first strand. -/
private theorem tanExp_ins_r_gen_of_ne {s : Fin n → Option (Fin 2)} {i : Fin n}
    (h : s i ≠ some 0) : tanExp (ins s (rTuple K)) (gen i) = gen i := by
  apply tanExp_apply_of_tupleDer_eq_zero
  have hi : ins s (rTuple K) i = 0 := by
    rcases hs : s i with _ | l
    · exact ins_apply_of_eq_none _ hs
    · rw [ins_apply_of_eq_some _ hs]
      have hl : l = 1 := by
        fin_cases l
        · exact absurd hs h
        · rfl
      rw [hl]
      exact map_zero _
  rw [tupleDer_gen, hi, mul_zero, zero_mul, sub_zero]

variable [CharZero K]

/-- The automorphism `R^s` sends the variable of a strand that `s` sends to the first strand to
its conjugate by the exponential of the sum of the variables that `s` sends to the second
strand. -/
private theorem tanExp_ins_r_gen_of_eq {s : Fin n → Option (Fin 2)} {i : Fin n}
    (h : s i = some 0) :
    tanExp (ins s (rTuple K)) (gen i) = GradedCompletion.exp (-strandSum K s 1) * gen i *
      GradedCompletion.exp (strandSum K s 1) := by
  have hi : ins s (rTuple K) i = strandSum K s 1 := by
    rw [ins_apply_of_eq_some _ h]
    exact subst_gen_of_coeff_nil (coeff_nil_strandSum s 1)
  refine tanExp_apply_eq_conj _ (coeff_nil_strandSum s 1) (tupleDer_ins_r_strandSum s) ?_
  rw [tupleDer_gen, hi]

end

/-! ### Propositions 8.2 and 8.3 -/

section

/-- The three variables have no constant term. -/
private theorem coeff_nil_gen (i : Fin 3) : coeff [] (gen i : Ass K (Fin 3)) = 0 := by
  simp [coeff_gen]

/-- The sum of the new variables of `r^{1,2}`. -/
private theorem strandSum_one_two :
    strandSum K (![some 0, some 1, none] : Fin 3 → Option (Fin 2)) 1 = gen 1 := by
  simp [strandSum, Finset.sum_filter, Fin.sum_univ_three]

/-- The sum of the new variables of `r^{1,3}`. -/
private theorem strandSum_one_three :
    strandSum K (![some 0, none, some 1] : Fin 3 → Option (Fin 2)) 1 = gen 2 := by
  simp [strandSum, Finset.sum_filter, Fin.sum_univ_three]

/-- The sum of the new variables of `r^{2,3}`. -/
private theorem strandSum_two_three :
    strandSum K (![none, some 0, some 1] : Fin 3 → Option (Fin 2)) 1 = gen 2 := by
  simp [strandSum, Finset.sum_filter, Fin.sum_univ_three]

variable [CharZero K]

/-- `R^{1,2}` sends `x` to `e^{-y} x e^{y}`. -/
private theorem tanExp_r_one_two_gen_zero :
    tanExp (ins ![some 0, some 1, none] (rTuple K)) (gen 0) =
      GradedCompletion.exp (-gen 1) * gen 0 * GradedCompletion.exp (gen 1) := by
  rw [tanExp_ins_r_gen_of_eq (s := ![some 0, some 1, none]) (i := 0) rfl, strandSum_one_two]

/-- `R^{1,3}` sends `x` to `e^{-z} x e^{z}`. -/
private theorem tanExp_r_one_three_gen_zero :
    tanExp (ins ![some 0, none, some 1] (rTuple K)) (gen 0) =
      GradedCompletion.exp (-gen 2) * gen 0 * GradedCompletion.exp (gen 2) := by
  rw [tanExp_ins_r_gen_of_eq (s := ![some 0, none, some 1]) (i := 0) rfl, strandSum_one_three]

/-- `R^{2,3}` sends `y` to `e^{-z} y e^{z}`. -/
private theorem tanExp_r_two_three_gen_one :
    tanExp (ins ![none, some 0, some 1] (rTuple K)) (gen 1) =
      GradedCompletion.exp (-gen 2) * gen 1 * GradedCompletion.exp (gen 2) := by
  rw [tanExp_ins_r_gen_of_eq (s := ![none, some 0, some 1]) (i := 1) rfl, strandSum_two_three]

/-- **Proposition 8.2 of Alekseev–Torossian**: `R^{1,2} R^{1,3} R^{2,3} = R^{2,3} R^{1,3} R^{1,2}`
for `R = exp r`, `r = (y, 0)`. -/
theorem tanExp_r_yangBaxter :
    tanExp (ins ![some 0, some 1, none] (rTuple K)) *
        tanExp (ins ![some 0, none, some 1] (rTuple K)) *
        tanExp (ins ![none, some 0, some 1] (rTuple K)) =
      tanExp (ins ![none, some 0, some 1] (rTuple K)) *
        tanExp (ins ![some 0, none, some 1] (rTuple K)) *
        tanExp (ins ![some 0, some 1, none] (rTuple K)) := by
  have h12 := isFilteredAlgHom_tanExp (ins ![some 0, some 1, none] (rTuple K))
  have h13 := isFilteredAlgHom_tanExp (ins ![some 0, none, some 1] (rTuple K))
  have h23 := isFilteredAlgHom_tanExp (ins ![none, some 0, some 1] (rTuple K))
  have a1 : tanExp (ins ![some 0, some 1, none] (rTuple K)) (gen 1) = gen 1 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have a2 : tanExp (ins ![some 0, some 1, none] (rTuple K)) (gen 2) = gen 2 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have b1 : tanExp (ins ![some 0, none, some 1] (rTuple K)) (gen 1) = gen 1 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have b2 : tanExp (ins ![some 0, none, some 1] (rTuple K)) (gen 2) = gen 2 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have c0 : tanExp (ins ![none, some 0, some 1] (rTuple K)) (gen 0) = gen 0 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have c2 : tanExp (ins ![none, some 0, some 1] (rTuple K)) (gen 2) = gen 2 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have e0 : tanExp (ins ![some 0, some 1, none] (rTuple K))
      (tanExp (ins ![some 0, none, some 1] (rTuple K))
        (tanExp (ins ![none, some 0, some 1] (rTuple K)) (gen 0))) =
      tanExp (ins ![none, some 0, some 1] (rTuple K))
        (tanExp (ins ![some 0, none, some 1] (rTuple K))
          (tanExp (ins ![some 0, some 1, none] (rTuple K)) (gen 0))) := by
    rw [c0, tanExp_r_one_two_gen_zero, tanExp_r_one_three_gen_zero,
      h12.map_conj (coeff_nil_gen 2), a2, tanExp_r_one_two_gen_zero,
      h13.map_conj (coeff_nil_gen 1), b1, tanExp_r_one_three_gen_zero,
      h23.map_conj (coeff_nil_gen 1), h23.map_conj (coeff_nil_gen 2), c2, c0,
      tanExp_r_two_three_gen_one, exp_conj (coeff_nil_gen 2) (coeff_nil_gen 1),
      exp_neg_conj (coeff_nil_gen 2) (coeff_nil_gen 1)]
    simp only [mul_assoc, exp_mul_exp_neg_mul (coeff_nil_gen 2)]
  have e1 : tanExp (ins ![some 0, some 1, none] (rTuple K))
      (tanExp (ins ![some 0, none, some 1] (rTuple K))
        (tanExp (ins ![none, some 0, some 1] (rTuple K)) (gen 1))) =
      tanExp (ins ![none, some 0, some 1] (rTuple K))
        (tanExp (ins ![some 0, none, some 1] (rTuple K))
          (tanExp (ins ![some 0, some 1, none] (rTuple K)) (gen 1))) := by
    rw [a1, b1, tanExp_r_two_three_gen_one, h13.map_conj (coeff_nil_gen 2), b1, b2,
      h12.map_conj (coeff_nil_gen 2), a1, a2]
  have e2 : tanExp (ins ![some 0, some 1, none] (rTuple K))
      (tanExp (ins ![some 0, none, some 1] (rTuple K))
        (tanExp (ins ![none, some 0, some 1] (rTuple K)) (gen 2))) =
      tanExp (ins ![none, some 0, some 1] (rTuple K))
        (tanExp (ins ![some 0, none, some 1] (rTuple K))
          (tanExp (ins ![some 0, some 1, none] (rTuple K)) (gen 2))) := by
    rw [c2, b2, a2, b2, c2]
  refine IsFilteredAlgHom.ext_gen ((h12.comp h13).comp h23) ((h23.comp h13).comp h12)
    fun k => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2

/-- **Proposition 8.3 of Alekseev–Torossian**, first part: `R^{12,3} = R^{1,3} R^{2,3}`. -/
theorem tanExp_r_coproduct_left :
    tanExp (ins ![some 0, some 0, some 1] (rTuple K)) =
      tanExp (ins ![some 0, none, some 1] (rTuple K)) *
        tanExp (ins ![none, some 0, some 1] (rTuple K)) := by
  have h13 := isFilteredAlgHom_tanExp (ins ![some 0, none, some 1] (rTuple K))
  have h23 := isFilteredAlgHom_tanExp (ins ![none, some 0, some 1] (rTuple K))
  have b1 : tanExp (ins ![some 0, none, some 1] (rTuple K)) (gen 1) = gen 1 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have b2 : tanExp (ins ![some 0, none, some 1] (rTuple K)) (gen 2) = gen 2 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have c0 : tanExp (ins ![none, some 0, some 1] (rTuple K)) (gen 0) = gen 0 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have c2 : tanExp (ins ![none, some 0, some 1] (rTuple K)) (gen 2) = gen 2 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have hs : strandSum K (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) 1 = gen 2 := by
    simp [strandSum, Finset.sum_filter, Fin.sum_univ_three]
  have e0 : tanExp (ins ![some 0, some 0, some 1] (rTuple K)) (gen 0) =
      tanExp (ins ![some 0, none, some 1] (rTuple K))
        (tanExp (ins ![none, some 0, some 1] (rTuple K)) (gen 0)) := by
    rw [c0, tanExp_r_one_three_gen_zero,
      tanExp_ins_r_gen_of_eq (s := ![some 0, some 0, some 1]) (i := 0) rfl, hs]
  have e1 : tanExp (ins ![some 0, some 0, some 1] (rTuple K)) (gen 1) =
      tanExp (ins ![some 0, none, some 1] (rTuple K))
        (tanExp (ins ![none, some 0, some 1] (rTuple K)) (gen 1)) := by
    rw [tanExp_r_two_three_gen_one, h13.map_conj (coeff_nil_gen 2), b1, b2,
      tanExp_ins_r_gen_of_eq (s := ![some 0, some 0, some 1]) (i := 1) rfl, hs]
  have e2 : tanExp (ins ![some 0, some 0, some 1] (rTuple K)) (gen 2) =
      tanExp (ins ![some 0, none, some 1] (rTuple K))
        (tanExp (ins ![none, some 0, some 1] (rTuple K)) (gen 2)) := by
    rw [c2, b2]
    exact tanExp_ins_r_gen_of_ne (by decide)
  refine IsFilteredAlgHom.ext_gen (isFilteredAlgHom_tanExp _) (h13.comp h23) fun k => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2

/-- Conjugation of `R^{1,23}` by an automorphism `F^s` that lives on the strands `2` and `3`:
if `F = exp u` sends `x + y` to `ch(x, y)` and `s` sends the strands `2`, `3` bijectively to
the two strands of `u`, then `F^s R^{1,23} (F^s)⁻¹` is the filtered algebra map that fixes `y`
and `z` and conjugates `x` by the exponential of `ch` of the two variables of `s`. -/
private theorem tanExp_conj_r_eq {u : Fin 2 → Ass K (Fin 2)}
    (h : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) {s : Fin 3 → Option (Fin 2)}
    (hs0 : s 0 = none) {a b : Fin 2} (h1 : strandSum K s a = gen 1)
    (h2 : strandSum K s b = gen 2) (hs : strandSum K s 0 + strandSum K s 1 = gen 1 + gen 2)
    {T : Module.End K (Ass K (Fin 3))} (hT : IsFilteredAlgHom T)
    (T0 : T (gen 0) = GradedCompletion.exp (-ch (strandSum K s 0) (strandSum K s 1)) * gen 0 *
      GradedCompletion.exp (ch (strandSum K s 0) (strandSum K s 1)))
    (T1 : T (gen 1) = gen 1) (T2 : T (gen 2) = gen 2) :
    tanExp (ins s u) * tanExp (ins ![some 0, some 1, some 1] (rTuple K)) * tanExp (-ins s u) =
      T := by
  have hF := isFilteredAlgHom_tanExp (ins s u)
  have hF' := isFilteredAlgHom_tanExp (-ins s u)
  have hR := isFilteredAlgHom_tanExp (ins ![some 0, some 1, some 1] (rTuple K))
  have hP := isFilteredAlgHom_subst (strandSum K s)
  have hPg : ∀ l, subst (strandSum K s) (gen l) = strandSum K s l := fun l =>
    subst_gen_of_coeff_nil (coeff_nil_strandSum s l)
  -- `F^s` and its inverse fix `x`
  have hF0 : tanExp (ins s u) (gen 0) = gen 0 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    rw [tupleDer_gen, ins_apply_of_eq_none _ hs0, mul_zero, zero_mul, sub_zero]
  have hF'0 : tanExp (-ins s u) (gen 0) = gen 0 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    rw [tupleDer_gen, Pi.neg_apply, ins_apply_of_eq_none _ hs0, neg_zero, mul_zero, zero_mul,
      sub_zero]
  -- `R^{1,23}` conjugates `x` and fixes the series in the variables of `s`
  have hsr : strandSum K (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) 1 =
      gen 1 + gen 2 := by
    simp [strandSum, Finset.sum_filter, Fin.sum_univ_three]
  have hR0 := tanExp_ins_r_gen_of_eq (K := K) (s := ![some 0, some 1, some 1]) (i := 0) rfl
  rw [hsr] at hR0
  have hne : ∀ i : Fin 3, i ≠ 0 →
      (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) i ≠ some 0 := by decide
  have hRP : tanExp (ins ![some 0, some 1, some 1] (rTuple K)) ∘ₗ subst (strandSum K s) =
      subst (strandSum K s) := by
    refine IsFilteredAlgHom.ext_gen (hR.comp hP) hP fun l => ?_
    rw [LinearMap.comp_apply, hPg, strandSum, map_sum]
    refine Finset.sum_congr rfl fun i hi => tanExp_ins_r_gen_of_ne (hne i ?_)
    rintro rfl
    have hi' := (Finset.mem_filter.mp hi).2
    rw [hs0] at hi'
    exact absurd hi' (by simp)
  -- `F^s` sends `y + z` to `ch` of the two variables of `s`
  have hFs : tanExp (ins s u) (gen 1 + gen 2) = ch (strandSum K s 0) (strandSum K s 1) := by
    rw [← hs, ← hPg 0, ← hPg 1, ← map_add, tanExp_ins_subst, h,
      hP.map_ch (by simp [coeff_gen]) (by simp [coeff_gen])]
  -- the inverse of `F^s` sends `y` and `z` to series in the variables of `s`
  have hF'P : ∀ l, tanExp (-ins s u) (strandSum K s l) =
      subst (strandSum K s) (tanExp (-u) (gen l)) := fun l => by
    rw [← ins_neg, ← hPg l, tanExp_ins_subst]
  have hfix : ∀ l, tanExp (ins s u) (tanExp (ins ![some 0, some 1, some 1] (rTuple K))
      (tanExp (-ins s u) (strandSum K s l))) = strandSum K s l := fun l => by
    rw [hF'P, ← LinearMap.comp_apply (tanExp (ins ![some 0, some 1, some 1] (rTuple K))), hRP,
      ← hF'P]
    exact LinearMap.congr_fun (tanExp_mul_tanExp_neg (ins s u)) _
  refine IsFilteredAlgHom.ext_gen ((hF.comp hR).comp hF') hT fun k => ?_
  fin_cases k
  · refine Eq.trans ?_ T0.symm
    change tanExp (ins s u) (tanExp (ins ![some 0, some 1, some 1] (rTuple K))
      (tanExp (-ins s u) (gen 0))) = _
    rw [hF'0, hR0, hF.map_conj (by simp [coeff_gen]), hF0, hFs]
  · refine Eq.trans ?_ T1.symm
    have := hfix a
    rwa [h1] at this
  · refine Eq.trans ?_ T2.symm
    have := hfix b
    rwa [h2] at this

/-- **Proposition 8.3 of Alekseev–Torossian**, second part, with the strands `2` and `3`
exchanged: if `F = exp u` satisfies `F (x + y) = ch(x, y)`, then
`F^{3,2} R^{1,23} (F^{3,2})⁻¹ = R^{1,3} R^{1,2}`. -/
theorem tanExp_conj_r_coproduct_right' {u : Fin 2 → Ass K (Fin 2)}
    (h : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    tanExp (ins ![none, some 1, some 0] u) * tanExp (ins ![some 0, some 1, some 1] (rTuple K)) *
        tanExp (-ins ![none, some 1, some 0] u) =
      tanExp (ins ![some 0, none, some 1] (rTuple K)) *
        tanExp (ins ![some 0, some 1, none] (rTuple K)) := by
  have h12 := isFilteredAlgHom_tanExp (ins ![some 0, some 1, none] (rTuple K))
  have h13 := isFilteredAlgHom_tanExp (ins ![some 0, none, some 1] (rTuple K))
  have a1 : tanExp (ins ![some 0, some 1, none] (rTuple K)) (gen 1) = gen 1 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have a2 : tanExp (ins ![some 0, some 1, none] (rTuple K)) (gen 2) = gen 2 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have b1 : tanExp (ins ![some 0, none, some 1] (rTuple K)) (gen 1) = gen 1 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have b2 : tanExp (ins ![some 0, none, some 1] (rTuple K)) (gen 2) = gen 2 :=
    tanExp_ins_r_gen_of_ne (by decide)
  have s0 : strandSum K (![none, some 1, some 0] : Fin 3 → Option (Fin 2)) 0 = gen 2 := by
    simp [strandSum, Finset.sum_filter, Fin.sum_univ_three]
  have s1 : strandSum K (![none, some 1, some 0] : Fin 3 → Option (Fin 2)) 1 = gen 1 := by
    simp [strandSum, Finset.sum_filter, Fin.sum_univ_three]
  refine tanExp_conj_r_eq h rfl s1 s0 (by rw [s0, s1, add_comm]) (h13.comp h12) ?_ ?_ ?_
  · rw [s0, s1, exp_ch, exp_neg_ch (coeff_nil_gen 2) (coeff_nil_gen 1)]
    change tanExp (ins ![some 0, none, some 1] (rTuple K))
      (tanExp (ins ![some 0, some 1, none] (rTuple K)) (gen 0)) = _
    rw [tanExp_r_one_two_gen_zero, h13.map_conj (coeff_nil_gen 1), b1,
      tanExp_r_one_three_gen_zero]
    simp only [mul_assoc]
  · change tanExp (ins ![some 0, none, some 1] (rTuple K))
      (tanExp (ins ![some 0, some 1, none] (rTuple K)) (gen 1)) = _
    rw [a1, b1]
  · change tanExp (ins ![some 0, none, some 1] (rTuple K))
      (tanExp (ins ![some 0, some 1, none] (rTuple K)) (gen 2)) = _
    rw [a2, b2]

end

end KV

