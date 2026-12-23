import Canon.Lemmas.KashiwaraVergne.DufloDegreeTwo
import Canon.Lemmas.KashiwaraVergne.PentagonEquation

/-!
# The order of the factors in the associator equation: the sum of the generators

Let `F` be a tangential automorphism in two variables with `F (x + y) = log (e^x e^y)`. The right
side `(F^{3(12)})⁻¹ (F^{21})⁻¹ F^{32} F^{(23)1}` of the associator equation of Bar-Natan and Dancso
is a product of automorphisms of the free Lie algebra on `x₁`, `x₂`, `x₃`. If the right factor acts
first, this product fixes `x₁ + x₂ + x₃`; if the left factor acts first, it moves `x₁ + x₂ + x₃`.

## Main results

* `FurtherNotions.associator_rightFirst_apply_sum`: with the right factor first the product fixes
  `x₁ + x₂ + x₃`.
* `FurtherNotions.associator_leftFirst_apply_sum_ne`: with the left factor first it does not.
-/

open GradedCompletion FreeAlgebra
open KV KV.Ass

namespace FurtherNotions

variable {K : Type*} [Field K]

/-! ### Terms of low degree -/

/-- The coefficient of a word of two letters in the image of a series under a tangential
derivation. -/
theorem coeff_pair_tupleDer {n : ℕ} {a : Fin n → Ass K (Fin n)} (ha : ∀ k, coeff [] (a k) = 0)
    (f : Ass K (Fin n)) (i j : Fin n) :
    coeff [i, j] (tupleDer a f) =
      coeff [i] f * coeff [j] (a i) - coeff [j] f * coeff [i] (a j) := by
  rw [coeff_tupleDer_of_length_lt_three a ha f (by simp)]
  simp [tupleDer_gen, coeff_gen_mul, coeff_mul_gen, mul_sub, Finset.sum_sub_distrib]

/-- The coefficient of a word of three letters in the image of `x₁ + x₂ + x₃` under a tangential
derivation. -/
theorem coeff_triple_tupleDer_sum (a : Fin 3 → Ass K (Fin 3)) (p q r : Fin 3) :
    coeff [p, q, r] (tupleDer a (gen 0 + gen 1 + gen 2)) =
      coeff [q, r] (a p) - coeff [p, q] (a r) := by
  have h : (gen 0 + gen 1 + gen 2 : Ass K (Fin 3)) = ∑ k, gen k := by rw [Fin.sum_univ_three]
  rw [h, map_sum, map_sum]
  simp [tupleDer_gen, coeff_gen_mul, coeff_mul_gen, Finset.sum_sub_distrib]

/-- The coefficient of a word of three letters in the image of `x₁ + x₂ + x₃` under the commutator
of two tangential derivations, in terms of the terms of degree one of the two tuples. -/
theorem coeff_triple_commutator {a b : Fin 3 → Ass K (Fin 3)} (ha : ∀ k, coeff [] (a k) = 0)
    (hb : ∀ k, coeff [] (b k) = 0) (p q r : Fin 3) :
    coeff [p, q, r]
        ((tupleDer a * tupleDer b - tupleDer b * tupleDer a) (gen 0 + gen 1 + gen 2)) =
      coeff [q] (b p) * coeff [r] (a q) - coeff [r] (b p) * coeff [q] (a r) -
          (coeff [q] (a p) * coeff [r] (b q) - coeff [r] (a p) * coeff [q] (b r)) +
        (coeff [q] (a p) * coeff [r] (b p) - coeff [q] (b p) * coeff [r] (a p)) -
      (coeff [p] (b r) * coeff [q] (a p) - coeff [q] (b r) * coeff [p] (a q) -
          (coeff [p] (a r) * coeff [q] (b p) - coeff [q] (a r) * coeff [p] (b q)) +
        (coeff [p] (a r) * coeff [q] (b r) - coeff [p] (b r) * coeff [q] (a r))) := by
  rw [tupleDer_mul_sub_mul, coeff_triple_tupleDer_sum]
  simp only [map_add, map_sub, coeff_pair_tupleDer ha, coeff_pair_tupleDer hb]
  simp [coeff_mul, Finset.sum_range_succ, ha, hb]

/-- The terms of degree one of `ins s a`. -/
theorem coeff_single_ins (s : Fin 3 → Option (Fin 2)) (a : Fin 2 → Ass K (Fin 2)) (i l : Fin 3) :
    coeff [l] (ins s a i) = (s i).elim 0 fun j => (s l).elim 0 fun m => coeff [m] (a j) := by
  rcases hi : s i with _ | j
  · rw [ins_apply_of_eq_none a hi]
    simp
  · rw [ins_apply_of_eq_some a hi, coeff_subst_strandSum]
    rcases hl : s l with _ | m <;> simp [hl]

/-- The terms of degree at most three in which a product of four exponentials differs from the
product in the opposite order, on a series without constant term, come from the commutators. -/
theorem coeff_tanExp_mul_sub_reverse {n : ℕ} (a b c d : Fin n → Ass K (Fin n)) {f : Ass K (Fin n)}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) 1) {w : List (Fin n)} (hw : w.length < 4) :
    coeff w ((tanExp d * tanExp c * tanExp b * tanExp a) f) -
        coeff w ((tanExp a * tanExp b * tanExp c * tanExp d) f) =
      coeff w ((tupleDer b * tupleDer a - tupleDer a * tupleDer b) f) +
        coeff w ((tupleDer c * tupleDer a - tupleDer a * tupleDer c) f) +
        coeff w ((tupleDer d * tupleDer a - tupleDer a * tupleDer d) f) +
        coeff w ((tupleDer c * tupleDer b - tupleDer b * tupleDer c) f) +
        coeff w ((tupleDer d * tupleDer b - tupleDer b * tupleDer d) f) +
        coeff w ((tupleDer d * tupleDer c - tupleDer c * tupleDer d) f) := by
  have h1 := mem_degreeGE_iff_coeff.mp (((((hasExpansion_tanExp d).mul (hasExpansion_tanExp c)).mul
    (hasExpansion_tanExp b)).mul (hasExpansion_tanExp a)).2.2 1 f hf) w (by omega)
  have h2 := mem_degreeGE_iff_coeff.mp (((((hasExpansion_tanExp a).mul (hasExpansion_tanExp b)).mul
    (hasExpansion_tanExp c)).mul (hasExpansion_tanExp d)).2.2 1 f hf) w (by omega)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, add_mul, map_add, map_sub] at h1 h2 ⊢
  linear_combination h1 - h2

variable [CharZero K]

/-! ### The two orders on `x₁ + x₂ + x₃` -/

/-- If `F (x + y) = log (e^x e^y)`, the product on the right side of the associator equation, with
the right factor acting first, fixes `x₁ + x₂ + x₃`. -/
theorem associator_rightFirst_apply_sum {u : Fin 2 → Ass K (Fin 2)}
    (hF : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    (tanExp (-ins ![some 1, some 1, some 0] u) * tanExp (-ins ![some 1, some 0, none] u) *
        tanExp (ins ![none, some 1, some 0] u) * tanExp (ins ![some 1, some 0, some 0] u))
      (gen 0 + gen 1 + gen 2) = gen 0 + gen 1 + gen 2 := by
  have hg2 : ∀ j : Fin 2, coeff [] (gen j : Ass K (Fin 2)) = 0 := fun j => by simp [coeff_gen]
  have hg3 : ∀ j : Fin 3, coeff [] (gen j : Ass K (Fin 3)) = 0 := fun j => by simp [coeff_gen]
  -- the value of `F^s` on the image of `x + y`
  have key : ∀ (s : Fin 3 → Option (Fin 2)) (p q : Ass K (Fin 3)), strandSum K s = ![p, q] →
      tanExp (ins s u) (p + q) = ch p q := by
    intro s p q hs
    have h := tanExp_ins_subst s u (gen 0 + gen 1)
    rw [hF, (isFilteredAlgHom_subst _).map_ch (hg2 0) (hg2 1), map_add,
      subst_gen_of_coeff_nil (coeff_nil_strandSum s 0),
      subst_gen_of_coeff_nil (coeff_nil_strandSum s 1), hs] at h
    exact h
  have k1 := key ![some 1, some 1, some 0] (gen 2) (gen 0 + gen 1) (by
    funext l; fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ])
  have k2 := key ![some 1, some 0, none] (gen 1) (gen 0) (by
    funext l; fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ])
  have k3 := key ![none, some 1, some 0] (gen 2) (gen 1) (by
    funext l; fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ])
  have k4 := key ![some 1, some 0, some 0] (gen 1 + gen 2) (gen 0) (by
    funext l; fin_cases l <;> simp [strandSum, Finset.sum_filter, Fin.sum_univ_succ])
  have h30 : tanExp (ins ![none, some 1, some 0] u) (gen 0 : Ass K (Fin 3)) = gen 0 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    rw [tupleDer_gen, ins_apply_of_eq_none u (by rfl), mul_zero, zero_mul, sub_zero]
  have h22 : tanExp (-ins ![some 1, some 0, none] u) (gen 2 : Ass K (Fin 3)) = gen 2 := by
    apply tanExp_apply_of_tupleDer_eq_zero
    rw [tupleDer_gen, Pi.neg_apply, ins_apply_of_eq_none u (by rfl), neg_zero, mul_zero, zero_mul,
      sub_zero]
  have e4 : tanExp (ins ![some 1, some 0, some 0] u) (gen 0 + gen 1 + gen 2) =
      ch (gen 1 + gen 2) (gen 0) := by
    rw [← k4]
    congr 1
    abel
  have e3 : tanExp (ins ![none, some 1, some 0] u) (ch (gen 1 + gen 2) (gen 0)) =
      ch (gen 2) (ch (gen 1) (gen 0)) := by
    rw [(isFilteredAlgHom_tanExp _).map_ch (by simp [coeff_gen]) (hg3 0), h30, add_comm (gen 1), k3,
      ch_assoc]
  have e2 : tanExp (-ins ![some 1, some 0, none] u) (ch (gen 2) (ch (gen 1) (gen 0))) =
      ch (gen 2) (gen 0 + gen 1) := by
    rw [(isFilteredAlgHom_tanExp _).map_ch (hg3 2) (coeff_nil_ch _ _), h22, ← k2,
      ← Module.End.mul_apply, tanExp_neg_mul_tanExp, Module.End.one_apply, add_comm (gen 1)]
  have e1 : tanExp (-ins ![some 1, some 1, some 0] u) (ch (gen 2) (gen 0 + gen 1)) =
      gen 0 + gen 1 + gen 2 := by
    rw [← k1, ← Module.End.mul_apply, tanExp_neg_mul_tanExp, Module.End.one_apply,
      add_comm (gen 2)]
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, e4, e3, e2, e1]

/-- **With the left factor acting first**, the product on the right side of the associator equation
moves `x₁ + x₂ + x₃`, for every `F` with `F (x + y) = log (e^x e^y)`. The coefficients of `x₁ x₂ x₃`
and `x₁ x₃ x₂` in the image, the second taken twice, add up to `1 / 4`. -/
theorem associator_leftFirst_apply_sum_ne {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2)
    (hF : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    (tanExp (ins ![some 1, some 0, some 0] u) * tanExp (ins ![none, some 1, some 0] u) *
        tanExp (-ins ![some 1, some 0, none] u) * tanExp (-ins ![some 1, some 1, some 0] u))
      (gen 0 + gen 1 + gen 2) ≠ gen 0 + gen 1 + gen 2 := by
  intro h
  have h0 : ∀ (s : Fin 3 → Option (Fin 2)) k, coeff [] (ins s u k) = 0 := fun s k =>
    coeff_nil_of_mem_lie (mem_tder_iff.mp (ins_mem_tder s hu) k).1
  have h0' : ∀ (s : Fin 3 → Option (Fin 2)) k, coeff [] ((-ins s u) k) = 0 := fun s k => by
    rw [Pi.neg_apply, map_neg, h0, neg_zero]
  have hs : (gen 0 + gen 1 + gen 2 : Ass K (Fin 3)) ∈ degreeGE (gradedPart K (Fin 3)) 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ (gen_mem_degreeGE_one 0) (gen_mem_degreeGE_one 1))
      (gen_mem_degreeGE_one 2)
  have key : ∀ w : List (Fin 3), w.length < 4 → _ := fun w hw =>
    coeff_tanExp_mul_sub_reverse (-ins ![some 1, some 1, some 0] u)
      (-ins ![some 1, some 0, none] u) (ins ![none, some 1, some 0] u)
      (ins ![some 1, some 0, some 0] u) hs hw
  have k1 := key [0, 1, 2] (by simp)
  have k2 := key [0, 2, 1] (by simp)
  rw [h, associator_rightFirst_apply_sum hF, sub_self, coeff_triple_commutator (h0' _) (h0' _),
    coeff_triple_commutator (h0 _) (h0' _), coeff_triple_commutator (h0 _) (h0' _),
    coeff_triple_commutator (h0 _) (h0' _), coeff_triple_commutator (h0 _) (h0' _),
    coeff_triple_commutator (h0 _) (h0 _)] at k1 k2
  simp [coeff_single_ins, (mem_tder_iff.mp hu 0).2, (mem_tder_iff.mp hu 1).2] at k1 k2
  have h4 : (1 / 4 : K) = 0 := by
    linear_combination -k1 - 2 * k2 - (coeff [1] (u 0) - coeff [0] (u 1) + 1 / 2) *
      coeff_sub_coeff_of_tanExp_add_eq_ch hF
  norm_num at h4

end FurtherNotions
