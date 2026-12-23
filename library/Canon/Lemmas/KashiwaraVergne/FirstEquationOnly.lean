/-
An automorphism that satisfies the first Kashiwara–Vergne equation but not the second.
-/
import Canon.Lemmas.KashiwaraVergne.AlekseevTorossian
import Canon.Lemmas.KashiwaraVergne.SolutionExists
import Canon.Lemmas.KashiwaraVergne.TorsorStep

/-!
# The second Kashiwara–Vergne equation does not follow from the first

A tangential derivation `g` of degree five kills `x + y` and has a divergence that is no
`tr (h(x) + h(y) - h(x + y))`.  So the product of a solution with `exp g` still sends `x + y` to
`ch(x, y)`, while the Jacobian of its inverse has no Duflo function.

## Main results

* `KV.exists_tder_kill_div_ne`: the derivation.
* `KV.exists_first_equation_not_duflo`: the automorphism.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

/-- The tuple `([[x, y], P] - [y, [x, P]], [x, [x, P]])` for `P = [x, [x, y]]`. -/
private noncomputable def quinticTuple : Fin 2 → Ass K (Fin 2) :=
  let x : Ass K (Fin 2) := gen 0
  let y : Ass K (Fin 2) := gen 1
  let q := x * y - y * x
  let P := x * q - q * x
  ![q * P - P * q - (y * (x * P - P * x) - (x * P - P * x) * y),
    x * (x * P - P * x) - (x * P - P * x) * x]

private theorem tupleDer_quinticTuple :
    tupleDer (quinticTuple : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = 0 := by
  rw [map_add, tupleDer_gen, tupleDer_gen]
  simp only [quinticTuple, Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub, sub_mul, mul_assoc]
  abel

private theorem quinticTuple_mem_degreeGE (k : Fin 2) :
    (quinticTuple : Fin 2 → Ass K (Fin 2)) k ∈ degreeGE (gradedPart K (Fin 2)) 5 := by
  have hm : ∀ (m n : ℕ) (a b : Ass K (Fin 2)), a ∈ degreeGE (gradedPart K (Fin 2)) m →
      b ∈ degreeGE (gradedPart K (Fin 2)) n →
      a * b - b * a ∈ degreeGE (gradedPart K (Fin 2)) (m + n) := fun m n a b ha hb =>
    sub_mem (Ass.mul_mem_degreeGE ha hb) (Nat.add_comm n m ▸ Ass.mul_mem_degreeGE hb ha)
  have hq := hm 1 1 _ _ (gen_mem_degreeGE_one (K := K) (0 : Fin 2)) (gen_mem_degreeGE_one 1)
  have hP := hm 1 2 _ _ (gen_mem_degreeGE_one (K := K) (0 : Fin 2)) hq
  have hxP := hm 1 3 _ _ (gen_mem_degreeGE_one (K := K) (0 : Fin 2)) hP
  fin_cases k
  · exact sub_mem (hm 2 3 _ _ hq hP) (hm 1 4 _ _ (gen_mem_degreeGE_one 1) hxP)
  · exact hm 1 4 _ _ (gen_mem_degreeGE_one 0) hxP

private theorem quinticTuple_mem_tder : (quinticTuple : Fin 2 → Ass K (Fin 2)) ∈ tder K 2 := by
  have hq := mul_sub_mul_mem_lie (gen_mem_lie (K := K) (0 : Fin 2)) (gen_mem_lie 1)
  have hP := mul_sub_mul_mem_lie (gen_mem_lie (K := K) (0 : Fin 2)) hq
  have hxP := mul_sub_mul_mem_lie (gen_mem_lie (K := K) (0 : Fin 2)) hP
  refine mem_tder_iff.mpr fun k => ?_
  fin_cases k
  · exact ⟨sub_mem (mul_sub_mul_mem_lie hq hP) (mul_sub_mul_mem_lie (gen_mem_lie 1) hxP),
      mem_degreeGE_iff_coeff.mp (quinticTuple_mem_degreeGE _) [_] (by norm_num)⟩
  · exact ⟨mul_sub_mul_mem_lie (gen_mem_lie 0) hxP,
      mem_degreeGE_iff_coeff.mp (quinticTuple_mem_degreeGE _) [_] (by norm_num)⟩

/-- The difference of the cyclic sums of the coefficients at `x x x x y` and at `x x x y y`. -/
private noncomputable def rotGap : Ass K (Fin 2) →ₗ[K] K :=
  ∑ i ∈ Finset.range 5,
    (coeff (List.rotate [0, 0, 0, 0, 1] i) - coeff (List.rotate [0, 0, 0, 1, 1] i))

private theorem rotGap_divRep :
    rotGap (divRep (quinticTuple : Fin 2 → Ass K (Fin 2))) = -2 := by
  simp only [rotGap, divRep_apply, Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.zero_apply, quinticTuple,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_sub, sub_mul, mul_assoc]
  simp [coeff_gen_mul, coeff_partialDeriv, coeff_gen, List.rotate]
  norm_num

private theorem coeff_add_gen_pow : ∀ (k : ℕ) (w : List (Fin 2)),
    coeff w ((gen 0 + gen 1 : Ass K (Fin 2)) ^ k) = if w.length = k then 1 else 0
  | 0, w => by rw [pow_zero, coeff_one]; simp
  | k + 1, [] => by simp [pow_succ', add_mul, coeff_gen_mul]
  | k + 1, a :: w => by
    rw [pow_succ', add_mul, map_add, coeff_gen_mul, coeff_gen_mul]
    fin_cases a <;> simp [coeff_add_gen_pow k w]

variable [CharZero K]

private theorem rotGap_eq_zero_of_mk_eq_zero {f : Ass K (Fin 2)} (h : tr.mk f = 0) :
    rotGap f = 0 := by
  have e := tr.mk_eq_zero_iff_sum_coeff_rotate.mp h
  simpa [rotGap, Finset.sum_sub_distrib] using
    show (∑ i ∈ Finset.range 5, coeff (List.rotate [0, 0, 0, 0, 1] i) f) -
      (∑ i ∈ Finset.range 5, coeff (List.rotate [0, 0, 0, 1, 1] i) f) = 0 by
      simpa using congrArg₂ (· - ·) (e [0, 0, 0, 0, 1] (by simp)) (e [0, 0, 0, 1, 1] (by simp))

omit [CharZero K] in
private theorem rotGap_duflo (h : PowerSeries K) :
    rotGap (evalSeries h (gen 0) + evalSeries h (gen 1) - evalSeries h (gen 0 + gen 1)) = 0 := by
  have hw : ∀ (w : List (Fin 2)) (i : Fin 2) (k : ℕ), (0 : Fin 2) ∈ w → (1 : Fin 2) ∈ w →
      coeff w ((gen i : Ass K (Fin 2)) ^ k) = 0 := fun w i k h0 h1 => by
    rw [coeff_gen_pow, if_neg]
    rintro rfl
    exact absurd ((List.eq_of_mem_replicate h0).trans (List.eq_of_mem_replicate h1).symm)
      (by decide)
  have hD : ∀ w : List (Fin 2), w.length = 5 → (0 : Fin 2) ∈ w → (1 : Fin 2) ∈ w →
      coeff w (evalSeries h (gen 0) + evalSeries h (gen 1) - evalSeries h (gen 0 + gen 1)) =
        -PowerSeries.coeff 5 h := fun w hl h0 h1 => by
    simp [Ass.coeff_evalSeries, hw w _ _ h0 h1, coeff_add_gen_pow, hl]
  simp only [rotGap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.sub_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hD _ (by simp) (List.mem_rotate.mpr (by simp)) (List.mem_rotate.mpr (by simp)),
    hD _ (by simp) (List.mem_rotate.mpr (by simp)) (List.mem_rotate.mpr (by simp)), sub_self]

private theorem rotGap_jacRep :
    rotGap (jacRep (quinticTuple : Fin 2 → Ass K (Fin 2))) = -2 := by
  rw [← rotGap_divRep (K := K)]
  set d := divRep (quinticTuple : Fin 2 → Ass K (Fin 2)) with hd
  have hd1 : d ∈ degreeGE (gradedPart K (Fin 2)) 1 := mem_degreeGE_iff_coeff.mpr fun w hw => by
    rw [List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hw), hd, divRep_apply]
    simp [coeff_gen_mul]
  have key : ∀ w : List (Fin 2), w.length = 5 → coeff w (jacRep quinticTuple) = coeff w d := by
    intro w hw
    rw [jacRep, coeff_sum, Finset.sum_eq_single 0]
    · simp [hd]
    · intro m _ hm
      rw [map_smul, mem_degreeGE_iff_coeff.mp
        (tupleDer_pow_mem_degreeGE_mul _ quinticTuple_mem_degreeGE m hd1) w (by omega), smul_zero]
    · simp
  simp only [rotGap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [key _ (by simp), key _ (by simp)]

variable (K) in
/-- **A tangential derivation that kills `x + y` and whose Jacobian is no
`tr (h(x) + h(y) - h(x + y))`.** -/
theorem exists_tder_kill_div_ne :
    ∃ g ∈ tder K 2, tupleDer g (gen 0 + gen 1) = 0 ∧ ∀ h : PowerSeries K,
      jac g ≠ tr.mk (evalSeries h (gen 0) + evalSeries h (gen 1) -
        evalSeries h (gen 0 + gen 1)) := by
  refine ⟨quinticTuple, quinticTuple_mem_tder, tupleDer_quinticTuple, fun h e => ?_⟩
  rw [jac_eq_mk_jacRep, ← sub_eq_zero, ← map_sub] at e
  have := rotGap_eq_zero_of_mk_eq_zero e
  rw [map_sub, rotGap_jacRep, rotGap_duflo] at this
  norm_num at this

variable (K) in
/-- **The second equation does not follow from the first**: some tangential automorphism sends
`x + y` to `ch(x, y)` while the Jacobian of its inverse is no `tr (h(x) + h(y) - h(x + y))`. -/
theorem exists_first_equation_not_duflo :
    ∃ u ∈ tder K 2, tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1) ∧ ∀ h : PowerSeries K,
      jac (-u) ≠ tr.mk (evalSeries h (gen 0) + evalSeries h (gen 1) -
        evalSeries h (gen 0 + gen 1)) := by
  obtain ⟨⟨w, hw⟩, ⟨h1, a, -, ha⟩, -⟩ := exists_isSolution_tau K
  obtain ⟨g, hg, hsp, hne⟩ := exists_tder_kill_div_ne K
  have hb : bch w g ∈ tder K 2 := bch_mem_tder hw hg
  have hE : tanExp (bch w g) = tanExp w * tanExp g :=
    tanExp_bch (tder_le_tupleDegGE_one 2 hw) (tder_le_tupleDegGE_one 2 hg)
  have h1' : tanExp (bch w g) (gen 0 + gen 1) = ch (gen 0) (gen 1) := by
    rw [hE, Module.End.mul_apply, tanExp_apply_of_tupleDer_eq_zero g hsp]
    exact h1
  refine ⟨_, hb, h1', fun h e => ?_⟩
  -- the class of `p(x) + p(y) - p(f)` under a tangential automorphism
  have hmap : ∀ {v : Fin 2 → Ass K (Fin 2)}, v ∈ tder K 2 → ∀ (p : PowerSeries K)
      {f f' : Ass K (Fin 2)}, coeff [] f = 0 → tanExp v f = f' →
      tr.map (tanExp v) (tr.mk (evalSeries p (gen 0) + evalSeries p (gen 1) - evalSeries p f)) =
        tr.mk (evalSeries p (gen 0) + evalSeries p (gen 1) - evalSeries p f') := by
    intro v hv p f f' hf hff
    rw [tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp v), map_sub, map_add, map_sub,
      map_add, tr.mk_tanExp_evalSeries_gen hv, tr.mk_tanExp_evalSeries_gen hv,
      map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_tanExp v) p hf, hff, map_sub, map_add]
  have hxy : coeff [] (gen 0 + gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  rw [jac_neg_of_mem_tder hb, neg_eq_iff_eq_neg] at e
  -- carried back by `exp u`
  have e' := congrArg (tr.map (tanExp (bch w g))) e
  have hback : ∀ v : Fin 2 → Ass K (Fin 2), ∀ q : Ass K (Fin 2),
      tr.map (tanExp v) (tr.map (tanExp (-v)) (tr.mk q)) = tr.mk q := fun v q => by
    rw [tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp (-v)),
      tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp v), ← Module.End.mul_apply,
      tanExp_mul_tanExp_neg, Module.End.one_apply]
  rw [map_neg, hmap hb h hxy h1', jac_eq_mk_jacRep, hback, ← jac_eq_mk_jacRep,
    jac_of_tanExp_eq_mul hw hg hb hE, ha] at e'
  -- carried to `x + y` by `exp (-w)`
  have hw' : tanExp (-w) (ch (gen 0) (gen 1)) = gen 0 + gen 1 := by
    rw [← h1, ← Module.End.mul_apply, tanExp_neg_mul_tanExp, Module.End.one_apply]
  have e'' := congrArg (tr.map (tanExp (-w))) e'
  have hback' : tr.map (tanExp (-w)) (tr.map (tanExp w) (jac g)) = jac g := by
    have h := hback (-w) (jacRep g)
    rwa [neg_neg, ← jac_eq_mk_jacRep] at h
  rw [map_add, map_neg, hback', hmap ((tder K 2).neg_mem hw) h (coeff_nil_ch _ _) hw',
    hmap ((tder K 2).neg_mem hw) a (coeff_nil_ch _ _) hw'] at e''
  refine hne (-(h + a)) ?_
  rw [eq_sub_of_add_eq' e'', ← map_neg, ← map_sub]
  simp only [KV.evalSeries_neg, Ass.evalSeries_add]
  congr 1
  abel

end KV
