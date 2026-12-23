import Canon.Lemmas.KashiwaraVergne.AlekseevTorossian
import Canon.Lemmas.KashiwaraVergne.EvenNegation
import Canon.Lemmas.KashiwaraVergne.PentagonEquation
import Canon.Lemmas.KashiwaraVergne.SolutionExists

/-!
# Solutions of the Kashiwara–Vergne problem with even Duflo function

If `F` solves the generalized Kashiwara–Vergne problem with the Duflo function `a(s)`, so does
its conjugate `F'` by `x ↦ -y`, `y ↦ -x`, with `a(-s)`. The quotient `exp g = F⁻¹ F'` fixes
`x + y`, and `F exp (g / 2)` is a solution whose Duflo function is the even part of `a`
(Alekseev–Torossian, Proposition 6.2, the existence half for the even part).

## Main results

* `KV.conjTuple`, `KV.jac_conjTuple`, `KV.tanExp_conjTuple_add`: the conjugate of a solution.
* `KV.exists_isDufloFunction_evenPart`: a solution gives one with the even part of its Duflo
  function.
* `KV.exists_isSolution_even`: a solution with an even Duflo function exists over every field of
  characteristic zero.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-- The tuple of the conjugate of `exp u` by `x ↦ -y`, `y ↦ -x`. -/
noncomputable def conjTuple (u : Fin 2 → Ass K (Fin 2)) : Fin 2 → Ass K (Fin 2) :=
  ins ![some 1, some 0] (negTuple u)

/-- The conjugate of a tangential derivation is one. -/
theorem conjTuple_mem_tder {u : Fin 2 → Ass K (Fin 2)} (hu : u ∈ tder K 2) :
    conjTuple u ∈ tder K 2 :=
  ins_mem_tder _ (negTuple_mem_tder hu)

/-- The conjugate tangential automorphism, on a substituted series. -/
theorem tanExp_conjTuple (u : Fin 2 → Ass K (Fin 2)) (f : Ass K (Fin 2)) :
    tanExp (conjTuple u) (subst ![gen 1, gen 0] (subst (negGen K 2) f)) =
      subst ![gen 1, gen 0] (subst (negGen K 2) (tanExp u f)) := by
  rw [← tanExp_negTuple, ← strandSum_one_zero, ← tanExp_ins_subst]
  rfl

/-- The value of a power series at `-f` is the value at `f` of the series with the variable
negated. -/
theorem evalSeries_apply_neg {X : Type*} (p : PowerSeries K) (f : Ass K X) :
    evalSeries p (-f) = evalSeries (PowerSeries.evalNegHom p) f := by
  refine Ass.ext fun w => ?_
  rw [Ass.coeff_evalSeries, Ass.coeff_evalSeries]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
    show (-f) ^ k = (-1 : K) ^ k • f ^ k by rw [← smul_pow, neg_one_smul], map_smul, smul_eq_mul]
  ring

variable [CharZero K]

/-- The first equation passes to the conjugate. -/
theorem tanExp_conjTuple_add {u : Fin 2 → Ass K (Fin 2)}
    (h : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    tanExp (conjTuple u) (gen 0 + gen 1) = ch (gen 0) (gen 1) := by
  have hg : ∀ k : Fin 2, coeff [] (gen k : Ass K (Fin 2)) = 0 := fun k => by simp [coeff_gen]
  have hsw : ∀ k : Fin 2, coeff [] ((![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) k) = 0 := by
    intro k
    fin_cases k <;> simp [coeff_gen]
  have hsg : ∀ k : Fin 2, subst ![gen 1, gen 0] (subst (negGen K 2) (gen k : Ass K (Fin 2))) =
      -(![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) k := fun k => by
    rw [subst_gen_of_coeff_nil (coeff_nil_neg_gen k), negGen_apply, map_neg,
      subst_gen_of_coeff_nil (hsw k)]
  have h1 := tanExp_conjTuple u (gen 0 + gen 1)
  rw [h, (isFilteredAlgHom_subst _).map_ch (hg 0) (hg 1),
    subst_gen_of_coeff_nil (coeff_nil_neg_gen 0), subst_gen_of_coeff_nil (coeff_nil_neg_gen 1),
    (isFilteredAlgHom_subst _).map_ch (coeff_nil_neg_gen 0) (coeff_nil_neg_gen 1), negGen_apply,
    negGen_apply, map_neg,
    map_neg, subst_gen_of_coeff_nil (hsw 0), subst_gen_of_coeff_nil (hsw 1), map_add, map_add,
    hsg 0, hsg 1] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  rw [ch_neg_neg (hg 0) (hg 1), show -gen 1 + -gen 0 = -(gen 0 + gen 1 : Ass K (Fin 2)) by abel,
    map_neg] at h1
  exact neg_injective h1

/-- The cocycle of the conjugate: the series of one variable is read at the opposite. -/
theorem jac_conjTuple {u : Fin 2 → Ass K (Fin 2)} {a : PowerSeries K}
    (ha : jac u = tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
      evalSeries a (ch (gen 0) (gen 1)))) :
    jac (conjTuple u) = tr.mk (evalSeries (PowerSeries.evalNegHom a) (gen 0) +
      evalSeries (PowerSeries.evalNegHom a) (gen 1) -
      evalSeries (PowerSeries.evalNegHom a) (ch (gen 0) (gen 1))) := by
  have hg : ∀ k : Fin 2, coeff [] (gen k : Ass K (Fin 2)) = 0 := fun k => by simp [coeff_gen]
  have hsw : ∀ k : Fin 2, coeff [] ((![gen 1, gen 0] : Fin 2 → Ass K (Fin 2)) k) = 0 := by
    intro k
    fin_cases k <;> simp [coeff_gen]
  have hS := isFilteredAlgHom_subst (K := K) (X := Fin 2) (negGen K 2)
  have hT := isFilteredAlgHom_subst (K := K) (X := Fin 2)
    (![gen 1, gen 0] : Fin 2 → Ass K (Fin 2))
  rw [conjTuple, jac_ins, strandSum_one_zero, jac_negTuple, ha,
    tr.map_mk_of_isFilteredAlgHom hS, tr.map_mk_of_isFilteredAlgHom hT]
  simp only [map_sub, map_add, map_evalSeries_of_isFilteredAlgHom hS a (hg _),
    map_evalSeries_of_isFilteredAlgHom hS a (coeff_nil_ch _ _),
    subst_gen_of_coeff_nil (coeff_nil_neg_gen _), hS.map_ch (hg 0) (hg 1),
    map_evalSeries_of_isFilteredAlgHom hT a (coeff_nil_neg_gen _),
    map_evalSeries_of_isFilteredAlgHom hT a (coeff_nil_ch _ _),
    hT.map_ch (coeff_nil_neg_gen 0) (coeff_nil_neg_gen 1)]
  simp only [negGen_apply, map_neg,
    subst_gen_of_coeff_nil (hsw _), Matrix.cons_val_zero, Matrix.cons_val_one,
    ch_neg_neg (hg 0) (hg 1), evalSeries_apply_neg]
  abel

/-- A tangential automorphism that fixes `x + y` and whose cocycle is the class of
`b(x) + b(y) - b(x + y)` has half that cocycle at half the parameter. -/
theorem jac_half_of_tanExp_fix {g : Fin 2 → Ass K (Fin 2)} (hg : g ∈ tder K 2)
    (hfix : tanExp g (gen 0 + gen 1) = gen 0 + gen 1) {b : PowerSeries K}
    (hb : jac g = tr.mk (evalSeries b (gen 0) + evalSeries b (gen 1) -
      evalSeries b (gen 0 + gen 1))) :
    jac ((2 : K)⁻¹ • g) = (2 : K)⁻¹ • tr.mk (evalSeries b (gen 0) + evalSeries b (gen 1) -
      evalSeries b (gen 0 + gen 1)) := by
  set q : Fin 2 → Ass K (Fin 2) := (2 : K)⁻¹ • g with hq
  set β : Ass K (Fin 2) := evalSeries b (gen 0) + evalSeries b (gen 1) -
    evalSeries b (gen 0 + gen 1) with hβ
  have hqfix : tanExp q (gen 0 + gen 1) = gen 0 + gen 1 := tanExp_apply_of_tupleDer_eq_zero q (by
    rw [hq, tupleDer_smul, LinearMap.smul_apply,
      tupleDer_apply_eq_zero_of_tanExp_apply_eq g hfix, smul_zero])
  obtain ⟨E, hE⟩ := tr.exists_tanExp_lift q
  have hEβ : E (tr.mk β) = tr.mk β := by
    rw [hE, ← tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp q), hβ,
      tr_map_tanExp_mk_duflo (Submodule.smul_mem _ _ hg) b (by simp [coeff_gen]) hqfix]
  have hsum : jac g = jac q + E (jac q) := by
    have h := jac_add_smul g (2 : K)⁻¹ (2 : K)⁻¹ (E := E) hE
    rwa [← two_mul, mul_inv_cancel₀ (two_ne_zero), one_smul] at h
  rw [hb] at hsum
  obtain ⟨r, hr⟩ := tr.mk_surjective (jac q - (2 : K)⁻¹ • tr.mk β)
  have hodd : E (tr.mk r) = -tr.mk r := by
    rw [hr, map_sub, map_smul, hEβ]
    linear_combination (norm := module) -hsum
  suffices h0 : tr.mk r = 0 by rwa [hr, sub_eq_zero] at h0
  apply tr.mk_eq_zero_of_forall_exists_mem_degreeGE
  intro N
  induction N with
  | zero =>
    refine ⟨r, ?_, rfl⟩
    rw [degreeGE_zero]
    exact Submodule.mem_top
  | succ N ih =>
    obtain ⟨h, hh, hrh⟩ := ih
    refine ⟨-(2 : K)⁻¹ • (tanExp q h - h), Submodule.smul_mem _ _ ?_, ?_⟩
    · have h1 := Submodule.add_mem _
        (Ass.degreeGE_antitone (Nat.le_succ (N + 1)) (tanExp_sub_add_mem_degreeGE q hh))
        (tupleDer_mem_degreeGE_succ q hh)
      rwa [sub_add_eq_sub_sub, sub_add_cancel] at h1
    · rw [map_smul, map_sub, ← hE, ← hrh, hodd]
      module

/-- From a solution of the Kashiwara–Vergne problem, one whose Duflo function is the even part
of the Duflo function of the first. -/
theorem exists_isDufloFunction_evenPart {u : tder K 2} (hu : IsSolution u) {a : PowerSeries K}
    (ha : IsDufloFunction u a) :
    ∃ v : tder K 2, IsSolution v ∧
      IsDufloFunction v ((2 : K)⁻¹ • (a + PowerSeries.evalNegHom a)) := by
  obtain ⟨u, hud⟩ := u
  have h1 : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1) := hu.1
  have ha2 : jac u = tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
      evalSeries a (ch (gen 0) (gen 1))) := ha.2
  set a' := PowerSeries.evalNegHom a with ha'
  set g := bch (-u) (conjTuple u) with hg
  have hnu : -u ∈ tder K 2 := (tder K 2).neg_mem hud
  have hcu : conjTuple u ∈ tder K 2 := conjTuple_mem_tder hud
  have hgd : g ∈ tder K 2 := bch_mem_tder hnu hcu
  have hEg : tanExp g = tanExp (-u) * tanExp (conjTuple u) :=
    tanExp_bch (tder_le_tupleDegGE_one 2 hnu) (tder_le_tupleDegGE_one 2 hcu)
  have hback : tanExp (-u) (ch (gen 0) (gen 1)) = gen 0 + gen 1 := by
    rw [← h1]
    exact LinearMap.congr_fun (tanExp_neg_mul_tanExp u) _
  have hfix : tanExp g (gen 0 + gen 1) = gen 0 + gen 1 := by
    rw [hEg, Module.End.mul_apply, tanExp_conjTuple_add h1, hback]
  have hjg : jac g = tr.mk (evalSeries (a' + (-a)) (gen 0) + evalSeries (a' + (-a)) (gen 1) -
      evalSeries (a' + (-a)) (gen 0 + gen 1)) := by
    rw [jac_of_tanExp_eq_mul hnu hcu hgd hEg, jac_neg_of_mem_tder hud, ha2, jac_conjTuple ha2,
      tr_map_tanExp_mk_duflo hnu a (coeff_nil_ch _ _) hback,
      tr_map_tanExp_mk_duflo hnu a' (coeff_nil_ch _ _) hback]
    simp only [Ass.evalSeries_add, evalSeries_neg, map_sub, map_add, map_neg]
    abel
  have hqd : (2 : K)⁻¹ • g ∈ tder K 2 := Submodule.smul_mem _ _ hgd
  set v := bch u ((2 : K)⁻¹ • g) with hv
  have hvd : v ∈ tder K 2 := bch_mem_tder hud hqd
  have hEv : tanExp v = tanExp u * tanExp ((2 : K)⁻¹ • g) :=
    tanExp_bch (tder_le_tupleDegGE_one 2 hud) (tder_le_tupleDegGE_one 2 hqd)
  have hqfix : tanExp ((2 : K)⁻¹ • g) (gen 0 + gen 1) = gen 0 + gen 1 :=
    tanExp_apply_of_tupleDer_eq_zero _ (by
      rw [tupleDer_smul, LinearMap.smul_apply,
        tupleDer_apply_eq_zero_of_tanExp_apply_eq g hfix, smul_zero])
  have hv1 : tanExp v (gen 0 + gen 1) = ch (gen 0) (gen 1) := by
    rw [hEv, Module.End.mul_apply, hqfix, h1]
  have hDuflo : IsDufloFunction ⟨v, hvd⟩ ((2 : K)⁻¹ • (a + a')) := by
    refine ⟨?_, ?_⟩
    · have hca := PowerSeries.X_pow_dvd_iff.mp ha.1
      refine PowerSeries.X_pow_dvd_iff.mpr fun m hm => ?_
      rw [map_smul, map_add, ha', PowerSeries.evalNegHom, PowerSeries.coeff_rescale, hca m hm]
      simp
    · change jac v = _
      rw [jac_of_tanExp_eq_mul hud hqd hvd hEv, ha2, jac_half_of_tanExp_fix hgd hfix hjg,
        map_smul, tr_map_tanExp_mk_duflo hud (a' + (-a)) (by simp [coeff_gen]) h1]
      simp only [Ass.evalSeries_smul, Ass.evalSeries_add, evalSeries_neg, map_sub, map_add,
        map_smul, map_neg]
      module
  exact ⟨⟨v, hvd⟩, ⟨hv1, _, hDuflo⟩, hDuflo⟩

/-- Over every field of characteristic zero the generalized Kashiwara–Vergne problem has a
solution whose Duflo function is even and has no constant term. -/
theorem exists_isSolution_even (K : Type*) [Field K] [CharZero K] :
    ∃ (v : tder K 2) (a : PowerSeries K), IsSolution v ∧ IsDufloFunction v a ∧
      PowerSeries.constantCoeff a = 0 ∧ PowerSeries.evalNegHom a = a := by
  obtain ⟨u, hu, -⟩ := exists_isSolution_tau K
  obtain ⟨a, ha⟩ := hu.2
  obtain ⟨v, hv, hva⟩ := exists_isDufloFunction_evenPart hu ha
  refine ⟨v, _, hv, hva, ?_, ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.X_pow_dvd_iff.mp hva.1 0 two_pos
  · ext m
    simp only [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, map_smul, map_add, smul_eq_mul]
    have h2 : ((-1 : K) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
    linear_combination ((2 : K)⁻¹ * PowerSeries.coeff m a) * h2

end KV
