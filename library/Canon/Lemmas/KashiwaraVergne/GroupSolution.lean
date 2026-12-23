/-
The solutions of the Kashiwara–Vergne problem in the group of tangential automorphisms.
-/
import Canon.KashiwaraVergne.Solution
import Canon.KashiwaraVergne.TAut
import Canon.Lemmas.KashiwaraVergne.AlekseevTorossian
import Canon.Lemmas.KashiwaraVergne.Bch
import Canon.Lemmas.KashiwaraVergne.DufloCocycle
import Canon.Lemmas.KashiwaraVergne.JacNatural
import Canon.Lemmas.KashiwaraVergne.TanExpFiltration

/-!
# The Kashiwara–Vergne problem in the group `TAut_2`

Alekseev and Torossian ask for the elements `F` of the group `TAut_2` with `F(x + y) = ch(x, y)` for
which `j(F)` lies in the image of the linear map `δ̃` from `tr_1` to `tr_2`.  Each element of the
group is `exp u` for exactly one tangential derivation `u`.

## Main results

* `KV.existsUnique_tanExp_eq`: the elements of the group.
* `KV.isSolution_iff_mem_range`: `KV.IsSolution u` says that `exp u` solves the problem.
-/

namespace KV

open Ass

variable {K : Type*} [Field K]

/-- Every series in one letter is the value of a power series at this letter. -/
theorem Ass.exists_evalSeries_eq (f : Ass K (Fin 1)) :
    ∃ a : PowerSeries K, evalSeries a (gen 0) = f := by
  refine ⟨.mk fun k => coeff (List.replicate k 0) f, Ass.ext fun w => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, w = List.replicate k 0 :=
    ⟨w.length, List.eq_replicate_iff.2 ⟨rfl, fun b _ => Subsingleton.elim b 0⟩⟩
  rw [coeff_evalSeries, Finset.sum_eq_single k]
  · simp [coeff_replicate_gen_pow]
  · intro j _ hj
    simp [coeff_replicate_gen_pow, hj]
  · simp

variable [CharZero K]

/-- The map `δ̃` of Alekseev and Torossian from `tr_1` to `tr_2`, which takes the class of `f` to
that of `f(y) - f(ch(x, y)) + f(x)`. -/
noncomputable def chDeltaOne : tr K (Fin 1) →ₗ[K] tr K (Fin 2) :=
  tr.map (subst ![gen 1]) - tr.map (subst ![ch (gen 0) (gen 1)]) + tr.map (subst ![gen 0])

/-- The value of the map `δ̃`. -/
theorem chDeltaOne_mk (a : PowerSeries K) :
    chDeltaOne (tr.mk (evalSeries a (gen 0) : Ass K (Fin 1))) =
      tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (ch (gen 0) (gen 1))) := by
  have hg (n : ℕ) (j : Fin n) : coeff [] (gen j : Ass K (Fin n)) = 0 := by simp [coeff_gen]
  have h (b : Ass K (Fin 2)) (hb : coeff [] b = 0) :
      tr.map (subst ![b]) (tr.mk (evalSeries a (gen 0) : Ass K (Fin 1))) =
        tr.mk (evalSeries a b) := by
    rw [tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_subst _),
      map_evalSeries_of_isFilteredAlgHom (isFilteredAlgHom_subst _) a (hg 1 0),
      subst_gen_of_coeff_nil (by exact hb)]
    rfl
  rw [chDeltaOne, LinearMap.add_apply, LinearMap.sub_apply, h _ (hg 2 1),
    h _ (coeff_nil_ch _ _), h _ (hg 2 0), ← map_sub, ← map_add]
  congr 1
  abel

/-- **The second equation of the Kashiwara–Vergne problem.**  For a tangential derivation `u` of the
free Lie algebra on `x` and `y` the automorphism `F = exp u` solves the problem exactly when
`F(x + y) = ch(x, y)` and `j(F)` lies in the image of `δ̃`. -/
theorem isSolution_iff_mem_range (u : tder K 2) :
    IsSolution u ↔
      tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = ch (gen 0) (gen 1) ∧
        jac (u : Fin 2 → Ass K (Fin 2)) ∈ LinearMap.range (chDeltaOne (K := K)) := by
  refine and_congr_right fun _ => ⟨fun ⟨a, _, ha⟩ => ⟨_, (chDeltaOne_mk a).trans ha.symm⟩, ?_⟩
  rintro ⟨t, ht⟩
  obtain ⟨f, rfl⟩ := tr.mk_surjective t
  obtain ⟨a, rfl⟩ := exists_evalSeries_eq f
  exact ⟨_, X_sq_dvd_sub_terms a,
    ht.symm.trans ((chDeltaOne_mk a).trans (tr.mk_duflo_sub_terms a).symm)⟩

/-- **The exponential is a bijection from `tder_n` onto `TAut_n`.** -/
theorem existsUnique_tanExp_eq {n : ℕ} {F : (lie K (Fin n) ≃ₗ[K] lie K (Fin n))ᵐᵒᵖ}
    (hF : F ∈ TAut K n) :
    ∃! u : tder K n, ∀ f : lie K (Fin n),
      (F.unop f : Ass K (Fin n)) = tanExp (u : Fin n → Ass K (Fin n)) f := by
  have hex : ∃ u : tder K n, ∀ f : lie K (Fin n),
      (F.unop f : Ass K (Fin n)) = tanExp (u : Fin n → Ass K (Fin n)) f := by
    induction hF using Subgroup.closure_induction with
    | mem F h => exact h.elim fun u hu => ⟨⟨u, hu.1⟩, hu.2⟩
    | one => exact ⟨0, fun f => (LinearMap.congr_fun tanExp_zero (f : Ass K (Fin n))).symm⟩
    | mul F G _ _ hF hG =>
      obtain ⟨u, hu⟩ := hF
      obtain ⟨v, hv⟩ := hG
      refine ⟨⟨bch v u, bch_mem_tder v.2 u.2⟩, fun f => ?_⟩
      rw [tanExp_bch (tder_le_tupleDegGE_one n v.2) (tder_le_tupleDegGE_one n u.2),
        Module.End.mul_apply, ← hu f]
      exact hv (F.unop f)
    | inv F _ hF =>
      obtain ⟨u, hu⟩ := hF
      refine ⟨-u, fun f => ?_⟩
      obtain ⟨g, rfl⟩ := F.unop.surjective f
      rw [hu g]
      refine (congrArg Subtype.val (F.unop.symm_apply_apply g)).trans ?_
      exact (LinearMap.congr_fun (tanExp_neg_mul_tanExp (u : Fin n → Ass K (Fin n))) g).symm
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, hu, fun v hv => Subtype.ext (tanExp_injOn_tder v.2 u.2 ?_)⟩
  refine (isFilteredAlgHom_tanExp _).ext_gen (isFilteredAlgHom_tanExp _) fun x => ?_
  rw [← hv ⟨gen x, gen_mem_lie x⟩, ← hu ⟨gen x, gen_mem_lie x⟩]

end KV
