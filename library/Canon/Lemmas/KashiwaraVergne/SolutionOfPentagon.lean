import Canon.Lemmas.KashiwaraVergne.Bch
import Canon.Lemmas.KashiwaraVergne.DufloCocycle
import Canon.Lemmas.KashiwaraVergne.JacCocycle
import Canon.Lemmas.KashiwaraVergne.JacNatural
import Canon.Lemmas.KashiwaraVergne.MapCoeff
import Canon.Lemmas.KashiwaraVergne.StrandSum
import Canon.Lemmas.KashiwaraVergne.TupleDegree

/-!
# A Duflo function from the pentagon equation

The second equation of Proposition 7.4 of Alekseev and Torossian. Let `F = exp u` be a
tangential automorphism in two variables with `F (x + y) = ch(x, y)`, and suppose that its
pentagon solution `Φ_F = (F^{12,3})⁻¹ (F^{1,2})⁻¹ F^{2,3} F^{1,23}` is the tangential
automorphism of a tuple `ψ` with `j(exp ψ) = 0`. Then `j(F)` is the class of
`a(x) + a(y) - a(ch(x, y))` for a power series `a` in one variable: the automorphism `F` has a
Duflo function (`KV.exists_isDufloFunction`).

The equation `F^{2,3} F^{1,23} = F^{1,2} F^{12,3} Φ_F` and the cocycle condition
`j(g h) = j(g) + g · j(h)` give
`j(F^{2,3}) + F^{2,3} · j(F^{1,23}) = j(F^{1,2}) + F^{1,2} · j(F^{12,3})`. For a series `β`
whose class is `j(F)`, naturality of `j` turns this into the vanishing of the class of
`β(y, z) - β(ch(x, y), z) + β(x, ch(y, z)) - β(x, y)`, because `F^{2,3}` fixes `x` and sends
`y + z` to `ch(y, z)`, and `F^{1,2}` fixes `z` and sends `x + y` to `ch(x, y)`. The series `a`
is then given by `KV.exists_duflo_of_cocycle`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-! ### Tangential automorphisms of cofaces and the cocycle `j` -/

variable [CharZero K]

/-- If `F = exp u` satisfies `F (x + y) = ch(x, y)`, the tangential automorphism of the tuple
`ins s u` sends the sum of the two sums of new variables to their Campbell–Hausdorff series. -/
private theorem tanExp_ins_apply_strandSum_add_eq_ch (s : Fin 3 → Option (Fin 2))
    {u : Fin 2 → Ass K (Fin 2)} (hkv : tanExp u (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    tanExp (ins s u) (strandSum K s 0 + strandSum K s 1) =
      ch (strandSum K s 0) (strandSum K s 1) := by
  have hg : ∀ k : Fin 2, coeff [] (gen k : Ass K (Fin 2)) = 0 := fun k =>
    mem_degreeGE_one_iff.mp (gen_mem_degreeGE_one k)
  rw [tanExp_ins_apply_strandSum_add, hkv, (isFilteredAlgHom_subst _).map_ch (hg 0) (hg 1),
    subst_gen_of_coeff_nil (coeff_nil_strandSum s 0),
    subst_gen_of_coeff_nil (coeff_nil_strandSum s 1)]

/-- The cocycle `j` of `exp u^s` is the class of the series `jacRep u`, which represents
`j(exp u)`, with the sums of new variables substituted for the old variables. -/
private theorem jac_ins_eq_mk_subst {m n : ℕ} (s : Fin n → Option (Fin m))
    (u : Fin m → Ass K (Fin m)) :
    jac (ins s u) = tr.mk (subst (strandSum K s) (jacRep u)) := by
  rw [jac_ins, jac_eq_mk_jacRep, tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_subst _)]

/-- The image of `j(exp u^s)` under a tangential automorphism `exp c` is the class of the series
`jacRep u` with the images under `exp c` of the sums of new variables substituted for the old
variables. -/
private theorem map_tanExp_jac_ins {m n : ℕ} (c : Fin n → Ass K (Fin n))
    (s : Fin n → Option (Fin m)) (u : Fin m → Ass K (Fin m)) :
    tr.map (tanExp c) (jac (ins s u)) =
      tr.mk (subst (fun l => tanExp c (strandSum K s l)) (jacRep u)) := by
  rw [jac_ins_eq_mk_subst, tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp c),
    IsFilteredAlgHom.map_subst (isFilteredAlgHom_tanExp c) _ (coeff_nil_strandSum s)]

/-! ### The cocycle of the pentagon solution -/

/-- The cocycle identity behind Propositions 7.1 and 7.4: if `F = exp u` satisfies
`F (x + y) = ch(x, y)` and `Φ_F = exp ψ`, then the image of `j(Φ_F)` under `F^{1,2} F^{12,3}` is
the class of `β(y, z) - β(ch(x, y), z) + β(x, ch(y, z)) - β(x, y)` for the series `β = jacRep u`,
whose class is `j(F)`. -/
theorem map_tanExp_jac_eq_mk_chDeltaTwo {v : Fin 2 → Ass K (Fin 2)} (hv : v ∈ tder K 2)
    {ψ : Fin 3 → Ass K (Fin 3)} (hψ : ψ ∈ tder K 3) (h : pentagonSolution v = tanExp ψ)
    (hkv : tanExp v (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    tr.map (tanExp (bch (ins ![some 0, some 1, none] v) (ins ![some 0, some 0, some 1] v)))
      (jac ψ) = tr.mk (chDeltaTwo (jacRep v)) := by
  -- the four cofaces `u^{1,2}`, `u^{12,3}`, `u^{2,3}`, `u^{1,23}` and their products
  have hA : ins ![some 0, some 1, none] v ∈ tder K 3 := ins_mem_tder _ hv
  have hB : ins ![some 0, some 0, some 1] v ∈ tder K 3 := ins_mem_tder _ hv
  have hC : ins ![none, some 0, some 1] v ∈ tder K 3 := ins_mem_tder _ hv
  have hD : ins ![some 0, some 1, some 1] v ∈ tder K 3 := ins_mem_tder _ hv
  have hAB := bch_mem_tder hA hB
  have hCD := bch_mem_tder hC hD
  have h1 := tder_le_tupleDegGE_one (K := K) 3
  -- the pentagon equation `F^{2,3} F^{1,23} = F^{1,2} F^{12,3} Φ_F`
  have hpent : tanExp (ins ![none, some 0, some 1] v) * tanExp (ins ![some 0, some 1, some 1] v) =
      tanExp (ins ![some 0, some 1, none] v) * tanExp (ins ![some 0, some 0, some 1] v) *
        tanExp ψ := by
    rw [← h, pentagonSolution]
    calc tanExp (ins ![none, some 0, some 1] v) * tanExp (ins ![some 0, some 1, some 1] v)
        = tanExp (ins ![some 0, some 1, none] v) *
            (tanExp (ins ![some 0, some 0, some 1] v) *
              tanExp (-ins ![some 0, some 0, some 1] v)) *
            tanExp (-ins ![some 0, some 1, none] v) *
            (tanExp (ins ![none, some 0, some 1] v) *
              tanExp (ins ![some 0, some 1, some 1] v)) := by
          rw [tanExp_mul_tanExp_neg, mul_one, tanExp_mul_tanExp_neg, one_mul]
      _ = _ := by simp only [mul_assoc]
  -- the cocycle condition for `j` on both sides
  have hl := jac_of_tanExp_eq_mul hC hD hCD (tanExp_bch (h1 hC) (h1 hD))
  have hr := jac_of_tanExp_eq_mul hAB hψ hCD (by
    rw [tanExp_bch (h1 hC) (h1 hD), tanExp_bch (h1 hA) (h1 hB), hpent])
  have hab := jac_of_tanExp_eq_mul hA hB hAB (tanExp_bch (h1 hA) (h1 hB))
  rw [hab] at hr
  have key := hl.symm.trans hr
  -- `F^{2,3}` fixes `x` and sends `y + z` to `ch(y, z)`
  have e1 : (fun l => tanExp (ins ![none, some 0, some 1] v)
      (strandSum K (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2)) l)) =
      ![gen 0, ch (gen 1) (gen 2)] := by
    have hh := tanExp_ins_apply_strandSum_add_eq_ch ![none, some 0, some 1] hkv
    rw [strandSum_none_zero_one] at hh
    rw [strandSum_zero_one_one]
    funext l
    fin_cases l
    · exact tanExp_ins_gen_of_eq_none v rfl
    · exact hh
  -- `F^{1,2}` sends `x + y` to `ch(x, y)` and fixes `z`
  have e2 : (fun l => tanExp (ins ![some 0, some 1, none] v)
      (strandSum K (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2)) l)) =
      ![ch (gen 0) (gen 1), gen 2] := by
    have hh := tanExp_ins_apply_strandSum_add_eq_ch ![some 0, some 1, none] hkv
    rw [strandSum_zero_one_none] at hh
    rw [strandSum_zero_zero_one]
    funext l
    fin_cases l
    · exact hh
    · exact tanExp_ins_gen_of_eq_none v rfl
  -- the four classes are those of the series `jacRep v`, whose class is `j(F)`, after
  -- substitution
  rw [map_tanExp_jac_ins, map_tanExp_jac_ins, jac_ins_eq_mk_subst, jac_ins_eq_mk_subst, e1, e2,
    strandSum_none_zero_one, strandSum_zero_one_none] at key
  rw [chDeltaTwo_apply, map_sub, map_add, map_sub]
  have e : ∀ p q r s t : tr K (Fin 3), p + r = s + q + t → t = p - q + r - s :=
    fun p q r s t hh => by
      have e' : p - q + r - s = p + r - (s + q) := by abel
      rw [e', hh, add_sub_cancel_left]
  exact e _ _ _ _ _ key

/-! ### The Duflo function -/

/-- Proposition 7.4, second equation: `j(F)` is a coboundary for `δ̃`. -/
theorem exists_isDufloFunction {u : tder K 2} {ψ : Fin 3 → Ass K (Fin 3)} (hψ : ψ ∈ tder K 3)
    (h : pentagonSolution (u : Fin 2 → Ass K (Fin 2)) = tanExp ψ) (hj : jac ψ = 0)
    (hkv : tanExp (u : Fin 2 → Ass K (Fin 2)) (gen 0 + gen 1) = ch (gen 0) (gen 1)) :
    ∃ a : PowerSeries K, IsDufloFunction u a := by
  obtain ⟨v, hv⟩ := u
  have hcoc := map_tanExp_jac_eq_mk_chDeltaTwo hv hψ h hkv
  rw [hj, map_zero] at hcoc
  obtain ⟨a, ha2, ha⟩ := exists_duflo_of_cocycle hcoc.symm
  exact ⟨a, ha2, (jac_eq_mk_jacRep v).trans ha⟩

end KV
