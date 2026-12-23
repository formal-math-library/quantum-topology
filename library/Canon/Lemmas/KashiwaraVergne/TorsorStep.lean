import Canon.Lemmas.KashiwaraVergne.Bch
import Canon.Lemmas.KashiwaraVergne.CocycleWords
import Canon.Lemmas.KashiwaraVergne.DufloCocycle
import Canon.Lemmas.KashiwaraVergne.JacCocycle
import Canon.Lemmas.KashiwaraVergne.JacNatural
import Canon.Lemmas.KashiwaraVergne.MapCoeff
import Canon.Lemmas.KashiwaraVergne.StrandSum

/-!
# The torsor step for symmetric solutions of the Kashiwara–Vergne problem

The symmetric solutions of the Kashiwara–Vergne problem form a torsor: a symmetric solution
`exp w` multiplied on the right by the tangential automorphism `exp g` of a suitable tangential
derivation `g` is again a symmetric solution. This file proves the two steps of the descent of
symmetric solutions that rest on this, and the effect of the product on Duflo functions:

* `KV.mk_chDeltaTwo_jacRep_of_isSolution`: the cocycle `j(F)` of a solution `F` is closed for
  the differential `KV.chDeltaTwo`, since it is the class of `a(x) + a(y) - a(ch(x, y))` for a
  Duflo function `a` and the Campbell–Hausdorff series is associative;
* `KV.jac_bch_of_special`, `KV.isDufloFunction_bch_of_special`: if `exp w` satisfies the first
  equation and `j(exp w)` is the class of `a(x) + a(y) - a(ch(x, y))`, and the tangential
  derivation `g` kills `x + y` and has the divergence `c tr (x ^ d + y ^ d - (x + y) ^ d)`, then
  `j(exp (ch(w, g)))`, the cocycle of `exp w ∘ exp g`, is the class of the same expression for
  `a + c X ^ d`; for `d ≥ 2` the Duflo function `a` of `exp w` gives the Duflo function
  `a + c X ^ d` of the product;
* `KV.isSolution_bch_of_special`: if `exp w` is a symmetric solution and `g` is a homogeneous
  tangential derivation of degree `d ≥ 1` that kills `x + y`, has a closed divergence and is
  fixed by the exchange of the two strands, then `exp (ch(w, g)) = exp w ∘ exp g` is a symmetric
  solution; its Duflo function is `a + c X ^ d` without its terms of degree at most one, where
  `a` is the Duflo function of `exp w` and `div g = c tr (x ^ d + y ^ d - (x + y) ^ d)`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K]

section J4

/-- A filtered algebra map commutes with the evaluation of a power series at a series without
constant term. -/
private theorem map_evalSeries_of_isFilteredAlgHom {X Y : Type*} {T : Ass K X →ₗ[K] Ass K Y}
    (hT : IsFilteredAlgHom T) (p : PowerSeries K) {f : Ass K X} (hf : coeff [] f = 0) :
    T (evalSeries p f) = evalSeries p (T f) := by
  refine eq_of_forall_sub_mem_degreeGE fun N => ?_
  have h1 : evalSeries p f - ∑ k ∈ Finset.range N, PowerSeries.coeff k p • f ^ k ∈
      degreeGE (gradedPart K X) N :=
    sum_sub_partial_mem_degreeGE (fun d => Submodule.smul_mem _ _ (pow_mem_degreeGE hf d)) N
  have h2 : evalSeries p (T f) - ∑ k ∈ Finset.range N, PowerSeries.coeff k p • T f ^ k ∈
      degreeGE (gradedPart K Y) N :=
    sum_sub_partial_mem_degreeGE
      (fun d => Submodule.smul_mem _ _ (pow_mem_degreeGE (hT.coeff_nil hf) d)) N
  have h3 := hT.2.2 N _ h1
  rw [map_sub, map_sum] at h3
  simp only [map_smul, hT.map_pow] at h3
  have h4 := Submodule.sub_mem _ h3 h2
  rwa [sub_sub_sub_cancel_right] at h4

/-- The generators have no constant term. -/
private theorem coeff_nil_gen_fin {n : ℕ} (k : Fin n) : coeff [] (gen k : Ass K (Fin n)) = 0 := by
  simp [coeff_gen]

/-- The series `divRep g` of a homogeneous tuple `g` of degree `d ≥ 1` is homogeneous of degree
`d`. -/
private theorem divRep_mem_homPart {n d : ℕ} (hd : 1 ≤ d) {g : Fin n → Ass K (Fin n)}
    (hh : g ∈ tupleHom K n d) : divRep g ∈ homPart K (Fin n) d := by
  rw [divRep_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  have h1 : partialDeriv k (g k) ∈ homPart K (Fin n) (d - 1) := by
    rw [mem_homPart_iff_coeff]
    intro v hv
    rw [coeff_partialDeriv]
    refine mem_homPart_iff_coeff.mp (mem_tupleHom_iff.mp hh k) _ ?_
    rw [List.length_append, List.length_singleton]
    omega
  have h2 := mul_mem_homPart (gen_mem_homPart (K := K) k) h1
  rwa [Nat.add_sub_cancel' hd] at h2

/-- The tangential derivation of the tuple `t = (y, x)` commutes with every tangential
derivation that kills `x + y`. -/
private theorem commute_tupleDer_t {g : Fin 2 → Ass K (Fin 2)}
    (hsp : tupleDer g (gen 0 + gen 1) = 0) : Commute (tupleDer g) (tupleDer ![gen 1, gen 0]) := by
  refine LinearMap.ext fun f => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, tupleDer_t_apply, tupleDer_t_apply, map_sub,
    tupleDer_mul, tupleDer_mul, hsp]
  simp

/-- The exchange of the two variables commutes with the tangential automorphism of a tuple
fixed by the exchange of the strands. -/
private theorem subst_swap_mul_tanExp {g : Fin 2 → Ass K (Fin 2)}
    (hsw : ins ![some 1, some 0] g = g) :
    (subst ![gen 1, gen 0] : Module.End K (Ass K (Fin 2))) * tanExp g =
      tanExp g * subst ![gen 1, gen 0] := by
  refine LinearMap.ext fun f => ?_
  have h := tanExp_ins_subst ![some (1 : Fin 2), some 0] g f
  rw [hsw, strandSum_one_zero] at h
  rw [Module.End.mul_apply, Module.End.mul_apply, h]

variable [CharZero K]

/-- The substitution of two series without constant terms in the series
`a(x) + a(y) - a(ch(x, y))`. -/
private theorem subst_duflo (a : PowerSeries K) {b : Fin 2 → Ass K (Fin 3)}
    (hb : ∀ i, coeff [] (b i) = 0) :
    subst b (evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (ch (gen 0) (gen 1))) =
      evalSeries a (b 0) + evalSeries a (b 1) - evalSeries a (ch (b 0) (b 1)) := by
  have hS := isFilteredAlgHom_subst b
  rw [map_sub, map_add, map_evalSeries_of_isFilteredAlgHom hS a (coeff_nil_gen_fin 0),
    map_evalSeries_of_isFilteredAlgHom hS a (coeff_nil_gen_fin 1),
    map_evalSeries_of_isFilteredAlgHom hS a (coeff_nil_ch _ _),
    hS.map_ch (coeff_nil_gen_fin 0) (coeff_nil_gen_fin 1), subst_gen_of_coeff_nil (hb 0),
    subst_gen_of_coeff_nil (hb 1)]

/-- The map `chDeltaTwo` kills the series `a(x) + a(y) - a(ch(x, y))`, as the Campbell–Hausdorff
series is associative. -/
private theorem chDeltaTwo_duflo (a : PowerSeries K) :
    chDeltaTwo (evalSeries a (gen 0) + evalSeries a (gen 1) -
      evalSeries a (ch (gen 0) (gen 1)) : Ass K (Fin 2)) = 0 := by
  have h0 : ∀ k : Fin 3, coeff [] (gen k : Ass K (Fin 3)) = 0 := coeff_nil_gen_fin
  have hc : ∀ f g : Ass K (Fin 3), coeff [] (ch f g) = 0 := coeff_nil_ch
  have hb : ∀ f g : Ass K (Fin 3), coeff [] f = 0 → coeff [] g = 0 →
      ∀ i, coeff [] (![f, g] i) = 0 := by
    intro f g hf hg i
    fin_cases i <;> simpa
  rw [chDeltaTwo_apply, subst_duflo a (hb _ _ (h0 1) (h0 2)),
    subst_duflo a (hb _ _ (hc _ _) (h0 2)), subst_duflo a (hb _ _ (h0 0) (hc _ _)),
    subst_duflo a (hb _ _ (h0 0) (h0 1))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ch_assoc]
  abel

/-- A solution of the Kashiwara–Vergne problem has a closed cocycle:
`δ̃ (j(F)) = 0` for the differential with the Campbell–Hausdorff series. -/
theorem mk_chDeltaTwo_jacRep_of_isSolution {w : tder K 2} (h : IsSolution w) :
    tr.mk (chDeltaTwo (jacRep (w : Fin 2 → Ass K (Fin 2)))) = 0 := by
  obtain ⟨a, -, ha⟩ := h.2
  rw [jac_eq_mk_jacRep] at ha
  set β : Ass K (Fin 2) := evalSeries a (gen 0) + evalSeries a (gen 1) -
    evalSeries a (ch (gen 0) (gen 1)) with hβ
  have h0 : tr.mk (jacRep (w : Fin 2 → Ass K (Fin 2)) - β) = 0 := by rw [map_sub, ha, sub_self]
  have hS : ∀ b : Fin 2 → Ass K (Fin 3),
      tr.mk (subst b (jacRep (w : Fin 2 → Ass K (Fin 2)) - β)) = 0 := fun b => by
    rw [← tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_subst b), h0, map_zero]
  have h1 : chDeltaTwo (jacRep (w : Fin 2 → Ass K (Fin 2))) =
      chDeltaTwo (jacRep (w : Fin 2 → Ass K (Fin 2)) - β) := by
    rw [map_sub, hβ, chDeltaTwo_duflo, sub_zero]
  rw [h1, chDeltaTwo_apply, map_sub, map_add, map_sub, hS, hS, hS, hS]
  simp

/-- The torsor step on the Jacobian cocycle: if `exp w` satisfies the first Kashiwara–Vergne
equation and `j(exp w)` is the class of `a(x) + a(y) - a(ch(x, y))`, and the tangential
derivation `g` kills `x + y` and has the divergence `c tr (x ^ d + y ^ d - (x + y) ^ d)`, then
`j(exp (ch(w, g)))`, the cocycle of `exp w ∘ exp g`, is the class of the same expression for
the series `a + c s ^ d`. -/
theorem jac_bch_of_special {w g : Fin 2 → Ass K (Fin 2)} (hw : w ∈ tder K 2)
    (hg : g ∈ tder K 2) (h1 : tanExp w (gen 0 + gen 1) = ch (gen 0) (gen 1))
    {a : PowerSeries K}
    (ha' : jac w = tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
      evalSeries a (ch (gen 0) (gen 1))))
    (hsp : tupleDer g (gen 0 + gen 1) = 0) {c : K} {d : ℕ}
    (hdiv : div g = tr.mk (c • (gen 0 ^ d + gen 1 ^ d - (gen 0 + gen 1) ^ d))) :
    jac (bch w g) =
      tr.mk (evalSeries (a + PowerSeries.monomial d c) (gen 0) +
        evalSeries (a + PowerSeries.monomial d c) (gen 1) -
        evalSeries (a + PowerSeries.monomial d c) (ch (gen 0) (gen 1))) := by
  have hE : tanExp (bch w g) = tanExp w * tanExp g :=
    tanExp_bch (tder_le_tupleDegGE_one 2 hw) (tder_le_tupleDegGE_one 2 hg)
  have hjg : jac g = div g := jac_eq_div_of_special hg hsp hdiv
  have hx := tr.mk_tanExp_evalSeries_gen hw (PowerSeries.monomial d (1 : K)) 0
  have hy := tr.mk_tanExp_evalSeries_gen hw (PowerSeries.monomial d (1 : K)) 1
  rw [evalSeries_monomial (coeff_nil_gen_fin _), one_smul] at hx hy
  have hxy : tanExp w ((gen 0 + gen 1) ^ d) = ch (gen 0) (gen 1) ^ d := by
    rw [(isFilteredAlgHom_tanExp w).map_pow, h1]
  have he : ∀ f : Ass K (Fin 2), coeff [] f = 0 →
      evalSeries (a + PowerSeries.monomial d c) f = evalSeries a f + c • f ^ d := fun f hf => by
    rw [Ass.evalSeries_add, evalSeries_monomial hf]
  rw [jac_of_tanExp_eq_mul hw hg (bch_mem_tder hw hg) hE, hjg, hdiv,
    tr.map_mk_of_isFilteredAlgHom (isFilteredAlgHom_tanExp w), ha', he _ (coeff_nil_gen_fin 0),
    he _ (coeff_nil_gen_fin 1), he _ (coeff_nil_ch _ _)]
  simp only [map_smul, map_sub, map_add, hxy, hx, hy, smul_add, smul_sub]
  abel

/-- The torsor step on Duflo functions: if `exp w` satisfies the first Kashiwara–Vergne equation
and `a` is a Duflo function of it, and the tangential derivation `g` kills `x + y` and has the
divergence `c tr (x ^ d + y ^ d - (x + y) ^ d)` with `d ≥ 2`, then `a + c s ^ d` is a Duflo
function of `exp (ch(w, g)) = exp w ∘ exp g`. -/
theorem isDufloFunction_bch_of_special {w g : Fin 2 → Ass K (Fin 2)} (hw : w ∈ tder K 2)
    (hg : g ∈ tder K 2) (h1 : tanExp w (gen 0 + gen 1) = ch (gen 0) (gen 1))
    {a : PowerSeries K} (ha : IsDufloFunction ⟨w, hw⟩ a)
    (hsp : tupleDer g (gen 0 + gen 1) = 0) {c : K} {d : ℕ} (hd : 2 ≤ d)
    (hdiv : div g = tr.mk (c • (gen 0 ^ d + gen 1 ^ d - (gen 0 + gen 1) ^ d))) :
    IsDufloFunction ⟨bch w g, bch_mem_tder hw hg⟩ (a + PowerSeries.monomial d c) := by
  refine ⟨dvd_add ha.1 ?_, jac_bch_of_special hw hg h1 ha.2 hsp hdiv⟩
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [PowerSeries.coeff_monomial, if_neg (by omega)]

/-- The torsor step: a symmetric solution `exp w` multiplied on the right by `exp g`, for a
homogeneous tangential derivation `g` that kills `x + y`, has a closed divergence and is fixed
by the exchange of the variables, is again a symmetric solution. -/
theorem isSolution_bch_of_special {w g : Fin 2 → Ass K (Fin 2)} (hw : w ∈ tder K 2)
    (hg : g ∈ tder K 2) (hsol : IsSolution ⟨w, hw⟩) (hτ : tau (tanExp w) = tanExp w) {d : ℕ}
    (hd : 1 ≤ d) (hh : g ∈ tupleHom K 2 d) (hsp : tupleDer g (gen 0 + gen 1) = 0)
    (hdiv : tr.mk (deltaTwo (divRep g)) = 0) (hsw : ins ![some 1, some 0] g = g) :
    ∃ h : bch w g ∈ tder K 2, IsSolution ⟨bch w g, h⟩ ∧
      tau (tanExp (bch w g)) = tanExp (bch w g) := by
  have hb : bch w g ∈ tder K 2 := bch_mem_tder hw hg
  have hE : tanExp (bch w g) = tanExp w * tanExp g :=
    tanExp_bch (tder_le_tupleDegGE_one 2 hw) (tder_le_tupleDegGE_one 2 hg)
  refine ⟨hb, ⟨?_, ?_⟩, ?_⟩
  · -- the first equation
    change tanExp (bch w g) (gen 0 + gen 1) = ch (gen 0) (gen 1)
    rw [hE, Module.End.mul_apply, tanExp_apply_of_tupleDer_eq_zero g hsp]
    exact hsol.1
  · -- the Duflo function
    obtain ⟨a, -, ha⟩ := hsol.2
    obtain ⟨c, hc⟩ := exists_tr_eq_of_delta_eq_zero (divRep_mem_homPart hd hh)
      (by rw [← deltaTwo_apply]; exact hdiv)
    exact ⟨_, X_sq_dvd_sub_terms (a + PowerSeries.monomial d c),
      (jac_bch_of_special hw hg hsol.1 ha hsp (by rw [div_eq_mk_divRep, hc])).trans
        (tr.mk_duflo_sub_terms _).symm⟩
  · -- the symmetry
    have hc : Commute (tanExp g) (tanExp (-(1 / 2 : K) • ![gen 1, gen 0])) :=
      commute_tanExp_of_commute (by
        rw [tupleDer_smul]
        exact (commute_tupleDer_t hsp).smul_right _)
    have hs := subst_swap_mul_tanExp hsw
    rw [hE]
    calc tau (tanExp w * tanExp g)
        = tanExp ![gen 1, 0] *
            (subst ![gen 1, gen 0] * tanExp w * (subst ![gen 1, gen 0] * tanExp g)) *
            tanExp (-(1 / 2 : K) • ![gen 1, gen 0]) := by
          rw [hs, tau]
          simp only [mul_assoc]
      _ = tau (tanExp w) * tanExp g := by
          rw [tau]
          simp only [mul_assoc]
          rw [hc.eq]
      _ = tanExp w * tanExp g := by rw [hτ]

end J4

end KV
