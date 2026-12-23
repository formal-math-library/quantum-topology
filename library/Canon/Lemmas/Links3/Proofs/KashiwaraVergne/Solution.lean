import Canon.KashiwaraVergne.Solution
import Canon.Lemmas.KashiwaraVergne.DufloCocycle
import Canon.Lemmas.KashiwaraVergne.Friedrichs
import Canon.Lemmas.Links3.Proofs.KashiwaraVergne.CyclicWords
import Canon.Lemmas.Links3.Proofs.KashiwaraVergne.Jacobian
import Canon.Other.Proofs.FiniteType.KashiwaraVergne

/-!
# Solutions of the generalised Kashiwara–Vergne problem

The proofs about the Kashiwara–Vergne problem call a tangential derivation `u` a solution when the
automorphism `exp u` sends `x + y` to the Campbell–Hausdorff series and its Jacobian is the
coboundary of some power series. Over a field of characteristic zero these are the official
solutions `KV.IsSolution`, and their Duflo functions are the official ones. The official notion of a
Duflo function makes sense for every automorphism, that of the proofs for solutions only.

## Main results

* `Published3.Links.KashiwaraVergne.seriesEquiv_bch`: the Campbell–Hausdorff series agree.
* `Published3.Links.KashiwaraVergne.isSolution_tderEquiv_iff`: the solutions agree.
* `Published3.Links.KashiwaraVergne.isDufloFunction_tderEquiv_iff`: their Duflo functions agree.
* `Published3.Links.KashiwaraVergne.isDufloFunction_zero_and_not`: an automorphism that is no
  solution.
-/

namespace Published3.Links.KashiwaraVergne

variable {K : Type*} [Field K] {X : Type*}

/-- The values of a power series in one variable at a series without constant term agree. -/
theorem seriesEquiv_evalSeries (p : PowerSeries K) (a : Canon.FreeSeries K X)
    (ha : Canon.GradedCompletion.component 0 a = 0) :
    seriesEquiv (Canon.GradedCompletion.evalSeries a ha p) =
      KV.Ass.evalSeries p (seriesEquiv a) := by
  refine (seriesEquiv_seriesSum _).trans (congrArg KV.Ass.sum (funext fun k => ?_))
  rw [map_smul, map_pow]

variable [CharZero K]

/-- The exponentials of a series without constant term agree. -/
theorem seriesEquiv_expSeries (a : Canon.FreeSeries K X)
    (ha : Canon.GradedCompletion.component 0 a = 0) :
    seriesEquiv (Canon.GradedCompletion.exp a ha) = GradedCompletion.exp (seriesEquiv a) := by
  refine Subtype.ext (PowerSeries.ext fun n => ?_)
  refine (Canon.GradedCompletion.component_evalSeries a ha _ n).trans ?_
  refine Eq.trans ?_ (GradedCompletion.component_exp (seriesEquiv a) n).symm
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_exp, one_div, ← map_pow, component_seriesEquiv]

/-- The logarithms of a series with constant term one agree. -/
theorem seriesEquiv_logSeries (a : Canon.FreeSeries K X)
    (ha : Canon.GradedCompletion.component 0 a = 1) :
    seriesEquiv (Canon.GradedCompletion.log a ha) = GradedCompletion.log (seriesEquiv a) := by
  have h0 : Canon.GradedCompletion.component 0 (a - 1) = 0 := by
    simp [Canon.GradedCompletion.component_one, ha]
  refine Subtype.ext (PowerSeries.ext fun n => ?_)
  refine (Canon.GradedCompletion.component_evalSeries (a - 1) h0 _ n).trans ?_
  refine Eq.trans ?_ (GradedCompletion.component_log (seriesEquiv a) n).symm
  rw [Finset.sum_range_succ', PowerSeries.coeff_mk, if_pos rfl, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_mk, if_neg k.succ_ne_zero, ← map_one (seriesEquiv (K := K) (X := X)),
    ← map_sub, ← map_pow, component_seriesEquiv, pow_succ, pow_succ]
  push_cast
  simp

/-- The Campbell–Hausdorff series agree. -/
theorem seriesEquiv_bch :
    seriesEquiv (Canon.FreeSeries.bch K) = KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1) := by
  rw [Canon.FreeSeries.bch, seriesEquiv_logSeries, map_mul, seriesEquiv_expSeries,
    seriesEquiv_expSeries, seriesEquiv_var, seriesEquiv_var, KV.ch]

/-- The first equation of the problem. -/
private theorem hausdorffDefect_eq_zero_iff (u : Canon.TangentialDerivation K 2) :
    Canon.hausdorffDefect u = 0 ↔
      KV.tanExp (tderEquiv u).1 (KV.Ass.gen 0 + KV.Ass.gen 1) =
        KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1) := by
  rw [Canon.hausdorffDefect, sub_eq_zero, ← seriesEquiv.injective.eq_iff, seriesEquiv_exp,
    seriesEquiv_bch, map_add, seriesEquiv_var, seriesEquiv_var]

/-- The equation between the Jacobian and the coboundary of a power series. -/
private theorem jacobian_eq_iff (u : Canon.TangentialDerivation K 2) (a : PowerSeries K) :
    u.jacobian = Canon.twistedCoboundary a ↔
      KV.jac (tderEquiv u).1 =
        KV.tr.mk (KV.Ass.evalSeries a (KV.Ass.gen 0) + KV.Ass.evalSeries a (KV.Ass.gen 1) -
          KV.Ass.evalSeries a (KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))) := by
  rw [Canon.twistedCoboundary, ← sub_eq_zero, Canon.TangentialDerivation.jacobian, ← map_sub,
    ← mk_eq_zero_iff_tr_eq_zero, map_sub, map_sub, sub_eq_zero, ← mk_jacobianSeries, map_sub,
    map_add, seriesEquiv_evalSeries, seriesEquiv_evalSeries, seriesEquiv_evalSeries,
    seriesEquiv_bch, seriesEquiv_var, seriesEquiv_var]
  rfl

open KV.Ass in
/-- The terms of degree zero and one of a power series do not change its coboundary, so that they
can be left out. -/
private theorem exists_X_sq_dvd_coboundary_eq (a : PowerSeries K) :
    ∃ b : PowerSeries K, PowerSeries.X ^ 2 ∣ b ∧
      KV.tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
          evalSeries a (KV.ch (gen 0) (gen 1)) : KV.Ass K (Fin 2)) =
        KV.tr.mk (evalSeries b (gen 0) + evalSeries b (gen 1) -
          evalSeries b (KV.ch (gen 0) (gen 1))) := by
  let b : PowerSeries K := PowerSeries.mk fun n => if n < 2 then 0 else PowerSeries.coeff n a
  have hab : a = b + (PowerSeries.C (PowerSeries.coeff 0 a) +
      PowerSeries.coeff 1 a • PowerSeries.X) := by
    ext n
    rcases n with _ | _ | n <;> simp [b, PowerSeries.coeff_X]
  refine ⟨b, PowerSeries.X_pow_dvd_iff.2 fun m hm => (PowerSeries.coeff_mk _ _).trans (if_pos hm),
    ?_⟩
  have hval {f : KV.Ass K (Fin 2)} (hf : coeff [] f = 0) : evalSeries a f = evalSeries b f +
      (PowerSeries.coeff 0 a • 1 + PowerSeries.coeff 1 a • f) := by
    conv_lhs => rw [hab]
    rw [evalSeries_add, evalSeries_add, evalSeries_C, evalSeries_smul, evalSeries_X hf,
      Algebra.algebraMap_eq_smul_one]
  rw [hval (KV.coeff_nil_of_mem_lie (KV.gen_mem_lie 0)),
    hval (KV.coeff_nil_of_mem_lie (KV.gen_mem_lie 1)), hval (KV.coeff_nil_ch _ _)]
  simp only [map_sub, map_add, map_smul, KV.tr.mk_one, smul_zero,
    KV.tr.mk_ch (KV.gen_mem_lie (K := K) (0 : Fin 2)) (KV.gen_mem_lie 1), smul_add]
  abel

/-- **Solutions.** A tangential derivation solves the generalised Kashiwara–Vergne problem for the
proofs exactly when it solves it officially. -/
theorem isSolution_tderEquiv_iff (u : Canon.TangentialDerivation K 2) :
    KV.IsSolution (tderEquiv u) ↔ Canon.IsKashiwaraVergneSolution u := by
  refine and_congr (hausdorffDefect_eq_zero_iff u).symm ⟨?_, ?_⟩
  · rintro ⟨a, -, ha⟩
    exact ⟨a, ((jacobian_eq_iff u a).2 ha).symm⟩
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, hab⟩ := exists_X_sq_dvd_coboundary_eq a
    exact ⟨b, hb, ((jacobian_eq_iff u a).1 ha.symm).trans hab⟩

/-- **Duflo functions.** The Duflo functions of a solution are the official ones. -/
theorem isDufloFunction_tderEquiv_iff {u : Canon.TangentialDerivation K 2}
    (hu : Canon.IsKashiwaraVergneSolution u) (a : PowerSeries K) :
    KV.IsDufloFunction (tderEquiv u) a ↔ Canon.IsDufloFunction u a := by
  rw [KV.IsDufloFunction, ← jacobian_eq_iff, PowerSeries.X_pow_dvd_iff]
  refine ⟨fun h => ⟨hu, h.1 0 zero_lt_two, h.1 1 one_lt_two, h.2⟩,
    fun h => ⟨fun m hm => ?_, h.2.2.2⟩⟩
  interval_cases m
  exacts [h.2.1, h.2.2.1]

/-- The identity solves no Kashiwara–Vergne problem.  The series `0` is an official Duflo function
of it, but none for the proofs. -/
theorem isDufloFunction_zero_and_not :
    KV.IsDufloFunction (tderEquiv (0 : Canon.TangentialDerivation K 2)) 0 ∧
      ¬ Canon.IsDufloFunction (0 : Canon.TangentialDerivation K 2) 0 := by
  have h0 : tderEquiv (0 : Canon.TangentialDerivation K 2) = 0 := rfl
  refine ⟨⟨dvd_zero _, by simp [h0, KV.jac_zero, KV.Ass.evalSeries_zero]⟩, fun h => ?_⟩
  have h1 := congrArg (KV.Ass.coeff [0, 1]) ((isSolution_tderEquiv_iff 0).2 h.1).1
  rw [h0, KV.coeff_ch_of_length_lt_three (by simp [KV.Ass.coeff_gen])
    (by simp [KV.Ass.coeff_gen]) (by simp)] at h1
  simp [KV.tanExp_zero, KV.Ass.coeff_gen, KV.Ass.coeff_gen_mul] at h1

end Published3.Links.KashiwaraVergne
