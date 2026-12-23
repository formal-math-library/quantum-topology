import Canon.Lemmas.KashiwaraVergne.CocycleWords
import Canon.Lemmas.KashiwaraVergne.MapCoeffBasic

/-!
# Cocycles of cyclic words for the Campbell–Hausdorff differential

For a series `β` in two noncommuting variables, the Campbell–Hausdorff differential is
`β(y, z) - β(ch(x, y), z) + β(x, ch(y, z)) - β(x, y)`, a series in three variables
(`KV.chDeltaTwo`). This file shows that a class `tr β` of cyclic words that is closed for this
differential is the class of `a(x) + a(y) - a(ch(x, y))` for a power series `a` in one variable
(`KV.exists_duflo_of_cocycle`; Alekseev–Torossian, Proposition 2.2). The series `a` is built
degree by degree from the homogeneous case `KV.exists_tr_eq_of_delta_eq_zero`; its terms of
degree `0` and `1` do not contribute to the class (`KV.tr.mk_duflo_sub_terms`), so that `a` can
be taken in `s² K[[s]]`.
-/

open GradedCompletion FreeAlgebra

namespace KV

open Ass

variable {K : Type*} [Field K]

/-! ### Values of power series in one variable -/

/-- The value of a power series without terms of degree at most `n` starts in degree `n + 1`. -/
private theorem evalSeries_mem_degreeGE {X : Type*} {q : PowerSeries K} {n : ℕ}
    (hq : ∀ k ≤ n, PowerSeries.coeff k q = 0) (f : Ass K X) :
    evalSeries q f ∈ degreeGE (gradedPart K X) (n + 1) := by
  rw [mem_degreeGE_iff_coeff]
  intro w hw
  rw [Ass.coeff_evalSeries]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [hq k (by have := Finset.mem_range.1 hk; omega), zero_mul]

/-- A filtered algebra map commutes with the values of power series at series without constant
term. -/
private theorem map_evalSeries {X Y : Type*} {T : Ass K X →ₗ[K] Ass K Y}
    (hT : IsFilteredAlgHom T) (p : PowerSeries K) {f : Ass K X} (hf : coeff [] f = 0) :
    T (evalSeries p f) = evalSeries p (T f) := by
  refine eq_of_forall_sub_mem_degreeGE fun N => ?_
  have h1 : evalSeries p f - ∑ k ∈ Finset.range N, PowerSeries.coeff k p • f ^ k ∈
      degreeGE (gradedPart K X) N :=
    sum_sub_partial_mem_degreeGE (s := fun k => PowerSeries.coeff k p • f ^ k)
      (fun k => Submodule.smul_mem _ _ (pow_mem_degreeGE hf k)) N
  have h2 : evalSeries p (T f) - ∑ k ∈ Finset.range N, PowerSeries.coeff k p • T f ^ k ∈
      degreeGE (gradedPart K Y) N :=
    sum_sub_partial_mem_degreeGE (s := fun k => PowerSeries.coeff k p • T f ^ k)
      (fun k => Submodule.smul_mem _ _ (pow_mem_degreeGE (hT.coeff_nil hf) k)) N
  have h3 := hT.2.2 N _ h1
  rw [map_sub, map_sum] at h3
  simp only [map_smul, hT.map_pow] at h3
  have := Submodule.sub_mem _ h3 h2
  rwa [sub_sub_sub_cancel_right] at this

/-- Powers of two series without constant term that agree up to degree one agree up to the
degree of the exponent. -/
private theorem pow_sub_pow_mem_degreeGE {X : Type*} {u v : Ass K X} (hu : coeff [] u = 0)
    (hv : coeff [] v = 0) (h : u - v ∈ degreeGE (gradedPart K X) 2) (n : ℕ) :
    u ^ n - v ^ n ∈ degreeGE (gradedPart K X) (n + 1) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, sub_self]
    exact Submodule.zero_mem _
  | succ n ih =>
    have e : u ^ (n + 1) - v ^ (n + 1) = u ^ n * (u - v) + (u ^ n - v ^ n) * v := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul]
      abel
    have h1 : u ^ n * (u - v) ∈ degreeGE (gradedPart K X) (n + 2) :=
      Ass.mul_mem_degreeGE (pow_mem_degreeGE hu n) h
    have h2 : (u ^ n - v ^ n) * v ∈ degreeGE (gradedPart K X) (n + 1 + 1) :=
      Ass.mul_mem_degreeGE ih (mem_degreeGE_one_iff.2 hv)
    rw [e]
    exact Submodule.add_mem _ h1 h2

/-! ### The two differentials -/

/-- The differential `deltaTwo` keeps starting degrees. -/
private theorem deltaTwo_mem_degreeGE {f : Ass K (Fin 2)} {d : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin 2)) d) :
    deltaTwo f ∈ degreeGE (gradedPart K (Fin 3)) d := by
  rw [deltaTwo_apply]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (subst_mem_degreeGE _ hf)
    (subst_mem_degreeGE _ hf)) (subst_mem_degreeGE _ hf)) (subst_mem_degreeGE _ hf)

/-- The differential `deltaTwo` preserves the series that are homogeneous of degree `d`. -/
theorem deltaTwo_mem_homPart {f : Ass K (Fin 2)} {d : ℕ}
    (hf : f ∈ homPart K (Fin 2) d) : deltaTwo f ∈ homPart K (Fin 3) d := by
  have hg : ∀ i : Fin 3, (gen i : Ass K (Fin 3)) ∈ homPart K (Fin 3) 1 := gen_mem_homPart
  have key : ∀ b : Fin 2 → Ass K (Fin 3), (∀ x, b x ∈ homPart K (Fin 3) 1) →
      subst b f ∈ homPart K (Fin 3) d := fun b hb => subst_mem_homPart hb hf
  rw [deltaTwo_apply]
  refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (key _ ?_) (key _ ?_))
    (key _ ?_)) (key _ ?_)
  · rw [Fin.forall_fin_two]
    exact ⟨hg 1, hg 2⟩
  · rw [Fin.forall_fin_two]
    exact ⟨Submodule.add_mem _ (hg 0) (hg 1), hg 2⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hg 0, Submodule.add_mem _ (hg 1) (hg 2)⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hg 0, hg 1⟩

variable [CharZero K]

/-- The Campbell–Hausdorff series of two generators is their sum up to terms of degree at
least two. -/
theorem ch_gen_sub_mem_degreeGE_two {X : Type*} (x y : X) :
    ch (gen x) (gen y) - (gen x + gen y) ∈ degreeGE (gradedPart K X) 2 := by
  have hg : ∀ z : X, component (gradedPart K X) 0 (gen z : Ass K X) = 0 := fun z =>
    mem_degreeGE_iff.mp (gen_mem_degreeGE_one z) 0 Nat.one_pos
  rw [mem_degreeGE_iff]
  intro d hd
  interval_cases d
  · rw [map_sub, component_zero_ch, map_add, hg, hg, add_zero, sub_zero]
  · rw [map_sub, component_one_ch, map_add, sub_self]

/-! ### The coboundary of a power series in one variable -/

/-- The series `a(x) + a(y) - a(ch(x, y))` in two variables attached to a power series `a` in
one variable. -/
private noncomputable def duflo (a : PowerSeries K) : Ass K (Fin 2) :=
  evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (ch (gen 0) (gen 1))

private theorem duflo_zero : duflo (0 : PowerSeries K) = 0 := by
  rw [duflo, Ass.evalSeries_zero, Ass.evalSeries_zero, Ass.evalSeries_zero, add_zero, sub_zero]

private theorem duflo_add (a b : PowerSeries K) : duflo (a + b) = duflo a + duflo b := by
  rw [duflo, duflo, duflo, Ass.evalSeries_add, Ass.evalSeries_add, Ass.evalSeries_add]
  abel

/-- The coboundary of a power series without terms of degree at most `n` starts in degree
`n + 1`. -/
private theorem duflo_mem_degreeGE {q : PowerSeries K} {n : ℕ}
    (hq : ∀ k ≤ n, PowerSeries.coeff k q = 0) :
    duflo q ∈ degreeGE (gradedPart K (Fin 2)) (n + 1) :=
  Submodule.sub_mem _ (Submodule.add_mem _ (evalSeries_mem_degreeGE hq _)
    (evalSeries_mem_degreeGE hq _)) (evalSeries_mem_degreeGE hq _)

/-- The coboundary of a power series after a substitution of series without constant term. -/
private theorem subst_duflo {Y : Type*} {u v : Ass K Y} (hu : coeff [] u = 0)
    (hv : coeff [] v = 0) (a : PowerSeries K) :
    subst ![u, v] (duflo a) = evalSeries a u + evalSeries a v - evalSeries a (ch u v) := by
  classical
  have hS := isFilteredAlgHom_subst (![u, v] : Fin 2 → Ass K Y)
  have g0 : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have g1 : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have e0 : subst ![u, v] (gen 0) = u := subst_gen_of_coeff_nil (b := ![u, v]) (x := 0) hu
  have e1 : subst ![u, v] (gen 1) = v := subst_gen_of_coeff_nil (b := ![u, v]) (x := 1) hv
  rw [duflo, map_sub, map_add, map_evalSeries hS a g0, map_evalSeries hS a g1,
    map_evalSeries hS a (coeff_nil_ch _ _), hS.map_ch g0 g1, e0, e1]

/-- The coboundary of a power series is closed for the Campbell–Hausdorff differential, by the
associativity of the Campbell–Hausdorff series. -/
private theorem chDeltaTwo_duflo (a : PowerSeries K) : chDeltaTwo (duflo a) = 0 := by
  classical
  have g : ∀ i : Fin 3, coeff [] (gen i : Ass K (Fin 3)) = 0 := fun i => by simp [coeff_gen]
  rw [chDeltaTwo_apply, subst_duflo (g 1) (g 2), subst_duflo (coeff_nil_ch _ _) (g 2),
    subst_duflo (g 0) (coeff_nil_ch _ _), subst_duflo (g 0) (g 1), ch_assoc]
  abel

/-- The coboundary of the monomial `c X ^ n` is `c (x ^ n + y ^ n - (x + y) ^ n)` up to terms
of degree above `n`. -/
private theorem duflo_monomial_sub_mem_degreeGE (n : ℕ) (c : K) :
    duflo (PowerSeries.monomial n c) - c • (gen 0 ^ n + gen 1 ^ n - (gen 0 + gen 1) ^ n) ∈
      degreeGE (gradedPart K (Fin 2)) (n + 1) := by
  classical
  have g0 : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have g1 : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have g01 : coeff [] (gen 0 + gen 1 : Ass K (Fin 2)) = 0 := by rw [map_add, g0, g1, add_zero]
  have h := pow_sub_pow_mem_degreeGE (coeff_nil_ch (gen 0) (gen 1)) g01
    (ch_gen_sub_mem_degreeGE_two 0 1) n
  have e : duflo (PowerSeries.monomial n c) -
      c • (gen 0 ^ n + gen 1 ^ n - (gen 0 + gen 1) ^ n) =
        -(c • (ch (gen 0) (gen 1) ^ n - (gen 0 + gen 1) ^ n)) := by
    rw [duflo, Ass.evalSeries_monomial g0, Ass.evalSeries_monomial g1,
      Ass.evalSeries_monomial (coeff_nil_ch _ _), smul_sub, smul_sub, smul_add]
    abel
  rw [e]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ c h)

/-! ### The Campbell–Hausdorff differential -/

/-- The Campbell–Hausdorff differential sends the span of `1` and the commutators into
itself. -/
theorem mk_chDeltaTwo_eq_zero {f : Ass K (Fin 2)} (h : tr.mk f = 0) :
    tr.mk (chDeltaTwo f) = 0 := by
  have key : ∀ b : Fin 2 → Ass K (Fin 3), tr.mk (subst b f) = 0 := fun b => by
    obtain ⟨S, hS⟩ := tr.exists_subst_lift (K := K) b
    rw [← hS, h, map_zero]
  rw [chDeltaTwo_apply, map_sub, map_add, map_sub, key, key, key, key, sub_zero, add_zero,
    sub_zero]

/-- On the series that start in degree `n + 1`, the Campbell–Hausdorff differential and the
differential `deltaTwo` agree up to terms of degree at least `n + 2`. -/
theorem chDeltaTwo_sub_deltaTwo_mem_degreeGE {f : Ass K (Fin 2)} {n : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin 2)) (n + 1)) :
    chDeltaTwo f - deltaTwo f ∈ degreeGE (gradedPart K (Fin 3)) (n + 2) := by
  classical
  have h1 : subst ![ch (gen 0) (gen 1), gen 2] f - subst ![gen 0 + gen 1, gen 2] f ∈
      degreeGE (gradedPart K (Fin 3)) (n + 2) := by
    refine subst_sub_subst_mem_degreeGE ?_ ?_ ?_ hf
    · rw [Fin.forall_fin_two]
      exact ⟨coeff_nil_ch _ _, by simp [coeff_gen]⟩
    · rw [Fin.forall_fin_two]
      exact ⟨by simp [coeff_gen], by simp [coeff_gen]⟩
    · rw [Fin.forall_fin_two]
      exact ⟨ch_gen_sub_mem_degreeGE_two 0 1, by simp⟩
  have h2 : subst ![gen 0, ch (gen 1) (gen 2)] f - subst ![gen 0, gen 1 + gen 2] f ∈
      degreeGE (gradedPart K (Fin 3)) (n + 2) := by
    refine subst_sub_subst_mem_degreeGE ?_ ?_ ?_ hf
    · rw [Fin.forall_fin_two]
      exact ⟨by simp [coeff_gen], coeff_nil_ch _ _⟩
    · rw [Fin.forall_fin_two]
      exact ⟨by simp [coeff_gen], by simp [coeff_gen]⟩
    · rw [Fin.forall_fin_two]
      exact ⟨by simp, ch_gen_sub_mem_degreeGE_two 1 2⟩
  have e : chDeltaTwo f - deltaTwo f =
      (subst ![gen 0, ch (gen 1) (gen 2)] f - subst ![gen 0, gen 1 + gen 2] f) -
        (subst ![ch (gen 0) (gen 1), gen 2] f - subst ![gen 0 + gen 1, gen 2] f) := by
    rw [chDeltaTwo_apply, deltaTwo_apply]
    abel
  rw [e]
  exact Submodule.sub_mem _ h2 h1

/-! ### The construction degree by degree -/

/-- One step of the construction: a representative `a(x) + a(y) - a(ch(x, y)) + R` of a closed
class with `R` starting in degree `n + 1` is improved to one with a remainder starting in
degree `n + 2`, by adding a monomial of degree `n + 1` to `a`. -/
private theorem exists_duflo_step {β : Ass K (Fin 2)} (hβ : tr.mk (chDeltaTwo β) = 0) (n : ℕ)
    (p : PowerSeries K) (R : Ass K (Fin 2)) (hR : R ∈ degreeGE (gradedPart K (Fin 2)) (n + 1))
    (h : tr.mk β = tr.mk (duflo p + R)) :
    ∃ (c : K) (R' : Ass K (Fin 2)), R' ∈ degreeGE (gradedPart K (Fin 2)) (n + 2) ∧
      tr.mk β = tr.mk (duflo (p + PowerSeries.monomial (n + 1) c) + R') := by
  -- the remainder is closed for the Campbell–Hausdorff differential
  have h1 : tr.mk (chDeltaTwo R) = 0 := by
    have h0 : tr.mk (β - (duflo p + R)) = 0 := by rw [map_sub, h, sub_self]
    have := mk_chDeltaTwo_eq_zero h0
    rwa [map_sub, map_add, chDeltaTwo_duflo, zero_add, map_sub, hβ, zero_sub, neg_eq_zero]
      at this
  -- its part of degree `n + 1` is closed for the differential `deltaTwo`
  have hf : homComp (n + 1) R ∈ homPart K (Fin 2) (n + 1) := homComp_mem_homPart _ _
  have hsub : R - homComp (n + 1) R ∈ degreeGE (gradedPart K (Fin 2)) (n + 2) :=
    sub_homComp_mem_degreeGE hR
  have h2 : tr.mk (deltaTwo (homComp (n + 1) R)) = 0 := by
    refine tr.mk_eq_zero_of_mem_homPart (deltaTwo_mem_homPart hf)
      (g := deltaTwo (homComp (n + 1) R) - chDeltaTwo R) ?_ ?_
    · have e : deltaTwo (homComp (n + 1) R) - chDeltaTwo R =
          -(chDeltaTwo R - deltaTwo R) - deltaTwo (R - homComp (n + 1) R) := by
        rw [map_sub]
        abel
      rw [e]
      exact Submodule.sub_mem _ (Submodule.neg_mem _ (chDeltaTwo_sub_deltaTwo_mem_degreeGE hR))
        (deltaTwo_mem_degreeGE hsub)
    · rw [map_sub, h1, sub_zero]
  rw [deltaTwo_apply] at h2
  obtain ⟨c, hc⟩ := exists_tr_eq_of_delta_eq_zero hf h2
  refine ⟨c, R - homComp (n + 1) R +
    (c • (gen 0 ^ (n + 1) + gen 1 ^ (n + 1) - (gen 0 + gen 1) ^ (n + 1)) -
      duflo (PowerSeries.monomial (n + 1) c)), ?_, ?_⟩
  · refine Submodule.add_mem _ hsub ?_
    have := Submodule.neg_mem _ (duflo_monomial_sub_mem_degreeGE (n + 1) c)
    rwa [neg_sub] at this
  · have e : duflo (p + PowerSeries.monomial (n + 1) c) + (R - homComp (n + 1) R +
        (c • (gen 0 ^ (n + 1) + gen 1 ^ (n + 1) - (gen 0 + gen 1) ^ (n + 1)) -
          duflo (PowerSeries.monomial (n + 1) c))) =
        duflo p + R - homComp (n + 1) R +
          c • (gen 0 ^ (n + 1) + gen 1 ^ (n + 1) - (gen 0 + gen 1) ^ (n + 1)) := by
      rw [duflo_add]
      abel
    rw [e, map_add, map_sub, ← h, ← hc, sub_add_cancel]

/-- An element `tr β` of `tr_2` with
`β(y, z) - β(ch(x, y), z) + β(x, ch(y, z)) - β(x, y) = 0` in `tr_3` is
`tr (a(x) + a(y) - a(ch(x, y)))` for a power series `a`, built degree by degree. -/
private theorem exists_duflo_of_cocycle_aux {β : Ass K (Fin 2)}
    (h : tr.mk (subst ![gen 1, gen 2] β - subst ![ch (gen 0) (gen 1), gen 2] β +
      subst ![gen 0, ch (gen 1) (gen 2)] β - subst ![gen 0, gen 1] β : Ass K (Fin 3)) = 0) :
    ∃ a : PowerSeries K, tr.mk β =
      tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (ch (gen 0) (gen 1))) := by
  have hβ : tr.mk (chDeltaTwo β) = 0 := h
  -- the sequence of approximations
  choose! cf Rf hstep using exists_duflo_step hβ
  let R₀ : Ass K (Fin 2) := β - algebraMap K (Ass K (Fin 2)) (coeff [] β)
  let seq : ℕ → PowerSeries K × Ass K (Fin 2) := fun n =>
    Nat.rec (0, R₀) (fun n s => (s.1 + PowerSeries.monomial (n + 1) (cf n s.1 s.2),
      Rf n s.1 s.2)) n
  have hsucc : ∀ n, seq (n + 1) =
      ((seq n).1 + PowerSeries.monomial (n + 1) (cf n (seq n).1 (seq n).2),
        Rf n (seq n).1 (seq n).2) := fun n => rfl
  have hseq : ∀ n, (seq n).2 ∈ degreeGE (gradedPart K (Fin 2)) (n + 1) ∧
      tr.mk β = tr.mk (duflo (seq n).1 + (seq n).2) := by
    intro n
    induction n with
    | zero =>
      refine ⟨sub_algebraMap_coeff_nil_mem β, ?_⟩
      change tr.mk β = tr.mk (duflo 0 + (β - algebraMap K (Ass K (Fin 2)) (coeff [] β)))
      rw [duflo_zero, zero_add, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, tr.mk_one,
        smul_zero, sub_zero]
    | succ n ih =>
      rw [hsucc]
      exact hstep n _ _ ih.1 ih.2
  -- the coefficients of the approximations are eventually constant
  have hcoeff : ∀ n k, k ≤ n → PowerSeries.coeff k (seq n).1 = PowerSeries.coeff k (seq k).1 := by
    intro n k hk
    induction n, hk using Nat.le_induction with
    | base => rfl
    | succ n hkn ih =>
      rw [hsucc, map_add, PowerSeries.coeff_monomial, if_neg (by omega), add_zero, ih]
  -- the limit
  refine ⟨PowerSeries.mk fun k => PowerSeries.coeff k (seq k).1, ?_⟩
  change tr.mk β = tr.mk (duflo (PowerSeries.mk fun k => PowerSeries.coeff k (seq k).1))
  set a : PowerSeries K := PowerSeries.mk fun k => PowerSeries.coeff k (seq k).1 with ha
  rw [← sub_eq_zero, ← map_sub]
  refine tr.mk_eq_zero_of_forall_exists_mem_degreeGE fun N => ?_
  have hq : ∀ k ≤ N, PowerSeries.coeff k (a - (seq N).1) = 0 := fun k hk => by
    rw [map_sub, ha, PowerSeries.coeff_mk, hcoeff N k hk, sub_self]
  have hd : duflo a = duflo (seq N).1 + duflo (a - (seq N).1) := by
    rw [← duflo_add, add_sub_cancel]
  refine ⟨(seq N).2 - duflo (a - (seq N).1), ?_, ?_⟩
  · exact degreeGE_antitone (Nat.le_succ N)
      (Submodule.sub_mem _ (hseq N).1 (duflo_mem_degreeGE hq))
  · rw [map_sub, (hseq N).2, hd, ← map_sub]
    congr 1
    abel

/-! ### The normalisation of the series -/

omit [CharZero K] in
/-- A power series without its terms of degree `0` and `1` lies in `s² K[[s]]`. -/
theorem X_sq_dvd_sub_terms (a : PowerSeries K) :
    PowerSeries.X ^ 2 ∣
      a - PowerSeries.C (PowerSeries.coeff 0 a) - PowerSeries.coeff 1 a • PowerSeries.X := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  interval_cases m
  · simp
  · simp [PowerSeries.coeff_X]

/-- The terms of degree `0` and `1` of a power series `a` do not contribute to the class of
`a(x) + a(y) - a(ch(x, y))` in `tr_2`: the map `tr` kills the constants, and the class of
`ch(x, y)` is the class of `x + y`. -/
theorem tr.mk_duflo_sub_terms (a : PowerSeries K) :
    tr.mk (evalSeries (a - PowerSeries.C (PowerSeries.coeff 0 a) -
          PowerSeries.coeff 1 a • PowerSeries.X) (gen 0) +
        evalSeries (a - PowerSeries.C (PowerSeries.coeff 0 a) -
          PowerSeries.coeff 1 a • PowerSeries.X) (gen 1) -
        evalSeries (a - PowerSeries.C (PowerSeries.coeff 0 a) -
          PowerSeries.coeff 1 a • PowerSeries.X) (ch (gen 0) (gen 1)) : Ass K (Fin 2)) =
      tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) -
        evalSeries a (ch (gen 0) (gen 1))) := by
  have hx : coeff [] (gen 0 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hy : coeff [] (gen 1 : Ass K (Fin 2)) = 0 := by simp [coeff_gen]
  have hch : tr.mk (ch (gen 0) (gen 1) : Ass K (Fin 2)) = tr.mk (gen 0 + gen 1) :=
    tr.mk_ch (gen_mem_lie 0) (gen_mem_lie 1)
  set p : PowerSeries K := a - PowerSeries.C (PowerSeries.coeff 0 a) -
    PowerSeries.coeff 1 a • PowerSeries.X with hp
  have e : a = p + PowerSeries.coeff 1 a • PowerSeries.X +
      PowerSeries.C (PowerSeries.coeff 0 a) := by
    rw [hp, sub_add_cancel, sub_add_cancel]
  have he : ∀ f : Ass K (Fin 2), coeff [] f = 0 → evalSeries a f =
      evalSeries p f + PowerSeries.coeff 1 a • f +
        PowerSeries.coeff 0 a • (1 : Ass K (Fin 2)) := fun f hf => by
    conv_lhs => rw [e]
    rw [Ass.evalSeries_add, Ass.evalSeries_add, Ass.evalSeries_smul, Ass.evalSeries_X hf,
      Ass.evalSeries_C, Algebra.algebraMap_eq_smul_one]
  rw [he _ hx, he _ hy, he _ (coeff_nil_ch _ _)]
  simp only [map_add, map_sub, map_smul, tr.mk_one, smul_zero, add_zero, hch, smul_add]
  abel

/-- Proposition 2.2 for `tr`: an element `tr β` of `tr_2` with
`β(y, z) - β(ch(x, y), z) + β(x, ch(y, z)) - β(x, y) = 0` in `tr_3` is
`tr (a(x) + a(y) - a(ch(x, y)))` for a power series `a` in `s² K[[s]]`. -/
theorem exists_duflo_of_cocycle {β : Ass K (Fin 2)}
    (h : tr.mk (subst ![gen 1, gen 2] β - subst ![ch (gen 0) (gen 1), gen 2] β +
      subst ![gen 0, ch (gen 1) (gen 2)] β - subst ![gen 0, gen 1] β : Ass K (Fin 3)) = 0) :
    ∃ a : PowerSeries K, PowerSeries.X ^ 2 ∣ a ∧ tr.mk β =
      tr.mk (evalSeries a (gen 0) + evalSeries a (gen 1) - evalSeries a (ch (gen 0) (gen 1))) := by
  obtain ⟨a, ha⟩ := exists_duflo_of_cocycle_aux h
  exact ⟨_, X_sq_dvd_sub_terms a, ha.trans (tr.mk_duflo_sub_terms a).symm⟩

end KV
