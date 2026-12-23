/-
Values of cabling maps at one box and at a row of two boxes.
-/
import Canon.Lemmas.FurtherTheory.IteratedJones.CableDegree
import Canon.Lemmas.FurtherTheory.IteratedJones.StableSquare

/-!
# Values of the cabling maps

The map `f ↦ ĝ(f(X)) 1` of a word `g` in `τ₊` and `τ₋`, with its value at `(1, t, …, t^(N-1))`, for
the word of the trefoil, alone and after that of the pair `(2, 1)`.

## Main results

* `FurtherTheory.IteratedJones.evalPow_trefoil`: the trefoil at one box.
* `FurtherTheory.IteratedJones.evalPow_cable`: its `(2, 13)`-cable at one box.
* `FurtherTheory.IteratedJones.evalPow_trefoil_row`: the trefoil at a row of two boxes, for `GL₂`.
* `FurtherTheory.IteratedJones.wordAction_minus_comp`: `τ₋` after a word.
-/

noncomputable section

open DAHA.TypeA

namespace FurtherTheory.IteratedJones

variable {K : Type*} [Field K] {n : ℕ} {q v c : Kˣ}

/-- The symmetrisation of `X_1` is `1 - t` times the sum of the variables. -/
theorem symmetrizeFrom_laurentVar (v : Kˣ) :
    symmetrizeFrom v 0 n (laurentVar K n 0) = (1 - (v : K) ^ 2) • variableSum K n := by
  have h : ∀ k ≤ n, ((v ^ k : Kˣ) : K) •
      (Words.down (fun j => heckeUnit (n := n) v (0 + j)) k).val (laurentVar K n 0) =
        laurentVar K n k := fun k => by
    induction k with
    | zero => intro _; simp [Words.down]
    | succ k ih =>
      intro hk
      have e := demazureLusztig_smul_eps v (⟨k, by omega⟩ : Fin n)
      rw [Words.down, Units.val_mul, Module.End.mul_apply, zero_add,
        heckeUnit_apply v (by omega : k < n), pow_succ', Units.val_mul, mul_smul, ← map_smul,
        ih (by omega), ← map_smul]
      have e1 : laurentVar K n k = mon (eps (⟨k, by omega⟩ : Fin n).castSucc) :=
        laurentVar_val (⟨k, by omega⟩ : Fin n).castSucc
      have e2 : laurentVar K n (k + 1) = mon (eps (⟨k, by omega⟩ : Fin n).succ) :=
        laurentVar_val (⟨k, by omega⟩ : Fin n).succ
      rw [e1, e2, ← e]
  rw [symmetrizeFrom_apply, variableSum, Nat.sub_zero, Finset.sum_range]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (h j (Nat.le_of_lt_succ j.2)).trans (laurentVar_val j)

/-- The first variable goes to `X_1`. -/
theorem scaledOfLaurent_laurentVar_zero :
    scaledOfLaurent (laurentVar K n 0) =
      ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) := by
  rw [← Fin.val_zero (n + 1), laurentVar_val, ofLaurent_mon_eps, x, Fin.val_zero, Words.lift_zero]

/-- `X_1` acts as the first variable. -/
theorem polynomialRep_xUnit (f : Laurent K n) :
    scaledRep n q 1 v ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) f =
      laurentVar K n 0 * f := by
  rw [← scaledOfLaurent_laurentVar_zero, polynomialRep_ofLaurent]

/-- The word of `(2, 1)` at `X_1`. -/
theorem scalarTauWord_two_one :
    scalarTauWord n q 1 v c (FreeGroup.of 0 * FreeGroup.of 1)
        ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) =
      letterProd ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
        ((y 0 : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) [true, false, true] := by
  have hone := scalarTauWord_letterProd (n := n) (q := q) (e := 1) (v := v) (c := c) [true]
  have htwo := scalarTauWord_letterProd (n := n) (q := q) (e := 1) (v := v) (c := c) [false, true]
  simp only [minusLetters, plusLetters, letterProd] at hone htwo
  simp only [map_mul, AlgEquiv.mul_apply]
  have hx : ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) =
      ([true].map fun l => if l then ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
        else ((y 0 : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)).prod := by simp
  conv_lhs => rw [hx]
  rw [hone.2, map_smul, htwo.1, smul_smul, ← Units.val_mul, letterProd]
  simp

/-- The action of the product of a word at `1`. -/
theorem scaledRep_letterProd_apply_one (w : List Bool) :
    scaledRep n q 1 v (letterProd ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
        ((y 0 : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v) (w ++ [true])) 1 =
      (((q⁻¹ ^ (pairCount w + w.count false) * (v ^ (n * w.count false))⁻¹ : Kˣ)) : K) •
        (laurentVar K n 0 * realize n q v (stableRun w)) := by
  rw [letterProd_append_true, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
    (polynomialRep_letterProd n q 1 v w).1, map_smul, smul_smul, polynomialRep_xUnit]
  congr 1
  rw [one_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_assoc, ← pow_add, add_comm]

/-- The action of a word. -/
theorem wordAction_apply (g : FreeGroup (Fin 2)) (w f : Laurent K n) :
    wordAction q v c g w f =
      scaledRep n q 1 v (scalarTauWord n q 1 v c g (scaledOfLaurent f)) w :=
  rfl

/-- The cabling map of `(2, 1)` at `X_1`. -/
theorem wordAction_two_one_var :
    wordAction q v c (FreeGroup.of 0 * FreeGroup.of 1) 1 (laurentVar K n 0) =
      ((q⁻¹ * (v ^ n)⁻¹ : Kˣ) : K) • laurentVar K n 0 ^ 2 := by
  have hr : realize n q v (stableRun [true, false]) = laurentVar K n 0 := by
    show realize n q v (Polynomial.X * stableY 1) = _
    rw [stableY_one, mul_one, (realize_coef n q v).2.2]
  rw [wordAction_apply, scaledOfLaurent_laurentVar_zero, scalarTauWord_two_one,
    show [true, false, true] = [true, false] ++ [true] from rfl, scaledRep_letterProd_apply_one,
    hr, sq]
  simp [pairCount]

/-- The cabling map of `(2, 1)` at the sum of the variables. -/
theorem wordAction_two_one :
    (1 - (v : K) ^ 2) • wordAction q v c (FreeGroup.of 0 * FreeGroup.of 1) 1 (variableSum K n) =
      ((q⁻¹ * (v ^ n)⁻¹ : Kˣ) : K) • symmetrizeFrom v 0 n (laurentVar K n 0 ^ 2) := by
  rw [← map_smul, ← symmetrizeFrom_laurentVar, ← wordAction_symmetrizeFrom _ (fun i => map_one _),
    wordAction_two_one_var, map_smul]

/-- The cabling map of the trefoil at the square of `X_1`. -/
theorem wordAction_trefoil_sq :
    wordAction q v c trefoilWord 1 (laurentVar K n 0 ^ 2) =
      scaledRep n q 1 v (letterProd ((xUnit : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
        ((y 0 : (ScaledAlgebra n q 1 v)ˣ) : ScaledAlgebra n q 1 v)
        ([true, false, true, false, true, true, false, true, false] ++ [true])) 1 := by
  rw [wordAction_apply, map_pow, map_pow, scaledOfLaurent_laurentVar_zero,
    scalarTauWord_trefoil_xUnit, sq]
  simp [letterProd, mul_assoc]

/-- The value at `(1, t, …, t^(N-1))` in terms of that at the centred point. -/
theorem evalPow_eq_smul_evalRho {f : Laurent K n} {d : ℤ} (hf : f ∈ degreePart K n d) :
    evalPow v f = ((v ^ ((n : ℤ) * d) : Kˣ) : K) * evalRho v f := by
  rw [evalRho_eq_smul_evalPow v hf, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel,
    zpow_zero, Units.val_one, one_mul]

/-- The sum of the variables is homogeneous of degree one. -/
theorem variableSum_mem_degreePart : variableSum K n ∈ degreePart K n 1 :=
  Submodule.sum_mem _ fun j _ => mon_mem_degreePart (by simp [eps])

/-- The constant polynomial has degree zero. -/
theorem one_mem_degreePart : (1 : Laurent K n) ∈ degreePart K n 0 :=
  mon_zero (K := K) (n := n) ▸ mon_mem_degreePart (by simp)

/-- The value of the sum of the variables. -/
theorem evalPow_variableSum :
    evalPow v (variableSum K n) = ∑ j ∈ Finset.range (n + 1), ((v : K) ^ 2) ^ j := by
  rw [Finset.sum_range]
  simp [variableSum, evalPow_single, mon, eps, Pi.single_apply, mul_comm, ← pow_mul, zpow_mul]

/-- **The trefoil** at one box. -/
theorem evalPow_trefoil (hv : (v : K) ^ 2 ≠ 1) :
    evalPow v (wordAction q v c trefoilWord 1 (variableSum K n)) =
      ((q⁻¹ ^ 3 * v⁻¹ ^ (2 * n) : Kˣ) : K) * (∑ j ∈ Finset.range (n + 1), ((v : K) ^ 2) ^ j) *
        (1 + (q : K) * (v : K) ^ 2 - (q : K) * ((v : K) ^ 2) ^ (n + 1)) := by
  have hd := wordAction_mem_degreePart (q := q) (v := v) c trefoilWord
    (variableSum_mem_degreePart (K := K) (n := n)) one_mem_degreePart
  rw [modularImage_trefoilWord] at hd
  have h : evalRho v (wordAction q v c trefoilWord 1 (variableSum K n)) = _ :=
    evaluation_trefoil_variableSum (n := n) (q := q) (e := 1) (c := c) hv
  have he : v ^ ((n : ℤ) * 3) * v ^ (-((n : ℤ) * 1)) * v ^ (-(4 * n : ℤ)) = v⁻¹ ^ (2 * n) := by
    rw [← zpow_add, ← zpow_add, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    push_cast
    ring
  rw [evalPow_eq_smul_evalRho hd, h, evalRho_eq_smul_evalPow v variableSum_mem_degreePart,
    evalPow_variableSum, ← he]
  simp
  ring

/-- The value of the trefoil at a symmetrisation of the square of `X_1`. -/
theorem evalRho_trefoil_sq (hv : (v : K) ^ 2 ≠ 1) :
    evalRho v (wordAction q v c trefoilWord 1 (symmetrizeFrom v 0 n (laurentVar K n 0 ^ 2))) =
      (1 - ((v : K) ^ 2) ^ (n + 1)) * (((q⁻¹ ^ 12 * v⁻¹ ^ (10 * n) : Kˣ) : K) *
        trefoilCable (q : K) ((v : K) ^ 2) (((v : K) ^ 2) ^ (n + 1))) := by
  rw [← wordAction_symmetrizeFrom _ (fun i => map_one _), evalRho_symmetrizeFrom hv n.zero_le,
    wordAction_trefoil_sq, Nat.sub_zero]
  refine congrArg _ ((evaluation_letterProd n q 1 v _).trans ?_)
  rw [eval_stableWord_trefoil_square]
  congr 2
  have e1 : pairCount [true, false, true, false, true, true, false, true, false] +
      List.count false [true, false, true, false, true, true, false, true, false] = 12 := rfl
  rw [e1, one_mul, zpow_neg, inv_pow v, ← zpow_natCast v]
  congr 3
  simp
  ring

/-- **The cable of the trefoil** at one box. -/
theorem evalPow_cable (hv : (v : K) ^ 2 ≠ 1) :
    evalPow v (wordAction q v c trefoilWord 1
        (wordAction q v c (FreeGroup.of 0 * FreeGroup.of 1) 1 (variableSum K n))) =
      ((q⁻¹ ^ 13 * v⁻¹ ^ (5 * n) : Kˣ) : K) * (∑ j ∈ Finset.range (n + 1), ((v : K) ^ 2) ^ j) *
        trefoilCable (q : K) ((v : K) ^ 2) (((v : K) ^ 2) ^ (n + 1)) := by
  have hd := wordAction_mem_degreePart (q := q) (v := v) c trefoilWord
    (wordAction_mem_degreePart (q := q) (v := v) c (FreeGroup.of 0 * FreeGroup.of 1)
      (variableSum_mem_degreePart (K := K) (n := n)) one_mem_degreePart) one_mem_degreePart
  rw [modularImage_trefoilWord, show (modularImage (FreeGroup.of 0 * FreeGroup.of 1)).1 0 0 = 2 by
    decide] at hd
  have h0 : 1 - (v : K) ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
  have h := congrArg (fun f => evalRho v (wordAction q v c trefoilWord 1 f))
    (wordAction_two_one (n := n) (q := q) (v := v) (c := c))
  simp only [map_smul, evalRho_trefoil_sq hv, smul_eq_mul,
    ← mul_neg_geom_sum ((v : K) ^ 2) (n + 1)] at h
  rw [mul_assoc (1 - (v : K) ^ 2), mul_left_comm _ (1 - (v : K) ^ 2)] at h
  have he : v ^ ((n : ℤ) * 6) * (q⁻¹ * (v ^ n)⁻¹) * (q⁻¹ ^ 12 * v⁻¹ ^ (10 * n)) =
      q⁻¹ ^ 13 * v⁻¹ ^ (5 * n) := by
    have e : v ^ ((n : ℤ) * 6) * (v ^ n)⁻¹ * v⁻¹ ^ (10 * n) = v⁻¹ ^ (5 * n) := by
      rw [inv_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg,
        ← zpow_neg, ← zpow_add, ← zpow_add]
      congr 1
      push_cast
      ring
    rw [← e, show q⁻¹ ^ 13 = q⁻¹ * q⁻¹ ^ 12 from pow_succ' _ _]
    ac_rfl
  rw [evalPow_eq_smul_evalRho hd, mul_left_cancel₀ h0 h, ← he]
  simp only [Units.val_mul]
  norm_num
  ring

/-- The symmetrisation of the square of the first of two variables. -/
theorem symmetrizeFrom_sq (v : Kˣ) :
    symmetrizeFrom v 0 1 (laurentVar K 1 0 ^ 2) = (1 - (v : K) ^ 2) • ((mon ![2, 0] + mon ![0, 2] :
      Laurent K 1) + (1 - (v : K) ^ 2) • mon ![1, 1]) := by
  let T := heckeUnit (K := K) (n := 1) v 0
  have h0 : (0 : ℕ) < 1 := one_pos
  have hX : laurentVar K 1 0 = mon (eps (Fin.castSucc (0 : Fin 1))) := laurentVar_val 0
  have h1 : T.val (laurentVar K 1 0) = (v : K)⁻¹ • mon (eps (Fin.succ (0 : Fin 1))) := by
    rw [eq_inv_smul_iff₀ v.ne_zero, ← map_smul, heckeUnit_apply v h0, hX]
    exact demazureLusztig_smul_eps v 0
  have h2 : T.val (laurentVar K 1 0 * laurentVar K 1 0) = mon (eps (Fin.succ (0 : Fin 1))) *
      ((v : K)⁻¹ • mon (eps (Fin.succ (0 : Fin 1))) - ((v : K) - ↑v⁻¹) • laurentVar K 1 0) := by
    have h := demazureLusztig_eps v 0 (T⁻¹.val (laurentVar K 1 0))
    have hT : demazureLusztig v (0 : Fin 1) (T⁻¹.val (laurentVar K 1 0)) = laurentVar K 1 0 := by
      rw [← Fin.mk_zero', ← heckeUnit_apply v h0, ← Module.End.mul_apply, Units.mul_inv,
        Module.End.one_apply]
    rw [hT, ← hX] at h
    rw [heckeUnit_apply v h0]
    refine h.trans ?_
    rw [heckeUnit_inv_apply v h0, ← heckeUnit_apply v h0, h1]
  have e1 : laurentVar K 1 0 = mon ![1, 0] := by
    rw [hX]
    congr 1
    funext j
    fin_cases j <;> simp [eps]
  have e2 : (mon (eps (Fin.succ (0 : Fin 1))) : Laurent K 1) = mon ![0, 1] := by
    congr 1
    funext j
    fin_cases j <;> simp [eps]
  have m1 : (mon ![1, 0] * mon ![1, 0] : Laurent K 1) = mon ![2, 0] := by simp [mon_mul]
  have m2 : (mon ![0, 1] * mon ![0, 1] : Laurent K 1) = mon ![0, 2] := by simp [mon_mul]
  have m3 : (mon ![0, 1] * mon ![1, 0] : Laurent K 1) = mon ![1, 1] := by simp [mon_mul]
  have hd : Words.down (fun j => heckeUnit (K := K) (n := 1) v (0 + j)) 1 = T := by
    simp [Words.down, T]
  rw [symmetrizeFrom_apply, Nat.sub_zero, Finset.sum_range_succ, Finset.sum_range_one, hd,
    pow_two (laurentVar K 1 0), h2, e1, e2, mul_sub, mul_smul_comm, mul_smul_comm, m1, m2, m3]
  simp only [Words.down, pow_zero, Units.val_one, one_smul, Module.End.one_apply, pow_one, smul_sub,
    smul_smul]
  have hv : (v : K) ≠ 0 := v.ne_zero
  rw [mul_inv_cancel₀ hv, one_smul, show (v : K) * (v - ↑v⁻¹) = -(1 - (v : K) ^ 2) by
    rw [Units.val_inv_eq_inv_val]; field_simp; ring, neg_smul, sub_neg_eq_add, add_assoc]

/-- **The trefoil at a row of two boxes** for `GL₂`. -/
theorem evalPow_trefoil_row (r : Kˣ) (hv : (v : K) ^ 2 ≠ 1) (h : 1 - (r : K) ^ 2 * (v : K) ^ 2 ≠ 0)
    {q t k : K} (hq : q = (r : K) ^ 2) (ht : t = (v : K) ^ 2)
    (hk : k = (1 + q) * (1 - t) / (1 - q * t)) :
    evalPow v (wordAction (r ^ 2) v r trefoilWord 1
        (mon ![2, 0] + mon ![0, 2] + k • mon ![1, 1] : Laurent K 1)) =
      ((r⁻¹ ^ 24 * v⁻¹ ^ 4 : Kˣ) : K) * (1 + t ^ 2 + k * t) *
        (1 + q ^ 2 * t + q ^ 3 * t + q ^ 4 * t ^ 2 -
          t ^ 2 * (q ^ 2 + q ^ 3 + q ^ 4 * t + q ^ 5 * t) + t ^ 4 * q ^ 5) := by
  have hc : (![1, 1] : Exponent 1) = fun _ => 1 := by
    funext j
    fin_cases j <;> rfl
  have hdeg : (mon ![2, 0] + mon ![0, 2] + k • mon ![1, 1] : Laurent K 1) ∈ degreePart K 1 2 :=
    add_mem (add_mem (mon_mem_degreePart (by simp)) (mon_mem_degreePart (by simp)))
      (Submodule.smul_mem _ _ (mon_mem_degreePart (by simp)))
  have hd := wordAction_mem_degreePart (q := r ^ 2) (v := v) r trefoilWord hdeg one_mem_degreePart
  rw [modularImage_trefoilWord] at hd
  have h0 : 1 - t ≠ 0 := ht ▸ sub_ne_zero.2 (Ne.symm hv)
  have h1 : 1 - q * t ≠ 0 := by rwa [hq, ht]
  have hP : (1 - t) • (mon ![2, 0] + mon ![0, 2] + k • mon ![1, 1] : Laurent K 1) =
      symmetrizeFrom v 0 1 (laurentVar K 1 0 ^ 2) + ((1 - t) * (k - (1 - t))) • mon ![1, 1] := by
    rw [symmetrizeFrom_sq, ← ht, mul_smul, ← smul_add, add_assoc _ ((1 - t) • _), ← add_smul,
      add_sub_cancel]
  generalize (mon ![2, 0] + mon ![0, 2] + k • mon ![1, 1] : Laurent K 1) = P at hP hd ⊢
  have hm : evalRho v (wordAction (r ^ 2) v r trefoilWord 1 (mon ![1, 1] : Laurent K 1)) =
      ((r⁻¹ ^ 12 : Kˣ) : K) := by
    have e := polynomialRep_trefoil_product (K := K) (n := 1) (r := r) (v := v)
    rw [hc]
    refine (congrArg (evalRho v) e).trans ?_
    rw [map_smul, evalRho_constMon, smul_eq_mul, mul_one, inv_pow, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_neg]
    norm_num
  have hs := congrArg (fun f => evalRho v (wordAction (r ^ 2) v r trefoilWord 1 f)) hP
  simp only [map_smul, map_add, smul_eq_mul, evalRho_trefoil_sq hv, hm] at hs
  rw [Units.val_pow_eq_pow_val r, ← hq, ← ht] at hs
  have he : (((r ^ 2)⁻¹ ^ 12 * v⁻¹ ^ (10 * 1) : Kˣ) : K) * (v ^ 6 : Kˣ) =
      ((r⁻¹ ^ 24 * v⁻¹ ^ 4 : Kˣ) : K) := by
    rw [← Units.val_mul]
    congr 1
    group
  have he' : ((r⁻¹ ^ 12 : Kˣ) : K) * (v ^ 6 : Kˣ) =
      ((r⁻¹ ^ 24 * v⁻¹ ^ 4 : Kˣ) : K) * (q ^ 6 * t ^ 5) := by
    have h : (r⁻¹ ^ 12 * v ^ 6 : Kˣ) = r⁻¹ ^ 24 * v⁻¹ ^ 4 * ((r ^ 2) ^ 6 * (v ^ 2) ^ 5) := by
      rw [mul_mul_mul_comm]
      group
    rw [hq, ht, ← Units.val_mul, h]
    simp
  have key : (1 - t ^ (1 + 1)) * trefoilCable q t (t ^ (1 + 1)) +
      (1 - t) * (k - (1 - t)) * (q ^ 6 * t ^ 5) = (1 - t) * ((1 + t ^ 2 + k * t) *
        (1 + q ^ 2 * t + q ^ 3 * t + q ^ 4 * t ^ 2 -
          t ^ 2 * (q ^ 2 + q ^ 3 + q ^ 4 * t + q ^ 5 * t) + t ^ 4 * q ^ 5)) := by
    rw [trefoilCable, hk]
    field_simp
    ring
  have hv6 : v ^ (((1 : ℕ) : ℤ) * (!![3, 1; 2, 1] 0 0 * 2 + 0)) = v ^ 6 := rfl
  rw [evalPow_eq_smul_evalRho hd, hv6]
  refine mul_left_cancel₀ h0 ?_
  rw [mul_left_comm, hs]
  linear_combination (1 - t ^ (1 + 1)) * trefoilCable q t (t ^ (1 + 1)) * he +
    (1 - t) * (k - (1 - t)) * he' + ((r⁻¹ ^ 24 * v⁻¹ ^ 4 : Kˣ) : K) * key

/-- The map of `τ₋` after that of a word is the map of the product. -/
theorem wordAction_minus_comp (g : FreeGroup (Fin 2)) (f : Laurent K n) :
    wordAction q v c (FreeGroup.of 1) 1 (wordAction q v c g 1 f) =
      wordAction q v c (FreeGroup.of 1 * g) 1 f := by
  have h := polynomialRep_tauMinus_apply_one (q := q) (e := 1) (v := v) c
    (scalarTauWord n q 1 v c g (scaledOfLaurent f))
  simp only [wordAction_apply, map_mul, AlgEquiv.mul_apply]
  have hm : scalarTauWord n q 1 v c (FreeGroup.of 1) = minusEquiv c := by simp [scalarTauWord]
  rw [hm, h]
  rfl

/-- For one variable `π` multiplies the power `X_1^d` by `q^(-d)`. -/
theorem polynomialRep_piUnit_pow (q v : Kˣ) (d : ℕ) :
    scaledRep 0 q 1 v ((piUnit : (ScaledAlgebra 0 q 1 v)ˣ) : ScaledAlgebra 0 q 1 v)
        (laurentVar K 0 0 ^ d) = ((q ^ (-(d : ℤ)) : Kˣ) : K) • laurentVar K 0 0 ^ d := by
  have hX : (laurentVar K 0 0 : Laurent K 0) ^ d = mon fun _ => (d : ℤ) := by
    rw [laurentVar, mon, AddMonoidAlgebra.single_pow, one_pow, mon]
    congr 1
    funext j
    simp [eps, Fin.fin_one_eq_zero j]
  refine (LinearMap.congr_fun (congrArg Units.val (polynomialRep_units 0 q 1 v).2.1) _).trans ?_
  rw [shiftUnit_apply, hX, shift_mon, shiftScalar, one_zpow, one_mul]
  rfl

/-- For one variable the image of `X_1` under `τ₋`. -/
theorem scalarTauWord_minus_xUnit :
    scalarTauWord 0 q 1 v c (FreeGroup.of 1)
        ((xUnit : (ScaledAlgebra 0 q 1 v)ˣ) : ScaledAlgebra 0 q 1 v) =
      (c : K) • (((piUnit : (ScaledAlgebra 0 q 1 v)ˣ) : ScaledAlgebra 0 q 1 v) *
        ((xUnit : (ScaledAlgebra 0 q 1 v)ˣ) : ScaledAlgebra 0 q 1 v)) := by
  refine (congrArg Units.val (xHom_apply (n := 0) (q := q) (e := 1) (v := v) c).1).trans ?_
  simp [y, Words.down, scalar, Algebra.algebraMap_eq_smul_one, mul_assoc]

/-- For one variable `τ₋` multiplies the power `X_1^d` by `q^(-d²/2)`. -/
theorem wordAction_minus_pow (r : Kˣ) (d : ℕ) :
    wordAction (r ^ 2) v r (FreeGroup.of 1) 1 (laurentVar K 0 0 ^ d) =
      ((r⁻¹ ^ (d ^ 2) : Kˣ) : K) • laurentVar K 0 0 ^ d := by
  induction d with
  | zero => simp [wordAction_apply]
  | succ d ih =>
    have he : r⁻¹ ^ (d ^ 2) * (r * (r ^ 2) ^ (-((d + 1 : ℕ) : ℤ))) = r⁻¹ ^ ((d + 1) ^ 2) := by
      rw [inv_pow, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_neg,
        ← zpow_mul, ← zpow_one_add, ← zpow_add]
      congr 1
      push_cast
      ring
    rw [wordAction_apply] at ih
    rw [pow_succ' (laurentVar K 0 0 : Laurent K 0), wordAction_apply, map_mul, map_mul, map_mul,
      Module.End.mul_apply, ih, map_smul, scaledOfLaurent_laurentVar_zero,
      scalarTauWord_minus_xUnit, map_smul, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
      polynomialRep_xUnit, ← pow_succ' (laurentVar K 0 0 : Laurent K 0), polynomialRep_piUnit_pow,
      smul_smul, smul_smul, ← he, mul_assoc, Units.val_mul, Units.val_mul]

/-- For one variable the sum of the variables is the variable, of value `1`. -/
theorem variableSum_zero (v : Kˣ) :
    variableSum K 0 = laurentVar K 0 0 ∧ ∀ d : ℕ, evalPow v (laurentVar K 0 0 ^ d) = 1 := by
  refine ⟨by simp [variableSum, laurentVar], fun d => ?_⟩
  rw [map_pow, laurentVar, mon, evalPow_single]
  simp

/-- For one variable the pair `(1, 1)` at one box. -/
theorem evalPow_minus (r v : Kˣ) :
    evalPow v (wordAction (r ^ 2) v r (FreeGroup.of 1) 1 (variableSum K 0)) = (↑r⁻¹ : K) := by
  obtain ⟨h, he⟩ := variableSum_zero v
  rw [h, ← pow_one (laurentVar K 0 0), wordAction_minus_pow, map_smul, he]
  simp

/-- For one variable the pairs `(2, 1), (1, 1)` at one box. -/
theorem evalPow_plus_minus (r v : Kˣ) :
    evalPow v (wordAction (r ^ 2) v r (FreeGroup.of 0 * FreeGroup.of 1) 1
      (wordAction (r ^ 2) v r (FreeGroup.of 1) 1 (variableSum K 0))) = (↑r⁻¹ : K) ^ 3 := by
  obtain ⟨h, he⟩ := variableSum_zero v
  rw [h, ← pow_one (laurentVar K 0 0), wordAction_minus_pow, map_smul, pow_one,
    wordAction_two_one_var, map_smul, map_smul, he]
  simp
  ring

/-- For one variable the pairs `(1, 1), (2, 1)` at one box. -/
theorem evalPow_minus_plus (r v : Kˣ) :
    evalPow v (wordAction (r ^ 2) v r (FreeGroup.of 1) 1
      (wordAction (r ^ 2) v r (FreeGroup.of 0 * FreeGroup.of 1) 1 (variableSum K 0))) =
        (↑r⁻¹ : K) ^ 6 := by
  obtain ⟨h, he⟩ := variableSum_zero v
  rw [h, wordAction_two_one_var, map_smul, wordAction_minus_pow, map_smul, map_smul, he]
  simp
  ring

end FurtherTheory.IteratedJones
