/-
The terms of the flows of a state are its classical weights.
-/
import Canon.Lemmas.HomogeneousBraid.Flows
import Canon.Lemmas.HomogeneousBraid.Perturbation

/-!
# The inverted classical sum is MacMahon's series of the pivoted system

For a word whose crossings carry parameters `a`, `b`, `d` and whose positions carry parameters
`z`, the pivoted system of `MelvinMorton.Signed` with the entries of the classical model has, at
the flow of a state, the classical weight of the state times the monomial of its exponents in the
parameters, up to the product of the pivots and one sign.

* `HomogeneousBraid.jetData`, `HomogeneousBraid.jetData_inverses`: the entries.
* `HomogeneousBraid.prod_pivotFactor_mul_flowTerm`: the term of the flow of a state.
* `HomogeneousBraid.sum_stateTerm_mul_det_sub_mem`: MacMahon's theorem for the sum over a box.

Lemma-level file: no notion of the library is defined here.
-/

open Finset
open MelvinMorton MelvinMorton.Signed

namespace HomogeneousBraid

variable {ι : Type*} {R : Type*} [CommRing R]

/-- The Gaussian binomial coefficient with an integer upper argument at `Q = 1`. -/
theorem qChoose_one_of_neg (a k : ℕ) :
    qChoose (1 : ℚˣ) (-1 - (a : ℤ)) k = (-1) ^ k * ((a + k).choose k : ℚ) := by
  rw [qChoose, if_neg (by omega), one_zpow, Units.val_one, mul_one, gaussBinom_one,
    show (-(-1 - (a : ℤ))).toNat + k - 1 = a + k by omega]

/-- The factor of a crossing at `Q = 1` does not depend on the exponent. -/
theorem factor_one (c : Crossing ι) (e : ℤ) : factor (1 : ℚˣ) c e = factor (1 : ℚˣ) c 0 := by
  ext1
  simp [factor]

/-- The product of a constant over `0 ≤ z < n` is its power. -/
theorem zprod_const {G : Type*} [CommGroup G] (g : G) (n : ℤ) : zprod (fun _ => g) n = g ^ n := by
  cases n <;> simp [zprod, zpow_negSucc, Finset.prod_const]

/-- The classical weight of a crossing. -/
theorem weight_one (c : Crossing ι) (x y : ι → ℤ) :
    weight (1 : ℚˣ) c x y = PowerSeries.C (moveChoose (1 : ℚˣ) (units c x y) (x (tgt c))) *
      PowerSeries.X ^ order c x y *
      ((factor (1 : ℚˣ) c 0 ^ units c x y : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  rw [weight, one_zpow, Units.val_one, one_mul]
  simp only [factor_one]
  rw [zprod_const]

/-- A row with one entry in MacMahon's series. -/
theorem rowTerm_single {X : Type*} [Fintype X] [DecidableEq X] (b : X → R) (a : X) (n : ℕ) :
    (Nat.multinomial univ (Pi.single a n : X → ℕ) : R) *
      ∏ g, b g ^ (Pi.single a n : X → ℕ) g = b a ^ n := by
  have h1 : Nat.multinomial univ (Pi.single a n : X → ℕ) = 1 := by
    simp [Nat.multinomial, Pi.single_apply, apply_ite Nat.factorial,
      Nat.div_self (Nat.factorial_pos n)]
  rw [h1, Nat.cast_one, one_mul, Finset.prod_eq_single a] <;> simp +contextual

/-- A row with two entries in MacMahon's series. -/
theorem rowTerm_two {X : Type*} [Fintype X] [DecidableEq X] (b : X → R) {a a' : X} (h : a ≠ a')
    (n m : ℕ) :
    (Nat.multinomial univ (Pi.single a n + Pi.single a' m : X → ℕ) : R) *
      ∏ g, b g ^ (Pi.single a n + Pi.single a' m : X → ℕ) g =
        ((n + m).choose n : R) * (b a ^ n * b a' ^ m) := by
  have h0 : ∀ g, g ≠ a ∧ g ≠ a' → (Pi.single a n + Pi.single a' m : X → ℕ) g = 0 :=
    fun g hg => by simp [hg.1, hg.2]
  have h1 : Nat.multinomial univ (Pi.single a n + Pi.single a' m : X → ℕ) =
      (n + m).choose n := by
    rw [Nat.multinomial, Fintype.prod_eq_mul a a' h fun g hg => by rw [h0 g hg]; rfl]
    simp [Finset.sum_add_distrib, h, h.symm, Nat.choose_eq_factorial_div_factorial]
  rw [h1, Fintype.prod_eq_mul a a' h fun g hg => by rw [h0 g hg, pow_zero]]
  simp [h, h.symm]

variable [DecidableEq ι] {w : List (Crossing ι)}

/-- The entries of the classical model with the parameters `par` over a ring of coefficients
`ψ`; `t'` stands for `1 / t`.  If it is `1 / t`, the entries standing for inverses and quotients are
these, see `jetData_inverses`. -/
noncomputable def jetData (w : List (Crossing ι)) (ψ : PowerSeries ℚ →+* R) (t' : R)
    (par : Var w → Rˣ) : SliceData R ι w.length where
  α u := (if (w.get u).pos then ψ (factor (1 : ℚˣ) (w.get u) 0 : (PowerSeries ℚ)ˣ) else 1 - t') *
    (par (Sum.inl (u, 0)) : R)
  β u := (if (w.get u).pos then ψ PowerSeries.X else t') * (par (Sum.inl (u, 1)) : R)
  δ u := (par (Sum.inl (u, 2)) : R)
  αi u := (if (w.get u).pos then 1 else ψ PowerSeries.X) *
    ψ ((factor (1 : ℚˣ) (w.get u) 0)⁻¹ : (PowerSeries ℚ)ˣ) * ↑(par (Sum.inl (u, 0)))⁻¹
  βi u := (if (w.get u).pos then t' else ψ PowerSeries.X) * ↑(par (Sum.inl (u, 1)))⁻¹
  δi u := ↑(par (Sum.inl (u, 2)))⁻¹
  γ u := ψ (gamma (w.get u)) * (par (Sum.inl (u, 1)) : R) * ↑(par (Sum.inl (u, 0)))⁻¹
  γ' u := (if (w.get u).pos then t' else 1) *
    ψ (factor (1 : ℚˣ) (w.get u) 0 : (PowerSeries ℚ)ˣ) * (par (Sum.inl (u, 0)) : R) *
      ↑(par (Sum.inl (u, 1)))⁻¹
  z j := (par (Sum.inr j) : R)
  zi j := ↑(par (Sum.inr j))⁻¹

variable (ψ : PowerSeries ℚ →+* R) (t' : R) (par : Var w → Rˣ)

omit [DecidableEq ι] in
/-- If `t'` is `1 / t`, the entries `αi`, `βi` and `δi` are the inverses of `α`, `β` and `δ`, and
`γ` and `γ'` are `β / α` and `α / β`. -/
theorem jetData_inverses (ht : ψ PowerSeries.X * t' = 1) (u : Fin w.length) :
    let D := jetData w ψ t' par
    D.α u * D.αi u = 1 ∧ D.β u * D.βi u = 1 ∧ D.δ u * D.δi u = 1 ∧ D.γ u = D.β u * D.αi u ∧
      D.γ' u = D.α u * D.βi u := by
  have hF : ψ (factor (1 : ℚˣ) (w.get u) 0 : (PowerSeries ℚ)ˣ) *
      ψ ((factor (1 : ℚˣ) (w.get u) 0)⁻¹ : (PowerSeries ℚ)ˣ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h₀ := Units.mul_inv (par (Sum.inl (u, 0)))
  have h₁ := Units.mul_inv (par (Sum.inl (u, 1)))
  have h₂ := Units.mul_inv (par (Sum.inl (u, 2)))
  cases hp : (w.get u).pos
  · have hv : ψ (factor (1 : ℚˣ) (w.get u) 0 : (PowerSeries ℚ)ˣ) = ψ PowerSeries.X - 1 := by
      simp [factor, hp, -List.get_eq_getElem]
    simp only [jetData, gamma, hp, Bool.false_eq_true, if_false, one_mul]
    generalize ψ ((factor (1 : ℚˣ) (w.get u) 0)⁻¹ : (PowerSeries ℚ)ˣ) = F' at *
    rw [hv] at hF ⊢
    refine ⟨?_, ?_, h₂, ?_, ?_⟩
    · linear_combination (1 - t') * ψ PowerSeries.X * F' * h₀ + hF - F' * ht
    · linear_combination t' * ψ PowerSeries.X * h₁ + ht
    · linear_combination -F' * (par (Sum.inl (u, 1)) : R) * ↑(par (Sum.inl (u, 0)))⁻¹ * ht
    · linear_combination (par (Sum.inl (u, 0)) : R) * ↑(par (Sum.inl (u, 1)))⁻¹ * ht
  · simp only [jetData, gamma, hp, if_true, one_mul, map_mul]
    generalize ψ (factor (1 : ℚˣ) (w.get u) 0 : (PowerSeries ℚ)ˣ) = F at *
    generalize ψ ((factor (1 : ℚˣ) (w.get u) 0)⁻¹ : (PowerSeries ℚ)ˣ) = F' at *
    refine ⟨?_, ?_, h₂, ?_, ?_⟩
    · linear_combination F * F' * h₀ + hF
    · linear_combination t' * ψ PowerSeries.X * h₁ + ht
    · ring
    · ring

variable [Fintype ι] {inv : ι → Bool} {o : ι} {lev : ι → ℕ}

/-- The rows of the cut at a state. -/
theorem rowTerm_cut (hc : Fits w.get o (sgn inv) lev) {x : Fin (w.length + 1) → ι → ℕ}
    (hx : IsFlowState inv w.get o x) (p : ι) :
    let D := jetData w ψ t' par
    let f := (pivotPerm w.get (sgn inv)).symm (0, p)
    pivotFactor w.get (sgn inv) D f *
        ((Nat.multinomial univ (flowMatrix inv w.get x f) : R) *
          ∏ g, pivotMatrix w.get o (sgn inv) D f g ^ flowMatrix inv w.get x f g) =
      (if inv p then -1 else 1) *
        ((par (Sum.inr p) ^ label inv (x 0) p : Rˣ) : R) := by
  intro D f
  simp only [f, symm_pivotPerm_zero hc]
  cases hp : inv p
  · simp only [Bool.false_eq_true, if_false, flowMatrix, hp, Fin.cases_zero, rowTerm_single]
    by_cases hpo : p = o
    · subst hpo
      simp [label, hp, hx.2.1, pivotFactor]
    · simp [label, hp, hpo, pivotFactor, pivotMatrix, cutRow, D, jetData]
  · simp only [if_true, flowMatrix, hp, Fin.lastCases_last, rowTerm_single]
    rw [show label inv (x 0) p = -((x 0 p + 1 : ℕ) : ℤ) by simp [label, hp]; omega, zpow_neg,
      zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, pow_succ]
    simp [pivotFactor, pivotMatrix, hp, D, jetData]
    ring

/-- The rows of a crossing at a state. -/
theorem prod_rowTerm_succ (hc : Fits w.get o (sgn inv) lev) {x : Fin (w.length + 1) → ι → ℕ}
    (hx : IsFlowState inv w.get o x) (u : Fin w.length) :
    let D := jetData w ψ t' par
    ∏ p, pivotFactor w.get (sgn inv) D ((pivotPerm w.get (sgn inv)).symm (u.succ, p)) *
        ((Nat.multinomial univ
            (flowMatrix inv w.get x ((pivotPerm w.get (sgn inv)).symm (u.succ, p))) : R) *
          ∏ g, pivotMatrix w.get o (sgn inv) D ((pivotPerm w.get (sgn inv)).symm (u.succ, p)) g ^
            flowMatrix inv w.get x ((pivotPerm w.get (sgn inv)).symm (u.succ, p)) g) =
      (∏ p, if inv p then (-1 : R) else 1) *
        (ψ (weight (1 : ℚˣ) (w.get u) (label inv (x u.castSucc)) (label inv (x u.succ))) *
          ((∏ k : Fin 3, par (Sum.inl (u, k)) ^ exponent inv w x (Sum.inl (u, k)) : Rˣ) : R)) := by
  intro D
  obtain ⟨hoff, hpp, hmp, hpm, hmm⟩ := local_eq (inv_right hc u) (hx.2.2 u)
  have hr := inv_right hc u
  have hne := (w.get u).ne
  have hs : u.succ ≠ u.castSucc := u.castSucc_lt_succ.ne'
  rw [← Finset.prod_mul_prod_compl {(w.get u).left, (w.get u).right},
    ← Finset.prod_mul_prod_compl ({(w.get u).left, (w.get u).right} : Finset ι)
      (f := fun p => if inv p then (-1 : R) else 1),
    Finset.prod_pair hne, Finset.prod_pair hne]
  refine (congrArg₂ (· * ·) ?_ ?_).trans (mul_right_comm _ _ _)
  swap
  · refine Finset.prod_congr rfl fun p hp => ?_
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    have hpart : partner w.get (sgn inv) u p = p := by
      unfold partner
      split_ifs
      · exact Equiv.swap_apply_of_ne_of_ne hp.1 hp.2
      · rfl
    rw [symm_pivotPerm_succ hc, hpart]
    cases hi : inv p <;>
      simp [flowMatrix, flowStdRow, flowInvRow, rowTerm_single, pivotFactor, pivotMatrix,
        stdRow, invRow, hi, hp.1, hp.2, -List.get_eq_getElem]
  rw [weight_one, symm_pivotPerm_succ hc, symm_pivotPerm_succ hc, Fin.prod_univ_three]
  cases hp : (w.get u).pos <;> cases hl : inv (w.get u).left <;>
    simp only [hp, Bool.not_true, Bool.not_false] at hr
  · -- negative, left `+`
    have h := hpm hp hl
    have hn : units (w.get u) (label inv (x u.castSucc)) (label inv (x u.succ)) =
        -((x u.succ (w.get u).right + 1 + x u.castSucc (w.get u).left : ℕ) : ℤ) := by
      simp [units, src, tgt, label, hp, hl, hr, -List.get_eq_getElem]; omega
    have hch : moveChoose (1 : ℚˣ)
        (units (w.get u) (label inv (x u.castSucc)) (label inv (x u.succ)))
        (x u.castSucc (w.get u).left : ℤ) = (-1) ^ x u.castSucc (w.get u).left *
          ((x u.succ (w.get u).right + x u.castSucc (w.get u).left).choose
            (x u.castSucc (w.get u).left) : ℚ) := by
      rw [hn, moveChoose, if_neg (by omega), ← qChoose_one_of_neg, Int.toNat_natCast]
      congr 1
      omega
    have hP : partner w.get (sgn inv) u = 1 := by simp [partner, hl, -List.get_eq_getElem]
    simp only [exponent, order, src, tgt, label, hp, hl, hr, hP, Bool.false_eq_true, if_false,
      if_true, Equiv.Perm.one_apply, flowMatrix, Fin.cases_succ, Fin.lastCases_castSucc,
      flowStdRow, flowInvRow, hne.symm, rowTerm_single, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zpow_natCast] at hch ⊢
    rw [hch, hn, rowTerm_two _ (by simp [hs]), Nat.choose_symm_add,
      show (-(-1 - (x u.succ (w.get u).right : ℤ))).toNat = x u.succ (w.get u).right + 1 by omega]
    simp only [zpow_neg, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    simp [pivotFactor, pivotMatrix, stdRow, invRow, D, jetData, gamma, hp, hl, hr, hs, hne,
      hne.symm, -List.get_eq_getElem]
    rw [neg_pow]
    ring
  · -- negative, left `-`
    obtain ⟨h, hle⟩ := hmm hp hl
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    have hn : units (w.get u) (label inv (x u.castSucc)) (label inv (x u.succ)) = (m : ℤ) := by
      simp [units, src, tgt, label, hp, hl, hr, -List.get_eq_getElem]; omega
    have hch : moveChoose (1 : ℚˣ)
        (units (w.get u) (label inv (x u.castSucc)) (label inv (x u.succ)))
        (-1 - (x u.castSucc (w.get u).left : ℤ)) =
          (-1) ^ m * ((x u.succ (w.get u).right + m).choose m : ℚ) := by
      rw [hn, moveChoose, if_pos (by omega), ← qChoose_one_of_neg, Int.toNat_natCast]
      congr 1
      omega
    have hP : partner w.get (sgn inv) u = Equiv.swap (w.get u).left (w.get u).right := by
      simp [partner, hp, hl, -List.get_eq_getElem]
    simp only [exponent, order, src, tgt, label, hp, hl, hr, hP, Bool.false_eq_true, if_false,
      if_true, Equiv.swap_apply_left, Equiv.swap_apply_right, flowMatrix, Fin.lastCases_castSucc,
      flowInvRow, hne.symm, rowTerm_single, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hch ⊢
    rw [hch, hn, rowTerm_two _ (by simp [hs]), Nat.choose_symm_add,
      show (-(-1 - (x u.succ (w.get u).right : ℤ))).toNat = x u.succ (w.get u).right + 1 by omega,
      hm, Nat.add_sub_cancel_left,
      show (-1 - ((x u.succ (w.get u).right + m : ℕ) : ℤ)) =
        -((x u.succ (w.get u).right + 1 + m : ℕ) : ℤ) by omega,
      show (-1 - (x u.succ (w.get u).left : ℤ)) =
        -((x u.succ (w.get u).left + 1 : ℕ) : ℤ) by omega]
    simp only [zpow_neg, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    simp [pivotFactor, pivotMatrix, invRow, D, jetData, hp, hl, hr, hs,
      hne.symm, -List.get_eq_getElem]
    rw [neg_pow]
    ring
  · -- positive, left `+`
    obtain ⟨h, hle⟩ := hpp hp hl
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    have hn : units (w.get u) (label inv (x u.castSucc)) (label inv (x u.succ)) = (m : ℤ) := by
      simp [units, src, tgt, label, hp, hl, hr, -List.get_eq_getElem]; omega
    have hch : moveChoose (1 : ℚˣ)
        (units (w.get u) (label inv (x u.castSucc)) (label inv (x u.succ)))
        (x u.castSucc (w.get u).right : ℤ) =
          ((x u.castSucc (w.get u).right + m).choose m : ℚ) := by
      rw [hn, moveChoose, if_pos (by omega), qChoose, if_pos (by omega), ← gaussBinom_one]
      rfl
    simp only [exponent, order, src, tgt, label, hp, hl, hr, Bool.false_eq_true, if_false,
      if_true, flowMatrix, Fin.cases_succ, flowStdRow, hne.symm, rowTerm_single,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, zpow_natCast, Int.toNat_natCast] at hch ⊢
    rw [hch, hn, rowTerm_two _ (by simp [hne, -List.get_eq_getElem]), hm, Nat.add_sub_cancel_left,
      add_comm (x u.castSucc (w.get u).right) m]
    simp [pivotFactor, pivotMatrix, stdRow, D, jetData, hp, hl, hr, hne, hne.symm,
      -List.get_eq_getElem]
    ring
  · -- positive, left `-`
    have h := hmp hp hl
    have hn : units (w.get u) (label inv (x u.castSucc)) (label inv (x u.succ)) =
        -((x u.succ (w.get u).left + 1 + x u.castSucc (w.get u).right : ℕ) : ℤ) := by
      simp [units, src, tgt, label, hp, hl, hr, -List.get_eq_getElem]; omega
    have hch : moveChoose (1 : ℚˣ)
        (units (w.get u) (label inv (x u.castSucc)) (label inv (x u.succ)))
        (x u.castSucc (w.get u).right : ℤ) = (-1) ^ x u.castSucc (w.get u).right *
          ((x u.succ (w.get u).left + x u.castSucc (w.get u).right).choose
            (x u.castSucc (w.get u).right) : ℚ) := by
      rw [hn, moveChoose, if_neg (by omega), ← qChoose_one_of_neg, Int.toNat_natCast]
      congr 1
      omega
    have hP : partner w.get (sgn inv) u = 1 := by simp [partner, hp, -List.get_eq_getElem]
    simp only [exponent, order, src, tgt, label, hp, hl, hr, hP, Bool.false_eq_true, if_false,
      if_true, Equiv.Perm.one_apply, flowMatrix, Fin.cases_succ, Fin.lastCases_castSucc,
      flowStdRow, flowInvRow, hne.symm, rowTerm_single, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zpow_natCast,
      Int.toNat_natCast] at hch ⊢
    rw [hch, hn, rowTerm_two _ (by simp [hs]), Nat.choose_symm_add]
    simp only [zpow_neg, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    simp [pivotFactor, pivotMatrix, stdRow, invRow, D, jetData, gamma, hp, hl, hr, hs, hne,
      hne.symm, -List.get_eq_getElem]
    rw [neg_pow]
    ring

/-- The sign of the inverted variables. -/
abbrev invSign (inv : ι → Bool) (w : List (Crossing ι)) : R :=
  ∏ f : Fin (w.length + 1) × ι, if inv f.2 then -1 else 1

/-- **The term of the flow of a state.** -/
theorem prod_pivotFactor_mul_flowTerm (hc : Fits w.get o (sgn inv) lev)
    {x : Fin (w.length + 1) → ι → ℕ} (hx : IsFlowState inv w.get o x) :
    (∏ f, pivotFactor w.get (sgn inv) (jetData w ψ t' par) f) *
        Matrix.flowTerm (pivotMatrix w.get o (sgn inv) (jetData w ψ t' par))
          (flowMatrix inv w.get x) =
      invSign inv w * (ψ (stateWeight (1 : ℚˣ) inv w o x) *
        ((∏ v, par v ^ exponent inv w x v : Rˣ) : R)) := by
  classical
  rw [Matrix.flowTerm, ← Finset.prod_mul_distrib,
    ← Equiv.prod_comp (pivotPerm w.get (sgn inv)).symm, Fintype.prod_prod_type, Fin.prod_univ_succ]
  simp only [rowTerm_cut ψ t' par hc hx, prod_rowTerm_succ ψ t' par hc hx]
  have hst : IsState inv w o x := hx
  rw [invSign, Fintype.prod_prod_type, Fin.prod_univ_succ, stateWeight, if_pos hst, one_zpow,
    Units.val_one, map_one, one_mul, map_prod, Fintype.prod_sum_type, Fintype.prod_prod_type,
    Units.val_mul, Units.coe_prod, Units.coe_prod, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  simp only [exponent]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The entries of the classical model are small where the signs of the word ask for it. -/
theorem adic_jetData (inv : ι → Bool) :
    Adic w.get (sgn inv) (jetData w ψ t' par) (Ideal.span {ψ PowerSeries.X}) := by
  constructor <;> intro u hp _ <;>
    simp [jetData, gamma, hp, Ideal.mul_mem_right, -List.get_eq_getElem]

omit [Fintype ι] in
/-- The pivoted system does not involve `t'`. -/
theorem pivotMatrix_jetData (hc : Fits w.get o (sgn inv) lev) (t'' : R) :
    pivotMatrix w.get o (sgn inv) (jetData w ψ t' par) =
      pivotMatrix w.get o (sgn inv) (jetData w ψ t'' par) := by
  ext ⟨t, p⟩ g
  cases hp : inv p
  · induction t using Fin.cases with
    | zero => simp [pivotMatrix, hp, cutRow, jetData]
    | succ u =>
      have hr := inv_right hc u
      cases hpos : (w.get u).pos <;> simp only [hpos, Bool.not_true, Bool.not_false] at hr <;>
        by_cases h : p = (w.get u).right <;>
        simp_all [pivotMatrix, stdRow, jetData, -List.get_eq_getElem]
  · induction t using Fin.lastCases with
    | last => simp [pivotMatrix, hp, jetData]
    | cast u =>
      cases hpos : (w.get u).pos <;>
        simp [pivotMatrix, hp, invRow, jetData, hpos, -List.get_eq_getElem]

/-- **MacMahon's theorem for the inverted classical sum.**  The sum over a large box times the
determinant of the pivoted system is the product of the pivots, up to sign, modulo a power of
`t`. -/
theorem sum_stateTerm_mul_det_sub_mem (hc : Fits w.get o (sgn inv) lev) {L : ℕ}
    (hL : ∀ p, lev p ≤ L) (D M : ℕ)
    (hM : ((L + 1) * (2 * w.length + 4) + 1) * D + (w.length + 1) * Fintype.card ι ≤ M) :
    (∑ x ∈ stateBox w M, ψ (stateWeight (1 : ℚˣ) inv w o x) *
        ((∏ v, par v ^ exponent inv w x v : Rˣ) : R)) *
      Matrix.det (1 - pivotMatrix w.get o (sgn inv) (jetData w ψ t' par)) -
        invSign inv w * ∏ f, pivotFactor w.get (sgn inv) (jetData w ψ t' par) f ∈
      Ideal.span {ψ PowerSeries.X} ^ D := by
  classical
  set B := pivotMatrix w.get o (sgn inv) (jetData w ψ t' par) with hBdef
  set P := ∏ f, pivotFactor w.get (sgn inv) (jetData w ψ t' par) f with hP
  set J := Ideal.span {ψ PowerSeries.X}
  set m := (L + 1) * (2 * w.length + 4) with hm
  have hB : ∀ f g, B f g ∈ J ∨ rank w.get o (sgn inv) lev g < rank w.get o (sgn inv) lev f :=
    mem_or_rank_lt hc _ (adic_jetData ψ t' par inv)
  have hrk : ∀ f, rank w.get o (sgn inv) lev f ≤ m := rank_le_of_lev_le hc hL
  have hκ : (invSign inv w : R) * invSign inv w = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun f _ => by split_ifs <;> simp
  let S := (stateBox w M).filter fun x => IsFlowState inv w.get o x
  let deg : (Fin (w.length + 1) → ι → ℕ) → Fin (w.length + 1) × ι →₀ ℕ := fun x =>
    Finsupp.equivFunOnFinite.symm fun f => ∑ g, flowMatrix inv w.get x f g
  have hflow : ∀ x, IsFlowState inv w.get o x → flowMatrix inv w.get x ∈ Matrix.flows (deg x) :=
    fun x hx => Matrix.mem_flows.mpr ⟨fun f => rfl, fun g => sum_flowMatrix_left hc hx g⟩
  have hsum : ∑ x ∈ stateBox w M, ψ (stateWeight (1 : ℚˣ) inv w o x) *
      ((∏ v, par v ^ exponent inv w x v : Rˣ) : R) =
      invSign inv w * P * ∑ x ∈ S, Matrix.flowTerm B (flowMatrix inv w.get x) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rw [mul_assoc, prod_pivotFactor_mul_flowTerm ψ t' par hc hx, ← mul_assoc, hκ, one_mul]
    · have h0 : ¬ IsState inv w o x := hx
      rw [stateWeight, if_neg h0, map_zero, zero_mul]
  have hlow : ∑ x ∈ S with Finsupp.degree (deg x) < M + 1,
        Matrix.flowTerm B (flowMatrix inv w.get x) =
      ∑ a ∈ (Finsupp.finite_of_degree_lt (M + 1)).toFinset,
        ∑ F ∈ Matrix.flows a, Matrix.flowTerm B F := by
    rw [Finset.sum_sigma']
    refine Finset.sum_of_injOn (fun x => ⟨deg x, flowMatrix inv w.get x⟩) ?_ ?_ ?_ fun x _ => rfl
    · intro x hx y hy h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, S, Finset.mem_filter] at hx hy
      rw [← flowLabels_flowMatrix hc hx.1.2, ← flowLabels_flowMatrix hc hy.1.2]
      exact congrArg (flowLabels inv w.get) (congrArg Sigma.snd h)
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, S, Finset.mem_filter] at hx
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨hx.2, hflow x hx.1.2⟩
    · rintro ⟨a, F⟩ haF hnot
      simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at haF
      by_contra hne
      have hF : IsSupported inv w.get o F := by
        intro f g h0
        by_contra hFfg
        refine hne ?_
        change Matrix.flowTerm B F = 0
        rw [Matrix.flowTerm]
        refine Finset.prod_eq_zero (Finset.mem_univ f) (mul_eq_zero_of_right _
          (Finset.prod_eq_zero (Finset.mem_univ g) ?_))
        rw [hBdef, pivotMatrix_eq_zero _ h0, zero_pow hFfg]
      obtain ⟨hx, hxF⟩ := isFlowState_flowLabels hc hF haF.2
      obtain ⟨hrow, -⟩ := Matrix.mem_flows.mp haF.2
      have hdeg : deg (flowLabels inv w.get F) = a := by
        ext f
        simp [deg, hxF, hrow]
      refine hnot ⟨flowLabels inv w.get F, ?_, by simp [hdeg, hxF]⟩
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, S, Finset.mem_filter]
      refine ⟨⟨?_, hx⟩, by rw [hdeg]; exact haF.1⟩
      simp only [stateBox, Fintype.mem_piFinset, Finset.mem_range]
      intro t p
      refine lt_of_le_of_lt ?_ haF.1
      unfold flowLabels
      split_ifs
      · refine le_trans ?_ (Finsupp.le_degree ((pivotPerm w.get (sgn inv)).symm (t, p)) a)
        rw [← hrow]
        exact Finset.single_le_sum (f := F _) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      · rw [hrow]
        exact Finsupp.le_degree _ a
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not S
    (fun x => Finsupp.degree (deg x) < M + 1), hlow]
  have h1 := Matrix.sum_flowTerm_mul_det_sub_one_mem J B _ hrk hB
    (D := D) (K := M + 1) (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
  have h2 : ∑ x ∈ S with ¬ Finsupp.degree (deg x) < M + 1,
      Matrix.flowTerm B (flowMatrix inv w.get x) ∈ J ^ D := by
    refine Ideal.sum_mem _ fun x hx => ?_
    simp only [S, Finset.mem_filter] at hx
    exact Matrix.flowTerm_mem_pow_of_rank J B _ hrk hB (hflow x hx.1.2) (by omega)
  have key := Ideal.mul_mem_left _ (invSign inv w * P)
    (Ideal.add_mem _ h1 (Ideal.mul_mem_right (Matrix.det (1 - B)) _ h2))
  convert key using 1
  ring

end HomogeneousBraid
