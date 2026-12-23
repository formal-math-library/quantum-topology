import Canon.MatrixFactorization.Equivariant.Strict

/-!
# The Chevalley–Eilenberg differential in low degrees

The coefficients of `ξ_a` and of `ξ_a ξ_b`, for roots `a < b`, in the differential of a form.

## Main results

* `FurtherNotions.OblomkovRozansky.ce_root`: the first is the derivative of the function along `a`.
* `FurtherNotions.OblomkovRozansky.ce_pair`: the second is `X_a m_b - X_b m_a - m_{[a, b]}`.
* `FurtherNotions.OblomkovRozansky.ce_constant_pair`: the equation of Maurer and Cartan.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherNotions.OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **The differential of a form on one root is the derivative of its function.** -/
theorem ce_root (ρ : Representation ℂ (EquivGroup G n ℓ) W) (a : Root n ℓ)
    (m : Finset (Root n ℓ) → S.Point → W) : S.ce ρ m {a} = S.lie ρ a (m ∅) := by
  funext z
  have hb (r : Root n ℓ) : S.bracketForm r m {a} z = 0 := by
    rw [bracketForm, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Forms.ext_apply]
    split_ifs with h
    · rw [← Finset.mem_singleton.1 h, Finset.erase_singleton, Forms.ext_apply,
        if_neg (Finset.notMem_empty _), smul_zero]
    · rfl
  rw [ce, ceOn]
  simp only [Finset.mem_univ, Finset.filter_true, Finset.sum_apply, Pi.sub_apply, hb, sub_zero,
    Forms.ext_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_singleton, Finset.erase_singleton,
    Forms.shuffle_empty_right, one_smul]
  rfl

/-- The coefficient of the bracket of two roots `a < b` in a form: that of `E_{il}` if `a` and `b`
are the positions `(i, j)` and `(j, l)` of one copy, and zero otherwise. -/
def bracketPart (m : Finset (Root n ℓ) → S.Point → W) (a b : Root n ℓ) (z : S.Point) : W :=
  if h : a.copy = b.copy ∧ a.col = b.row then
    m {⟨a.copy, a.row, b.col, a.row_lt_col.trans (h.2.trans_lt b.row_lt_col)⟩} z
  else 0

/-- A root whose column is the row of another root of the same copy comes before it. -/
theorem root_lt_of_col_eq_row {a b : Root n ℓ} (h : a.copy = b.copy) (h' : a.col = b.row) :
    a < b :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h, Prod.Lex.toLex_lt_toLex.2
    (Or.inl (a.row_lt_col.trans_eq h'))⟩)

/-- For roots `a < b` the sign of the order `a, b` is `1` and that of the order `b, a` is `-1`. -/
theorem shuffle_pair {a b : Root n ℓ} (h : a < b) :
    Forms.shuffle {a} {b} = 1 ∧ Forms.shuffle {b} {a} = -1 := by
  constructor
  · rw [Forms.shuffle, Finset.singleton_product_singleton, Finset.filter_singleton,
      if_neg (not_lt.2 h.le), Finset.card_empty, pow_zero]
  · rw [Forms.shuffle, Finset.singleton_product_singleton, Finset.filter_singleton, if_pos h,
      Finset.card_singleton, pow_one]

/-- A set of two different roots without one of them consists of the other one. -/
theorem erase_pair {a b : Root n ℓ} (h : a ≠ b) :
    ({a, b} : Finset (Root n ℓ)).erase a = {b} ∧ ({a, b} : Finset (Root n ℓ)).erase b = {a} :=
  ⟨Finset.erase_insert (by simpa using h), by
    rw [Finset.pair_comm, Finset.erase_insert (by simpa using h.symm)]⟩

/-- One summand of the bracket term. -/
theorem ext_ext_int_pair {a b c d : Root n ℓ} (hab : a < b) (hcd : c < d) (r : Root n ℓ)
    (m : Finset (Root n ℓ) → S.Point → W) (z : S.Point) :
    Forms.ext c (Forms.ext d (Forms.int r m)) {a, b} z = if c = a ∧ d = b then m {r} z else 0 := by
  by_cases h : c = a ∧ d = b
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, Forms.ext_apply, if_pos (by simp), (erase_pair hab.ne).1,
      (shuffle_pair hab).1, one_smul, Forms.ext_apply, if_pos (by simp), Finset.erase_singleton,
      Forms.shuffle_empty_right, one_smul]
    simp [Forms.int]
  · rw [if_neg h, Forms.ext_apply]
    split_ifs with hc
    · rw [Forms.ext_apply, if_neg, smul_zero]
      rintro hd
      rcases Finset.mem_insert.1 hc with rfl | hc
      · rw [(erase_pair hab.ne).1, Finset.mem_singleton] at hd
        exact h ⟨rfl, hd⟩
      · obtain rfl := Finset.mem_singleton.1 hc
        rw [(erase_pair hab.ne).2, Finset.mem_singleton] at hd
        exact lt_asymm hab (hd ▸ hcd)
    · rfl

/-- The bracket term on two roots. -/
theorem sum_bracketForm_pair {a b : Root n ℓ} (hab : a < b)
    (m : Finset (Root n ℓ) → S.Point → W) (z : S.Point) :
    ∑ r, S.bracketForm r m {a, b} z = bracketPart m a b z := by
  have e (r : Root n ℓ) : S.bracketForm r m {a, b} z =
      ∑ j : {j : Fin n // r.row < j ∧ j < r.col}, if Root.mk r.copy r.row j j.2.1 = a ∧
        Root.mk r.copy j r.col j.2.2 = b then m {r} z else 0 := by
    rw [bracketForm, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : Root.mk r.copy r.row j j.2.1 < Root.mk r.copy j r.col j.2.2 :=
      root_lt_of_col_eq_row rfl rfl
    exact ext_ext_int_pair hab h r m z
  simp only [e]
  by_cases h : a.copy = b.copy ∧ a.col = b.row
  · rw [bracketPart, dif_pos h]
    let r : Root n ℓ := ⟨a.copy, a.row, b.col, a.row_lt_col.trans (h.2.trans_lt b.row_lt_col)⟩
    refine (Finset.sum_eq_single r (fun s _ hs => Finset.sum_eq_zero fun j _ =>
      if_neg fun hj => hs ?_) fun h => absurd (Finset.mem_univ r) h).trans ?_
    · exact Root.ext (congrArg Root.copy hj.1 :) (congrArg Root.row hj.1 :)
        (congrArg Root.col hj.2 :)
    · refine (Finset.sum_eq_single ⟨a.col, a.row_lt_col, h.2.trans_lt b.row_lt_col⟩
        (fun j _ hj => if_neg fun hj' => hj (Subtype.ext (congrArg Root.col hj'.1)))
        fun h => absurd (Finset.mem_univ _) h).trans (if_pos ⟨rfl, Root.ext h.1 h.2 rfl⟩)
  · rw [bracketPart, dif_neg h]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => if_neg fun hj => h ?_
    have e₁ : r.copy = a.copy := (congrArg Root.copy hj.1 :)
    have e₂ : (j : Fin n) = a.col := (congrArg Root.col hj.1 :)
    exact ⟨e₁.symm.trans (congrArg Root.copy hj.2 :), e₂.symm.trans (congrArg Root.row hj.2 :)⟩

/-- **The differential of a form on two roots is `X_a m_b - X_b m_a - m_{[a, b]}`.** -/
theorem ce_pair (ρ : Representation ℂ (EquivGroup G n ℓ) W) {a b : Root n ℓ} (hab : a < b)
    (m : Finset (Root n ℓ) → S.Point → W) (z : S.Point) : S.ce ρ m {a, b} z =
      S.lie ρ a (m {b}) z - S.lie ρ b (m {a}) z - bracketPart m a b z := by
  rw [← sum_bracketForm_pair hab, ce, ceOn]
  simp only [Finset.mem_univ, Finset.filter_true, Finset.sum_apply, Pi.sub_apply,
    Finset.sum_sub_distrib]
  congr 1
  simp only [Forms.ext_apply]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair hab.ne, (erase_pair hab.ne).1,
    (erase_pair hab.ne).2, (shuffle_pair hab).1, (shuffle_pair hab).2, one_smul, neg_one_smul,
    ← sub_eq_add_neg]
  rfl

/-- The equation of Maurer and Cartan: the differential of a constant form `ξ_{il} w` is
`-∑ ξ_{ij} ξ_{jl} w`. -/
theorem ce_constant_pair (r : Root n ℓ) (w : W) {a b : Root n ℓ} (hab : a < b) (z : S.Point) :
    S.ce (1 : Representation ℂ (EquivGroup G n ℓ) W) (Forms.single {r} fun _ => w) {a, b} z =
      if (a.copy = r.copy ∧ a.row = r.row) ∧ (a.copy = b.copy ∧ a.col = b.row) ∧ b.col = r.col
        then -w else 0 := by
  have hl (a b : Root n ℓ) : S.lie (1 : Representation ℂ (EquivGroup G n ℓ) W) a
      (Forms.single {r} (fun _ => w) {b}) = 0 := by
    by_cases h : ({b} : Finset (Root n ℓ)) = {r}
    · rw [h, Forms.single_apply_self]
      exact (congrArg curveDeriv (funext fun _ => rfl)).trans
        (curveDeriv_const fun _ : S.Point => w)
    · rw [Forms.single_apply_ne h, BorelSpace.lie_zero]
  rw [ce_pair _ hab, hl, hl, bracketPart, sub_self, zero_sub]
  by_cases h : a.copy = b.copy ∧ a.col = b.row
  · rw [dif_pos h, Forms.single]
    simp only [Finset.singleton_inj, Root.ext_iff, h, true_and, and_self, and_assoc]
    split_ifs <;> simp
  · rw [dif_neg h, if_neg fun h' => h h'.2.1, neg_zero]

end FurtherNotions.OblomkovRozansky

end
