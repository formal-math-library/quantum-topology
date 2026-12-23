import Canon.Published.Hecke.SeminormalOperator
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The seminormal operators satisfy the relations of the Hecke algebra

Let `D` be a finite set of cells that is convex in the product order, that is, a skew diagram. Two
cells of a standard filling `t` of `D` on a common diagonal have numbers that differ by more than
two, and consecutive numbers that cannot be exchanged stand in neighbouring cells. With rules for
the quantum integers at a generic parameter `q` this gives the quadratic relation, the braid relation
and the commutation relation for the operators `Published.Hecke.seminormalOperator q i`.

## Main results

* `Published.Hecke.seminormalOperator_mul_self`: `T_i ^ 2 = (q - 1) T_i + q`.
* `Published.Hecke.seminormalOperator_braid`: `T_i T_j T_i = T_j T_i T_j` for `j = i + 1`.
* `Published.Hecke.seminormalOperator_comm`: `T_i T_j = T_j T_i` for `j ≥ i + 2`.
-/

open Braid.BraidGroup

namespace Published.Young.IsStandard

variable {D : Finset (ℕ × ℕ)} {m : ℕ} {t : D ≃ Fin m}

/-- In a convex shape the numbers of a standard filling increase along the product order. -/
theorem lt_of_le (hD : (D : Set (ℕ × ℕ)).OrdConnected) (ht : IsStandard t) {c d : D}
    (h : (c : ℕ × ℕ) ≤ d) (hne : c ≠ d) : t c < t d := by
  obtain ⟨h1, h2⟩ := Prod.le_def.1 h
  have hz : ((c.1.1, d.1.2) : ℕ × ℕ) ∈ D :=
    hD.out c.2 d.2 ⟨Prod.le_def.2 ⟨le_rfl, h2⟩, Prod.le_def.2 ⟨h1, le_rfl⟩⟩
  rcases h2.eq_or_lt with h2' | h2'
  · exact ht.2 c d h2' (lt_of_le_of_ne h1 fun h1' => hne (Subtype.ext (Prod.ext h1' h2')))
  · have hcz : t c < t ⟨_, hz⟩ := ht.1 c ⟨_, hz⟩ rfl h2'
    rcases h1.eq_or_lt with h1' | h1'
    · have : (⟨_, hz⟩ : D) = d := Subtype.ext (Prod.ext h1' rfl)
      rwa [this] at hcz
    · exact hcz.trans (ht.2 ⟨_, hz⟩ d rfl h1')

/-- In a convex shape, two cells of a standard filling with the same content have numbers that
differ by more than two. -/
theorem add_two_lt_of_content_eq (hD : (D : Set (ℕ × ℕ)).OrdConnected) (ht : IsStandard t)
    {c d : D} (h : content c = content d) (hlt : t c < t d) : (t c : ℕ) + 2 < t d := by
  obtain ⟨⟨r, s⟩, hc⟩ := c
  obtain ⟨⟨r', s'⟩, hd⟩ := d
  simp only [content] at h
  have hr : r < r' := by
    by_contra hr
    rcases (not_lt.1 hr).eq_or_lt with rfl | hr'
    · obtain rfl : s = s' := by omega
      exact lt_irrefl _ hlt
    · refine lt_asymm hlt (ht.lt_of_le hD (c := ⟨(r', s'), hd⟩) (d := ⟨(r, s), hc⟩)
        (Prod.le_def.2 ⟨hr'.le, ?_⟩) fun h' => ?_)
      · simp only; omega
      · simp only [Subtype.mk.injEq, Prod.mk.injEq] at h'
        omega
  have hs : s < s' := by omega
  have hz : ((r, s') : ℕ × ℕ) ∈ D :=
    hD.out hc hd ⟨Prod.le_def.2 ⟨le_rfl, hs.le⟩, Prod.le_def.2 ⟨hr.le, le_rfl⟩⟩
  have hz' : ((r', s) : ℕ × ℕ) ∈ D :=
    hD.out hc hd ⟨Prod.le_def.2 ⟨hr.le, le_rfl⟩, Prod.le_def.2 ⟨le_rfl, hs.le⟩⟩
  have h1 := ht.1 ⟨(r, s), hc⟩ ⟨(r, s'), hz⟩ rfl hs
  have h2 := ht.2 ⟨(r, s'), hz⟩ ⟨(r', s'), hd⟩ rfl hr
  have h3 := ht.2 ⟨(r, s), hc⟩ ⟨(r', s), hz'⟩ rfl hr
  have h4 := ht.1 ⟨(r', s), hz'⟩ ⟨(r', s'), hd⟩ rfl hs
  have h5 : t ⟨(r, s'), hz⟩ ≠ t ⟨(r', s), hz'⟩ := fun h' => by
    have := t.injective h'
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at this
    omega
  rw [Fin.lt_def] at h1 h2 h3 h4
  rw [Ne, Fin.ext_iff] at h5
  omega

/-- If a permutation `σ` keeps a standard filling standard, so does every permutation `τ` with fewer
inversions. -/
theorem trans_of_forall_lt (ht : IsStandard t) {σ τ : Equiv.Perm (Fin m)}
    (h : ∀ a b, a < b → σ a < σ b → τ a < τ b) (hσ : IsStandard (t.trans σ)) :
    IsStandard (t.trans τ) :=
  ⟨fun c d h1 h2 => h _ _ (ht.1 c d h1 h2) (hσ.1 c d h1 h2),
    fun c d h1 h2 => h _ _ (ht.2 c d h1 h2) (hσ.2 c d h1 h2)⟩

end Published.Young.IsStandard

namespace Published.Hecke

open Published.Young

/-! ### Exchanging two consecutive numbers of a filling -/

section Filling

variable {D : Finset (ℕ × ℕ)} {m : ℕ} {t : D ≃ Fin m}

/-- The value of the transposition of `i` and `i + 1`, as a natural number. -/
theorem val_adjSwap_apply (i : Fin (m - 1)) (k : Fin m) :
    (adjSwap m i k : ℕ) = if k.val = i then i.val + 1 else if k.val = i + 1 then i.val else k := by
  rw [adjSwap, Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

/-- The transpositions of two neighbouring pairs generate the exchange of the smallest and the
greatest of three consecutive numbers. -/
theorem val_adjSwap_apply_three (i j : Fin (m - 1)) (hij : j.val = i + 1 ∨ i.val = j + 1)
    (k : Fin m) : (adjSwap m i (adjSwap m j (adjSwap m i k)) : ℕ) =
      if k.val = min i.val j then min i.val j + 2 else
        if k.val = min i.val j + 2 then min i.val j else k := by
  simp only [val_adjSwap_apply]
  split_ifs <;> omega

/-- The cell of the number `k` after the exchange of `i` and `i + 1`. -/
theorem symm_trans_adjSwap_apply (t : D ≃ Fin m) (i : Fin (m - 1)) (k : Fin m) :
    (t.trans (adjSwap m i)).symm k = t.symm (adjSwap m i k) := by
  rw [Equiv.symm_trans_apply, adjSwap, Equiv.symm_swap]

/-- If two successive exchanges at different places lead from a standard filling to a standard
filling, then the first one does. -/
theorem isStandard_trans_of_trans_trans (ht : IsStandard t) {i j : Fin (m - 1)} (hij : i ≠ j)
    (h : IsStandard ((t.trans (adjSwap m i)).trans (adjSwap m j))) :
    IsStandard (t.trans (adjSwap m i)) := by
  refine ht.trans_of_forall_lt (σ := (adjSwap m i).trans (adjSwap m j)) (fun a b hab h' => ?_) h
  rw [Ne, Fin.ext_iff] at hij
  rw [Fin.lt_def] at hab h' ⊢
  simp only [Equiv.trans_apply, val_adjSwap_apply] at h' ⊢
  split_ifs at h' ⊢ <;> omega

/-- If the reversal of three consecutive numbers leads from a standard filling to a standard
filling, then so do its first two exchanges. -/
theorem isStandard_trans_trans_of_three (ht : IsStandard t) {i j : Fin (m - 1)}
    (hij : j.val = i + 1 ∨ i.val = j + 1)
    (h : IsStandard (((t.trans (adjSwap m i)).trans (adjSwap m j)).trans (adjSwap m i))) :
    IsStandard ((t.trans (adjSwap m i)).trans (adjSwap m j)) := by
  have h1 : IsStandard (t.trans (adjSwap m i)) := by
    refine ht.trans_of_forall_lt (σ := ((adjSwap m i).trans (adjSwap m j)).trans (adjSwap m i))
      (fun a b hab h' => ?_) h
    rw [Fin.lt_def] at hab h' ⊢
    simp only [Equiv.trans_apply, val_adjSwap_apply_three i j hij] at h'
    simp only [val_adjSwap_apply]
    split_ifs at h' ⊢ <;> omega
  exact isStandard_trans_of_trans_trans h1 (fun h' => by subst h'; omega) h

/-- The exchange of `i` and `i + 1` changes the sign of the axial distance at `i`. -/
theorem axialDistance_trans_self (t : D ≃ Fin m) (i : Fin (m - 1)) :
    axialDistance (t.trans (adjSwap m i)) i = -axialDistance t i := by
  rw [axialDistance, symm_trans_adjSwap_apply, symm_trans_adjSwap_apply, axialDistance, neg_sub]
  congr 4 <;> · rw [Fin.ext_iff, val_adjSwap_apply]; simp

/-- The exchange of `j` and `j + 1` does not change the axial distance at `i` if `i` and `j` differ
by at least two. -/
theorem axialDistance_trans_of_far (t : D ≃ Fin m) {i j : Fin (m - 1)}
    (h : i.val + 2 ≤ j ∨ j.val + 2 ≤ i) :
    axialDistance (t.trans (adjSwap m j)) i = axialDistance t i := by
  rw [axialDistance, symm_trans_adjSwap_apply, symm_trans_adjSwap_apply, axialDistance]
  congr 4 <;>
  · rw [Fin.ext_iff, val_adjSwap_apply]
    simp only
    split_ifs <;> omega

/-- The exchange of `i` and `i + 1` adds the axial distance at `i` to the one at `i + 1`. -/
theorem axialDistance_trans_succ (t : D ≃ Fin m) {i j : Fin (m - 1)} (h : j.val = i + 1) :
    axialDistance (t.trans (adjSwap m i)) j = axialDistance t i + axialDistance t j := by
  have h1 : adjSwap m i ⟨j + 1, by omega⟩ = ⟨j + 1, by omega⟩ := by
    rw [Fin.ext_iff, val_adjSwap_apply]
    simp only
    split_ifs <;> omega
  have h2 : adjSwap m i ⟨j, by omega⟩ = ⟨i, by omega⟩ := by
    rw [Fin.ext_iff, val_adjSwap_apply]
    simp only
    split_ifs <;> omega
  have h3 : (⟨i + 1, by omega⟩ : Fin m) = ⟨j, by omega⟩ := Fin.ext h.symm
  rw [axialDistance, symm_trans_adjSwap_apply, symm_trans_adjSwap_apply, h1, h2, axialDistance,
    axialDistance, h3]
  ring

/-- The exchange of `i + 1` and `i + 2` adds the axial distance at `i + 1` to the one at `i`. -/
theorem axialDistance_trans_pred (t : D ≃ Fin m) {i j : Fin (m - 1)} (h : j.val = i + 1) :
    axialDistance (t.trans (adjSwap m j)) i = axialDistance t i + axialDistance t j := by
  have h1 : adjSwap m j ⟨i + 1, by omega⟩ = ⟨j + 1, by omega⟩ := by
    rw [Fin.ext_iff, val_adjSwap_apply]
    simp only
    split_ifs <;> omega
  have h2 : adjSwap m j ⟨i, by omega⟩ = ⟨i, by omega⟩ := by
    rw [Fin.ext_iff, val_adjSwap_apply]
    simp only
    split_ifs <;> omega
  have h3 : (⟨i + 1, by omega⟩ : Fin m) = ⟨j, by omega⟩ := Fin.ext h.symm
  rw [axialDistance, symm_trans_adjSwap_apply, symm_trans_adjSwap_apply, h1, h2, axialDistance,
    axialDistance, h3]
  ring

/-- In a convex shape the axial distances of a standard filling do not vanish. -/
theorem axialDistance_ne_zero (hD : (D : Set (ℕ × ℕ)).OrdConnected) (ht : IsStandard t)
    (i : Fin (m - 1)) : axialDistance t i ≠ 0 := fun h => by
  have := ht.add_two_lt_of_content_eq hD (sub_eq_zero.1 h).symm (by simp [Fin.lt_def])
  simp at this

/-- In a convex shape the cells of the numbers `i` and `i + 2` of a standard filling have different
contents. -/
theorem axialDistance_add_ne_zero (hD : (D : Set (ℕ × ℕ)).OrdConnected) (ht : IsStandard t)
    {i j : Fin (m - 1)} (hij : j.val = i + 1) :
    axialDistance t i + axialDistance t j ≠ 0 := fun h => by
  have hj : (⟨j, by omega⟩ : Fin m) = ⟨i + 1, by omega⟩ := Fin.ext hij
  rw [axialDistance, axialDistance, hj] at h
  have := ht.add_two_lt_of_content_eq hD (c := t.symm ⟨i, by omega⟩)
    (d := t.symm ⟨j + 1, by omega⟩) (by omega) (by simp [Fin.lt_def]; omega)
  simp only [Equiv.apply_symm_apply] at this
  omega

/-- If the numbers `i` and `i + 1` of a standard filling of a convex shape cannot be exchanged, then
they stand next to each other in a row or in a column. -/
theorem axialDistance_eq_of_not_isStandard (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (ht : IsStandard t) (i : Fin (m - 1)) (h : ¬ IsStandard (t.trans (adjSwap m i))) :
    axialDistance t i = 1 ∨ axialDistance t i = -1 := by
  have key : ∀ c d : D, t c < t d → ¬ adjSwap m i (t c) < adjSwap m i (t d) →
      t.symm ⟨i, by omega⟩ = c ∧ t.symm ⟨i + 1, by omega⟩ = d := by
    intro c d h1 h2
    rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, Fin.ext_iff, Fin.ext_iff]
    rw [Fin.lt_def] at h1 h2
    rw [val_adjSwap_apply, val_adjSwap_apply] at h2
    split_ifs at h2 <;> simp only <;> omega
  simp only [IsStandard, IsRowStandard, IsColumnStandard, not_and_or, not_forall,
    Equiv.trans_apply] at h
  unfold axialDistance content
  rcases h with ⟨c, d, h1, h2, h3⟩ | ⟨c, d, h1, h2, h3⟩
  · left
    obtain ⟨hc, hd⟩ := key c d (ht.1 c d h1 h2) h3
    rw [hc, hd]
    suffices d.1.2 = c.1.2 + 1 by omega
    by_contra hne
    have hz : ((c.1.1, c.1.2 + 1) : ℕ × ℕ) ∈ D :=
      hD.out c.2 d.2 ⟨Prod.le_def.2 ⟨le_rfl, Nat.le_succ _⟩, Prod.le_def.2 ⟨h1.le, h2⟩⟩
    have h4 := ht.1 c ⟨_, hz⟩ rfl (Nat.lt_succ_self _)
    have h5 := ht.1 ⟨_, hz⟩ d h1 (by simp only; omega)
    rw [Equiv.symm_apply_eq] at hc hd
    rw [← hc, Fin.lt_def] at h4
    rw [← hd, Fin.lt_def] at h5
    simp only at h4 h5
    omega
  · right
    obtain ⟨hc, hd⟩ := key c d (ht.2 c d h1 h2) h3
    rw [hc, hd]
    suffices d.1.1 = c.1.1 + 1 by omega
    by_contra hne
    have hz : ((c.1.1 + 1, c.1.2) : ℕ × ℕ) ∈ D :=
      hD.out c.2 d.2 ⟨Prod.le_def.2 ⟨Nat.le_succ _, le_rfl⟩, Prod.le_def.2 ⟨h2, h1.le⟩⟩
    have h4 := ht.2 c ⟨_, hz⟩ rfl (Nat.lt_succ_self _)
    have h5 := ht.2 ⟨_, hz⟩ d h1 (by simp only; omega)
    rw [Equiv.symm_apply_eq] at hc hd
    rw [← hc, Fin.lt_def] at h4
    rw [← hd, Fin.lt_def] at h5
    simp only at h4 h5
    omega

end Filling

/-! ### The coefficients -/

section Coefficients

variable {K : Type*} [Field K] {q : K}

/-- `[0]_q = 0`. -/
theorem quantumInteger_zero (q : K) : quantumInteger q 0 = 0 := by
  simp [quantumInteger]

/-- `(q - 1) [d]_q = q ^ d - 1`. -/
theorem sub_one_mul_quantumInteger (q : K) (d : ℤ) : (q - 1) * quantumInteger q d = q ^ d - 1 := by
  unfold quantumInteger
  split_ifs with h
  · simp [h]
  · rw [mul_div_cancel₀ _ (sub_ne_zero.2 h)]

/-- `[1]_q = 1`. -/
theorem quantumInteger_one (q : K) : quantumInteger q 1 = 1 := by
  unfold quantumInteger
  split_ifs with h
  · simp
  · simp [div_self (sub_ne_zero.2 h)]

/-- The sum rule `[d + e]_q = [d]_q + q ^ d [e]_q`. -/
theorem quantumInteger_add (h0 : q ≠ 0) (d e : ℤ) :
    quantumInteger q (d + e) = quantumInteger q d + q ^ d * quantumInteger q e := by
  unfold quantumInteger
  by_cases hq : q = 1
  · subst hq; simp
  · have h := sub_ne_zero.2 hq
    rw [if_neg hq, if_neg hq, if_neg hq, zpow_add₀ h0]
    field_simp
    ring

/-- The rule for negatives, `[-d]_q = -q ^ (-d) [d]_q`. -/
theorem quantumInteger_neg (h0 : q ≠ 0) (d : ℤ) :
    quantumInteger q (-d) = -(q ^ (-d) * quantumInteger q d) := by
  have h := quantumInteger_add h0 (-d) d
  rw [neg_add_cancel, quantumInteger_zero] at h
  linear_combination -h

/-- The diagonal coefficient at axial distance `d`. -/
noncomputable def diagCoeff (q : K) (d : ℤ) : K :=
  q ^ d / quantumInteger q d

/-- The other coefficient at axial distance `d`. -/
noncomputable def offCoeff (q : K) (d : ℤ) : K :=
  quantumInteger q (d + 1) / quantumInteger q d

/-- The diagonal coefficients at opposite axial distances add up to `q - 1`. -/
theorem diagCoeff_neg (hq : IsGeneric q) {d : ℤ} (hd : d ≠ 0) :
    diagCoeff q (-d) = q - 1 - diagCoeff q d := by
  have h := hq.2 d hd
  have h' := zpow_ne_zero d hq.1
  have e := sub_one_mul_quantumInteger q d
  rw [diagCoeff, diagCoeff, quantumInteger_neg hq.1, zpow_neg]
  field_simp
  linear_combination -e

/-- The two-by-two block of a generator has determinant `-q`. -/
theorem offCoeff_mul_neg (hq : IsGeneric q) {d : ℤ} (hd : d ≠ 0) :
    offCoeff q d * offCoeff q (-d) = q + diagCoeff q d * diagCoeff q (-d) := by
  have h := hq.2 d hd
  have h' := zpow_ne_zero d hq.1
  have e := sub_one_mul_quantumInteger q d
  rw [diagCoeff, diagCoeff, offCoeff, offCoeff, quantumInteger_add hq.1,
    quantumInteger_add hq.1, quantumInteger_neg hq.1, zpow_neg, quantumInteger_one]
  field_simp
  linear_combination -quantumInteger q d * e

/-- The product of two diagonal coefficients. -/
theorem diagCoeff_mul (hq : IsGeneric q) {d e : ℤ} (hd : d ≠ 0) (he : e ≠ 0) (hde : d + e ≠ 0) :
    diagCoeff q d * diagCoeff q e =
      diagCoeff q (d + e) * (diagCoeff q d + diagCoeff q e - (q - 1)) := by
  have h := hq.2 d hd
  have h' := hq.2 e he
  have h'' := hq.2 _ hde
  have hd' := zpow_ne_zero d hq.1
  have he' := zpow_ne_zero e hq.1
  have e2 := sub_one_mul_quantumInteger q e
  rw [quantumInteger_add hq.1] at h''
  rw [diagCoeff, diagCoeff, diagCoeff, quantumInteger_add hq.1, zpow_add₀ hq.1]
  field_simp
  linear_combination quantumInteger q d * e2

end Coefficients

/-! ### The relations -/

section Relations

variable {K : Type*} [Field K] {q : K} {D : Finset (ℕ × ℕ)} {m : ℕ} {t : D ≃ Fin m}

/-- The vector of a filling that is not standard vanishes. -/
theorem tableauVector_of_not (h : ¬ IsStandard t) : tableauVector K t = 0 :=
  dif_neg h

/-- The vector of a standard tableau is the basis vector. -/
theorem tableauVector_val (t : StandardTableau D m) :
    tableauVector K t.1 = Finsupp.single t 1 :=
  dif_pos t.2

/-- The action of a generator on the vector of a standard filling. -/
theorem seminormalOperator_apply (ht : IsStandard t) (i : Fin (m - 1)) :
    seminormalOperator q i (tableauVector K t) =
      diagCoeff q (axialDistance t i) • tableauVector K t +
        offCoeff q (axialDistance t i) • tableauVector K (t.trans (adjSwap m i)) := by
  have h := tableauVector_val (K := K) ⟨t, ht⟩
  rw [show tableauVector K t = Finsupp.single ⟨t, ht⟩ 1 from h, seminormalOperator,
    Finsupp.linearCombination_single, one_smul, ← h]
  rfl

/-- Two operators on the vector space on the standard tableaux are equal if they agree on the
vectors of standard fillings. -/
theorem end_ext {f g : Module.End K (StandardTableau D m →₀ K)}
    (h : ∀ t : D ≃ Fin m, IsStandard t → f (tableauVector K t) = g (tableauVector K t)) :
    f = g :=
  Finsupp.lhom_ext fun t c => by
    have := h t.1 t.2
    rw [tableauVector_val] at this
    rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, this]

/-- The action of a generator on the vector of a standard filling with `i` and `i + 1` exchanged.
The last coefficient is `0` if the filling after the exchange is not standard. -/
theorem exists_seminormalOperator_apply_trans (hq : IsGeneric q)
    (hD : (D : Set (ℕ × ℕ)).OrdConnected) (ht : IsStandard t) (i : Fin (m - 1)) :
    ∃ c : K, offCoeff q (axialDistance t i) * c = q + diagCoeff q (axialDistance t i) *
        (q - 1 - diagCoeff q (axialDistance t i)) ∧
      seminormalOperator q i (tableauVector K (t.trans (adjSwap m i))) =
        (q - 1 - diagCoeff q (axialDistance t i)) • tableauVector K (t.trans (adjSwap m i)) +
          c • tableauVector K t := by
  have hd := axialDistance_ne_zero hD ht i
  have hmul := offCoeff_mul_neg hq hd
  rw [diagCoeff_neg hq hd] at hmul
  by_cases h : IsStandard (t.trans (adjSwap m i))
  · refine ⟨_, hmul, ?_⟩
    have ht' : (t.trans (adjSwap m i)).trans (adjSwap m i) = t := by
      ext c
      simp [adjSwap]
    rw [seminormalOperator_apply h, axialDistance_trans_self, diagCoeff_neg hq hd, ht']
  · refine ⟨0, ?_, by rw [tableauVector_of_not h]; simp⟩
    rw [mul_zero, ← hmul]
    rcases axialDistance_eq_of_not_isStandard hD ht i h with h1 | h1 <;>
    · rw [h1]
      simp [offCoeff, quantumInteger_zero]

/-- The quadratic relation `T_i ^ 2 = (q - 1) T_i + q`. -/
theorem seminormalOperator_mul_self (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    (i : Fin (m - 1)) :
    seminormalOperator (D := D) q i * seminormalOperator q i =
      (q - 1) • seminormalOperator q i + algebraMap K _ q := end_ext fun t ht => by
  obtain ⟨c, hc, h⟩ := exists_seminormalOperator_apply_trans (K := K) hq hD ht i
  rw [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.algebraMap_end_apply,
    seminormalOperator_apply ht, map_add, map_smul, map_smul, seminormalOperator_apply ht, h]
  match_scalars
  · linear_combination hc
  · ring

/-- Generators at distance at least two commute. -/
theorem seminormalOperator_comm {i j : Fin (m - 1)} (hij : i.val + 2 ≤ j.val) :
    seminormalOperator (D := D) q i * seminormalOperator q j =
      seminormalOperator q j * seminormalOperator q i := end_ext fun t ht => by
  have key : ∀ i j : Fin (m - 1), i.val + 2 ≤ j ∨ j.val + 2 ≤ i →
      seminormalOperator q i (tableauVector K (t.trans (adjSwap m j))) =
        diagCoeff q (axialDistance t i) • tableauVector K (t.trans (adjSwap m j)) +
          offCoeff q (axialDistance t i) •
            tableauVector K ((t.trans (adjSwap m j)).trans (adjSwap m i)) := by
    intro i j hij
    by_cases h : IsStandard (t.trans (adjSwap m j))
    · rw [seminormalOperator_apply h, axialDistance_trans_of_far t hij]
    · rw [tableauVector_of_not h, tableauVector_of_not fun h' =>
        h (isStandard_trans_of_trans_trans ht (fun e => by subst e; omega) h')]
      simp
  have e : (t.trans (adjSwap m j)).trans (adjSwap m i) =
      (t.trans (adjSwap m i)).trans (adjSwap m j) :=
    congrArg (t.trans ·) (adjSwap_comm m i j hij)
  rw [Module.End.mul_apply, Module.End.mul_apply, seminormalOperator_apply ht,
    seminormalOperator_apply ht, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    seminormalOperator_apply ht, seminormalOperator_apply ht, key i j (Or.inl hij),
    key j i (Or.inr hij), e]
  module

/-- The braid relation `T_i T_j T_i = T_j T_i T_j` for `j = i + 1`. -/
theorem seminormalOperator_braid (hq : IsGeneric q) (hD : (D : Set (ℕ × ℕ)).OrdConnected)
    {i j : Fin (m - 1)} (hij : j.val = i.val + 1) :
    seminormalOperator (D := D) q i * seminormalOperator q j * seminormalOperator q i =
      seminormalOperator q j * seminormalOperator q i * seminormalOperator q j :=
  end_ext fun t ht => by
  have hne : i ≠ j := fun e => by subst e; omega
  obtain ⟨c, hc, h1⟩ := exists_seminormalOperator_apply_trans (K := K) hq hD ht i
  obtain ⟨c', hc', h2⟩ := exists_seminormalOperator_apply_trans (K := K) hq hD ht j
  have h3 : seminormalOperator q j (tableauVector K (t.trans (adjSwap m i))) =
      diagCoeff q (axialDistance t i + axialDistance t j) •
          tableauVector K (t.trans (adjSwap m i)) +
        offCoeff q (axialDistance t i + axialDistance t j) •
          tableauVector K ((t.trans (adjSwap m i)).trans (adjSwap m j)) := by
    by_cases h : IsStandard (t.trans (adjSwap m i))
    · rw [seminormalOperator_apply h, axialDistance_trans_succ t hij]
    · rw [tableauVector_of_not h, tableauVector_of_not fun h' =>
        h (isStandard_trans_of_trans_trans ht hne h')]
      simp
  have h4 : seminormalOperator q i (tableauVector K (t.trans (adjSwap m j))) =
      diagCoeff q (axialDistance t i + axialDistance t j) •
          tableauVector K (t.trans (adjSwap m j)) +
        offCoeff q (axialDistance t i + axialDistance t j) •
          tableauVector K ((t.trans (adjSwap m j)).trans (adjSwap m i)) := by
    by_cases h : IsStandard (t.trans (adjSwap m j))
    · rw [seminormalOperator_apply h, axialDistance_trans_pred t hij]
    · rw [tableauVector_of_not h, tableauVector_of_not fun h' =>
        h (isStandard_trans_of_trans_trans ht hne.symm h')]
      simp
  have h5 : seminormalOperator q i
        (tableauVector K ((t.trans (adjSwap m i)).trans (adjSwap m j))) =
      diagCoeff q (axialDistance t j) •
          tableauVector K ((t.trans (adjSwap m i)).trans (adjSwap m j)) +
        offCoeff q (axialDistance t j) •
          tableauVector K (((t.trans (adjSwap m i)).trans (adjSwap m j)).trans (adjSwap m i)) := by
    by_cases h : IsStandard ((t.trans (adjSwap m i)).trans (adjSwap m j))
    · rw [seminormalOperator_apply h, axialDistance_trans_pred _ hij, axialDistance_trans_self,
        axialDistance_trans_succ t hij, neg_add_cancel_left]
    · rw [tableauVector_of_not h, tableauVector_of_not fun h' =>
        h (isStandard_trans_trans_of_three ht (Or.inl hij) h')]
      simp
  have h6 : seminormalOperator q j
        (tableauVector K ((t.trans (adjSwap m j)).trans (adjSwap m i))) =
      diagCoeff q (axialDistance t i) •
          tableauVector K ((t.trans (adjSwap m j)).trans (adjSwap m i)) +
        offCoeff q (axialDistance t i) •
          tableauVector K (((t.trans (adjSwap m j)).trans (adjSwap m i)).trans (adjSwap m j)) := by
    by_cases h : IsStandard ((t.trans (adjSwap m j)).trans (adjSwap m i))
    · rw [seminormalOperator_apply h, axialDistance_trans_succ _ hij, axialDistance_trans_self,
        axialDistance_trans_pred t hij, add_neg_cancel_right]
    · rw [tableauVector_of_not h, tableauVector_of_not fun h' =>
        h (isStandard_trans_trans_of_three ht (Or.inr hij) h')]
      simp
  have e : ((t.trans (adjSwap m j)).trans (adjSwap m i)).trans (adjSwap m j) =
      ((t.trans (adjSwap m i)).trans (adjSwap m j)).trans (adjSwap m i) :=
    (congrArg (t.trans ·) (adjSwap_braid m i j hij.symm)).symm
  rw [e] at h6
  have hm := diagCoeff_mul hq (axialDistance_ne_zero hD ht i) (axialDistance_ne_zero hD ht j)
    (axialDistance_add_ne_zero hD ht hij)
  simp only [Module.End.mul_apply, seminormalOperator_apply ht, map_add, map_smul, h1, h2, h3, h4,
    h5, h6]
  match_scalars
  · linear_combination (diagCoeff q (axialDistance t i) - diagCoeff q (axialDistance t j)) * hm +
      diagCoeff q (axialDistance t i + axialDistance t j) * (hc - hc')
  · linear_combination offCoeff q (axialDistance t i) * hm
  · linear_combination -offCoeff q (axialDistance t j) * hm
  · ring
  · ring
  · ring

end Relations

end Published.Hecke
