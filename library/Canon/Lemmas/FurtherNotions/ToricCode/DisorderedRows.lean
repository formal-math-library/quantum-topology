/-
Rows of spins held fixed in a disordered random-bond Ising model on the Nishimori line.
-/
import Canon.Lemmas.FurtherNotions.ToricCode.FixedRows
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Fixed rows of spins without order

Two rows of spins of the `L × L` torus are held fixed, each with parallel spins. For
`3 / 14 ≤ p ≤ 1 / 2` the mean correlation of the two rows on the Nishimori line falls exponentially
with their distance, so it tends to zero for rows at opposite places of the torus, and the
random-bond Ising model is not ordered.

## Main results

* `FurtherNotions.ToricCode.meanRowCorrelation_le`: the bound for two rows.
* `FurtherNotions.ToricCode.tendsto_meanRowCorrelation_half`: the limit for opposite rows.
* `FurtherNotions.ToricCode.not_isNishimoriOrdered`: there is no order.

## See more

* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, p. 24
-/

open Finset Filter Topology EdgeTrail TorusChain

namespace FurtherNotions.ToricCode

/-! ### Walks from one row to the other -/

/-- A walk from a vertex of a set `R` ends with a walk from a vertex of `R` that does not come back
to `R`. -/
theorem exists_last_visit {V ι : Type*} [DecidableEq V] {s t : ι → V} (R : Set V) {u v : V}
    {l : List ι} (hu : u ∈ R) (h : IsWalk s t u l v) :
    ∃ w ∈ R, ∃ q, q <:+ l ∧ IsWalk s t w q v ∧
      ∀ l₁ e l₂ m, q = l₁ ++ e :: l₂ → IsWalk s t w l₁ m → other s t e m ∉ R := by
  classical
  obtain ⟨q, hq, hmin⟩ := exists_min_image
    (l.tails.toFinset.filter fun q => ∃ w ∈ R, IsWalk s t w q v) List.length
    ⟨l, by simpa using ⟨u, hu, h⟩⟩
  simp only [mem_filter, List.mem_toFinset, List.mem_tails] at hq hmin
  obtain ⟨hql, w, hw, hwq⟩ := hq
  refine ⟨w, hw, q, hql, hwq, ?_⟩
  rintro l₁ e l₂ m rfl hm hR
  obtain ⟨m', hm', h'⟩ := exists_isWalk_of_append hwq
  obtain rfl := isWalk_unique hm hm'
  have h1 : l₂ <:+ l₁ ++ e :: l₂ := ⟨l₁ ++ [e], by simp⟩
  have h2 := hmin l₂ ⟨h1.trans hql, _, hR, h'.2⟩
  rw [List.length_append, List.length_cons] at h2
  omega

variable {L : ℕ}

/-- The face on the first side of an edge. -/
abbrev fstFace (e : ZMod L × ZMod L × Fin 2) : ZMod L × ZMod L := (ToricCode.edgeFaces L e).1

/-- The face on the second side of an edge. -/
abbrev sndFace (e : ZMod L × ZMod L × Fin 2) : ZMod L × ZMod L := (ToricCode.edgeFaces L e).2

variable [NeZero L]

/-- An edge leads from a row to itself or to the next one. -/
theorem natAbs_other_le {e : ZMod L × ZMod L × Fin 2} {w : ZMod L × ZMod L}
    (h : fstFace e = w ∨ sndFace e = w) :
    (other fstFace sndFace e w).2.valMinAbs.natAbs ≤ w.2.valMinAbs.natAbs + 1 := by
  have h1 : (1 : ZMod L).valMinAbs.natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod L).trans_le (Nat.mod_le 1 L))
  have hadd : ∀ b c : ZMod L, c.valMinAbs.natAbs ≤ 1 →
      (b + c).valMinAbs.natAbs ≤ b.valMinAbs.natAbs + 1 := fun b c hc =>
    (ZMod.natAbs_valMinAbs_add_le b c).trans ((Int.natAbs_add_le _ _).trans (by omega))
  have hsub : ∀ b : ZMod L, (b - 1).valMinAbs.natAbs ≤ b.valMinAbs.natAbs + 1 ∧
      b.valMinAbs.natAbs ≤ (b - 1).valMinAbs.natAbs + 1 := fun b =>
    ⟨sub_eq_add_neg b 1 ▸ hadd b (-1) (by rwa [ZMod.natAbs_valMinAbs_neg]),
      by simpa using hadd (b - 1) 1 h1⟩
  have hside : (sndFace e).2.valMinAbs.natAbs ≤ (fstFace e).2.valMinAbs.natAbs + 1 ∧
      (fstFace e).2.valMinAbs.natAbs ≤ (sndFace e).2.valMinAbs.natAbs + 1 := by
    obtain ⟨a, b, d⟩ := e
    clear h
    revert d
    exact Fin.forall_fin_two.2 ⟨hsub b, Nat.le_succ _, Nat.le_succ _⟩
  unfold other
  split_ifs with h'
  · exact h' ▸ hside.1
  · exact h.resolve_left h' ▸ hside.2

/-- A walk of `n` edges leads at most `n` rows away. -/
theorem natAbs_le_of_isWalk {l : List (ZMod L × ZMod L × Fin 2)} {u v : ZMod L × ZMod L}
    (h : IsWalk fstFace sndFace u l v) :
    v.2.valMinAbs.natAbs ≤ u.2.valMinAbs.natAbs + l.length := by
  induction l generalizing u with
  | nil => exact (congrArg (fun w => w.2.valMinAbs.natAbs) h).ge
  | cons e l ih =>
    have := ih h.2
    have := natAbs_other_le h.1
    rw [List.length_cons]
    omega

/-- The edges inside the rows `0` and `k`. -/
def rowEdges (k : ZMod L) : Finset (ZMod L × ZMod L × Fin 2) :=
  {e | e.2.2 = 1 ∧ (e.2.1 = 0 ∨ e.2.1 = k)}

/-- **Crossing the rows between.** A trail from the row `0` to the row `k` passes through a trail
that starts in the row `0`, has as many edges as there are steps between the rows, and does not use
edges inside the two rows. -/
theorem exists_crossing {k : ZMod L} {l : List (ZMod L × ZMod L × Fin 2)} (hl : l.Nodup)
    (h : IsWalk fstFace sndFace (0, 0) l (0, k)) :
    ∃ a, ∃ q ∈ walks fstFace sndFace k.valMinAbs.natAbs (a, 0),
      q.Nodup ∧ Disjoint q.toFinset (rowEdges k) ∧ ∀ e ∈ q, e ∈ l := by
  obtain ⟨⟨a, _⟩, rfl, q, hql, hq, hlast⟩ :=
    exists_last_visit {w : ZMod L × ZMod L | w.2 = 0} rfl h
  set d := k.valMinAbs.natAbs
  have hlen : d ≤ q.length := by simpa using natAbs_le_of_isWalk hq
  have hdrop := List.take_append_drop d q
  obtain ⟨m, hm, -⟩ := exists_isWalk_of_append (hdrop.symm ▸ hq)
  have hwalk := hm.mem_walks
  rw [List.length_take_of_le hlen] at hwalk
  refine ⟨a, q.take d, hwalk, (hl.sublist hql.sublist).sublist (List.take_sublist d q),
    disjoint_left.2 fun e he heO => ?_, fun e he => hql.subset (List.mem_of_mem_take he)⟩
  obtain ⟨l₁, l₂, h12⟩ := List.append_of_mem (List.mem_toFinset.1 he)
  obtain ⟨w, hw, hw'⟩ := exists_isWalk_of_append (h12 ▸ hm)
  have hlt : l₁.length < d := by
    have := congrArg List.length h12
    rw [List.length_take_of_le hlen, List.length_append, List.length_cons] at this
    omega
  have hsame : w.2 = e.2.1 ∧ (other fstFace sndFace e w).2 = e.2.1 := by
    obtain ⟨b, c, j⟩ := e
    obtain rfl : j = 1 := (mem_filter.1 heO).2.1
    refine ⟨hw'.1.elim (fun h => h ▸ rfl) fun h => h ▸ rfl, ?_⟩
    unfold other
    split_ifs <;> rfl
  rcases (mem_filter.1 heO).2.2 with h0 | hk
  · refine hlast l₁ e (l₂ ++ q.drop d) w ?_ hw (hsame.2.trans h0)
    rw [← List.cons_append, ← List.append_assoc, ← h12, hdrop]
  · have := natAbs_le_of_isWalk hw
    rw [hsame.1.trans hk, ZMod.valMinAbs_zero, Int.natAbs_zero, zero_add] at this
    exact hlt.not_ge this

/-! ### The bound -/

/-- The indicator of the configurations with both rows held fixed and the row `0` up. -/
noncomputable def fixedRows (k : ZMod L) (x : ZMod L × ZMod L → ZMod 2) : ℝ :=
  by classical exact (if x ∈ offRows k then 1 else 0) + if x + upperRows k ∈ offRows k then 1 else 0

open scoped Classical in
/-- A sum over the configurations with both rows held fixed. -/
theorem sum_fixedRows_mul (k : ZMod L) (f : (ZMod L × ZMod L → ZMod 2) → ℝ) :
    ∑ x, fixedRows k x * f x =
      ∑ x with x ∈ offRows k, f x + ∑ x with x ∈ offRows k, f (x + upperRows k) := by
  simp only [fixedRows, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_filter]
  refine congrArg _ (Fintype.sum_equiv (Equiv.addRight (upperRows k)) _ _ fun x => ?_)
  rw [Equiv.coe_addRight, add_assoc, ZModModule.add_self, add_zero]

/-- Reversing whole rows of spins keeps the rows fixed. -/
theorem respects_fixedRows {k : ZMod L} (hk : k ≠ 0) :
    Respects fstFace sndFace (rowEdges k) (0, 0) (fixedRows k) := by
  intro y hy hO x
  have hrow : ∀ b : ZMod L, b = 0 ∨ b = k → ∀ a, y (a, b) = y (0, b) := fun b hb =>
    eq_zero_of_add_one (fun a => y (a, b)) fun a => by
      have h : y (a + 1, b) = y (a + 1 - 1, b) :=
        hO (a + 1, b, 1) (mem_filter.2 ⟨mem_univ _, rfl, hb⟩)
      rwa [add_sub_cancel_right] at h
  have h0 := hrow 0 (Or.inl rfl)
  have h1 := hrow k (Or.inr rfl)
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (y (0, k)) with h | h
  · have hmem : y ∈ offRows k := fun a => ⟨(h0 a).trans hy, (h1 a).trans h⟩
    rw [fixedRows, fixedRows, AddSubgroup.add_mem_cancel_right _ hmem, add_right_comm,
      AddSubgroup.add_mem_cancel_right _ hmem]
  · have hmem : y + upperRows k ∈ offRows k := fun a => by
      simp only [Pi.add_apply, h0, hy, h1, h, upperRows_zero hk, upperRows_self]
      exact ⟨rfl, rfl⟩
    have h2 : x + y = x + upperRows k + (y + upperRows k) := by
      rw [add_add_add_comm, ZModModule.add_self, add_zero]
    rw [fixedRows, fixedRows, add_assoc x, AddSubgroup.add_mem_cancel_right _ hmem, h2,
      AddSubgroup.add_mem_cancel_right _ hmem, add_comm]

variable {p : ℝ}

/-- The probability of a chain with the bonds at the sides of a set of faces reversed. -/
theorem bernoulliWeight_add_bonds (c : ZMod L × ZMod L × Fin 2 → ZMod 2)
    (x : ZMod L × ZMod L → ZMod 2) :
    ToricCode.bernoulliWeight p (c + bonds x) =
      ∏ e, if c e + (x (fstFace e) + x (sndFace e)) = 1 then p else 1 - p := by
  refine prod_congr rfl fun e _ => ?_
  change (if c e + (x (fstFace e) + x (sndFace e)) = 0 then 1 - p else p) = _
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c e + (x (fstFace e) + x (sndFace e)))
    with h | h <;> simp [h]

open scoped Classical in
/-- The score of the product of a spin of the row `0` and a spin of the row `k`, with both rows held
fixed. -/
theorem score_fixedRows {k : ZMod L} (hk : k ≠ 0) (c : ZMod L × ZMod L × Fin 2 → ZMod 2) :
    score (fun x => spin (x (0, 0) + x (0, k))) (fun x => fixedRows k x *
        ∏ e, if c e + (x (fstFace e) + x (sndFace e)) = 1 then p else 1 - p) =
      (orbitWeight (ToricCode.bernoulliWeight p) bonds (offRows k) c -
        orbitWeight (ToricCode.bernoulliWeight p) bonds (offRows k) (c + bonds (upperRows k))) ^ 2 /
      (orbitWeight (ToricCode.bernoulliWeight p) bonds (offRows k) c +
        orbitWeight (ToricCode.bernoulliWeight p) bonds (offRows k) (c + bonds (upperRows k))) := by
  have hadd : ∀ x, c + bonds (x + upperRows k) = c + bonds (upperRows k) + bonds x := fun x => by
    rw [map_add, add_right_comm, add_assoc]
  simp only [← bernoulliWeight_add_bonds]
  rw [score, sum_fixedRows_mul]
  simp only [mul_assoc, sum_fixedRows_mul, hadd]
  refine congrArg (fun r => r ^ 2 / _) ?_
  rw [orbitWeight, orbitWeight, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have h : ∀ a, x (a, 0) = 0 ∧ x (a, k) = 0 := (mem_filter.1 hx).2
  simp only [Pi.add_apply, h, upperRows_zero hk, upperRows_self]
  simp [spin, sub_eq_add_neg]

open scoped Classical in
/-- **Nishimori's identity for two rows**: the mean correlation of two fixed rows is the mean of its
square. -/
theorem card_mul_meanRowCorrelation (h0 : 0 < p) (h1 : p < 1) {k : ZMod L} (hk : k ≠ 0) :
    2 * #{x | x ∈ offRows k} * meanRowCorrelation L p k =
      ∑ c : ZMod L × ZMod L × Fin 2 → ZMod 2,
        (orbitWeight (ToricCode.bernoulliWeight p) bonds (offRows k) c -
          orbitWeight (ToricCode.bernoulliWeight p) bonds (offRows k)
            (c + bonds (upperRows k))) ^ 2 /
        (orbitWeight (ToricCode.bernoulliWeight p) bonds (offRows k) c +
          orbitWeight (ToricCode.bernoulliWeight p) bonds (offRows k)
            (c + bonds (upperRows k))) := by
  set z := bonds (upperRows k)
  set W : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ :=
    orbitWeight (ToricCode.bernoulliWeight p) bonds (offRows k) with hW
  obtain ⟨K, hK, hKω⟩ := exists_bernoulliWeight_eq (L := L) h0 h1
  have hrow : ∀ c, rowCorrelation L (ToricCode.nishimoriCoupling p) (ToricCode.bondSigns L c) k =
      (W c - W (c + z)) / (W c + W (c + z)) := fun c => by
    have h : ∀ c, W c = K * orbitWeight (boltzmann (ToricCode.nishimoriCoupling p)) bonds
        (offRows k) c := fun c => by
      simp only [hW, orbitWeight, hKω, mul_sum]
    rw [rowCorrelation, fixedRowsPartition_one, fixedRowsPartition_neg_one c hk, h, h, ← mul_sub,
      ← mul_add, mul_div_mul_left _ _ hK.ne']
  have hinv : ∀ x ∈ offRows k, ∀ c, (W (c + bonds x) - W (c + bonds x + z)) /
      (W (c + bonds x) + W (c + bonds x + z)) = (W c - W (c + z)) / (W c + W (c + z)) :=
    fun x hx c => by
      rw [add_right_comm, hW, orbitWeight_add _ _ _ hx, orbitWeight_add _ _ _ hx]
  simp only [meanRowCorrelation, hrow]
  rw [mul_assoc, card_mul_sum bonds (offRows k) hinv, two_mul]
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight z)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw [Equiv.coe_addRight, add_assoc c, ZModModule.add_self, add_zero, add_comm (W (c + z))]
  ring

/-- Each face has at most four edges. -/
theorem card_edges_le (v : ZMod L × ZMod L) :
    #{e : ZMod L × ZMod L × Fin 2 | fstFace e = v ∨ sndFace e = v} ≤ 3 + 1 := by
  refine (card_le_card (t := {(v.1, v.2, 0), (v.1, v.2, 1), (v.1, v.2 + 1, 0), (v.1 + 1, v.2, 1)})
    ?_).trans card_le_four
  rintro ⟨a, b, j⟩ h
  replace h := (mem_filter.1 h).2
  revert h j
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> rintro (rfl | rfl) <;>
    simp [fstFace, sndFace, ToricCode.edgeFaces]

/-- **Rows at a distance.** For `p ≤ 1 / 2` the mean correlation of two fixed rows is at most
`4 / 3 * L * (3 * (1 - 2 * p) ^ 2) ^ d`, where `d` is the number of steps between the rows. -/
theorem meanRowCorrelation_le (h0 : 0 < p) (h1 : p ≤ 1 / 2) {k : ZMod L} (hk : k ≠ 0) :
    meanRowCorrelation L p k ≤ 4 / 3 * L * (3 * (1 - 2 * p) ^ 2) ^ k.valMinAbs.natAbs := by
  classical
  set d := k.valMinAbs.natAbs with hd
  set P : Finset (List (ZMod L × ZMod L × Fin 2)) := univ.biUnion fun a : ZMod L =>
    {q ∈ walks fstFace sndFace d (a, 0) | q.Nodup ∧ Disjoint q.toFinset (rowEdges k)} with hP
  have hcard : (0 : ℝ) < 2 * #{x | x ∈ offRows k} :=
    mul_pos two_pos (Nat.cast_pos.2 (card_pos.2 ⟨0, by simp [(offRows k).zero_mem]⟩))
  have hν : ∀ x, 0 ≤ fixedRows k x := fun x => by
    unfold fixedRows
    split_ifs <;> norm_num
  have hsum : ∑ x, fixedRows k x = 2 * #{x | x ∈ offRows k} := by
    have := sum_fixedRows_mul k fun _ => 1
    simp only [mul_one, sum_const, nsmul_eq_mul] at this
    rw [this, two_mul]
  refine le_of_mul_le_mul_left ?_ hcard
  rw [card_mul_meanRowCorrelation h0 (by linarith) hk]
  simp only [← score_fixedRows hk]
  refine (sum_score_le h0.le h1 (P := P) (S := List.toFinset) (fun q hq hw => ?_) hν
    (respects_fixedRows hk)).trans ?_
  · obtain ⟨a, q', hq', hnd, hdis, hsub⟩ := exists_crossing hq hw
    exact ⟨q', mem_biUnion.2 ⟨a, mem_univ a, mem_filter.2 ⟨hq', hnd, hdis⟩⟩,
      fun e he => hsub e (List.mem_toFinset.1 he)⟩
  · rw [hsum]
    refine mul_le_mul_of_nonneg_left ?_ hcard.le
    have hterm : ∀ q ∈ P, ((1 - 2 * p) ^ 2) ^ #(q.toFinset \ rowEdges k) = ((1 - 2 * p) ^ 2) ^ d :=
      fun q hq => by
        obtain ⟨a, -, hq⟩ := mem_biUnion.1 hq
        obtain ⟨hq, hnd, hdis⟩ := mem_filter.1 hq
        rw [sdiff_eq_self_of_disjoint hdis, List.toFinset_card_of_nodup hnd, length_of_mem_walks hq]
    obtain ⟨m, hm⟩ : ∃ m, d = m + 1 := Nat.exists_eq_succ_of_ne_zero (by simpa [hd] using hk)
    have hcardP : P.card ≤ L * ((3 + 1) * 3 ^ m) := by
      refine (card_biUnion_le_card_mul _ _ _ fun a _ => ?_).trans_eq
        (by rw [card_univ, ZMod.card])
      refine le_trans (card_le_card fun q hq => ?_) (card_trails_le card_edges_le m (a, 0))
      exact mem_filter.2 ⟨hm ▸ (mem_filter.1 hq).1, (mem_filter.1 hq).2.1⟩
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_pow, hm]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcardP) (by positivity)).trans_eq ?_
    push_cast
    ring

/-- The mean correlation of two fixed rows is not negative. -/
theorem meanRowCorrelation_nonneg (h0 : 0 < p) (h1 : p < 1) {k : ZMod L} (hk : k ≠ 0) :
    0 ≤ meanRowCorrelation L p k := by
  classical
  have hcard : (0 : ℝ) < 2 * #{x | x ∈ offRows k} :=
    mul_pos two_pos (Nat.cast_pos.2 (card_pos.2 ⟨0, by simp [(offRows k).zero_mem]⟩))
  have hpos := orbitWeight_pos (bonds (L := L)) (offRows k)
    (ω := ToricCode.bernoulliWeight p) fun c => prod_pos fun e _ => by split_ifs <;> linarith
  refine nonneg_of_mul_nonneg_right ?_ hcard
  rw [card_mul_meanRowCorrelation h0 h1 hk]
  exact sum_nonneg fun c _ => div_nonneg (sq_nonneg _) (add_pos (hpos _) (hpos _)).le

/-- **No order between opposite rows.** For `3 / 14 ≤ p ≤ 1 / 2` the mean correlation of two fixed
rows at opposite places of the torus tends to zero. -/
theorem tendsto_meanRowCorrelation_half (h0 : 3 / 14 ≤ p) (h1 : p ≤ 1 / 2) :
    Tendsto (fun n : ℕ => meanRowCorrelation (n + 2) p (((n + 2) / 2 : ℕ) : ZMod (n + 2))) atTop
      (𝓝 0) := by
  have hval : ∀ n : ℕ, (((n + 2) / 2 : ℕ) : ZMod (n + 2)).val = (n + 2) / 2 := fun n =>
    ZMod.val_cast_of_lt (by omega)
  have hne : ∀ n : ℕ, (((n + 2) / 2 : ℕ) : ZMod (n + 2)) ≠ 0 := fun n h => by
    have := hval n
    rw [h, ZMod.val_zero] at this
    omega
  have hdist : ∀ n : ℕ, (((n + 2) / 2 : ℕ) : ZMod (n + 2)).valMinAbs.natAbs = (n + 2) / 2 :=
    fun n => by rw [ZMod.valMinAbs_natAbs_eq_min, hval]; omega
  have hlim : Tendsto (fun m : ℕ => 4 / 3 * (2 * (m ^ 1 * (48 / 49 : ℝ) ^ m) + (48 / 49) ^ m)) atTop
      (𝓝 0) := by
    simpa using (((tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 (r := 48 / 49)
      (by rw [abs_of_pos] <;> norm_num)).const_mul 2).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (48 / 49 : ℝ)) (by norm_num)
          (by norm_num))).const_mul (4 / 3)
  refine squeeze_zero (fun n => meanRowCorrelation_nonneg (by linarith) (by linarith) (hne n))
    (fun n => ?_) (hlim.comp ((Nat.tendsto_div_const_atTop two_ne_zero).comp
      (tendsto_add_atTop_nat 2)))
  refine (meanRowCorrelation_le (by linarith) h1 (hne n)).trans ?_
  rw [hdist]
  change _ ≤ 4 / 3 * (2 * ((((n + 2) / 2 : ℕ) : ℝ) ^ 1 * (48 / 49 : ℝ) ^ ((n + 2) / 2)) +
    (48 / 49) ^ ((n + 2) / 2))
  have hL : ((n + 2 : ℕ) : ℝ) ≤ 2 * ((n + 2) / 2 : ℕ) + 1 := by
    exact_mod_cast (by omega : n + 2 ≤ 2 * ((n + 2) / 2) + 1)
  have hpow : (3 * (1 - 2 * p) ^ 2) ^ ((n + 2) / 2) ≤ (48 / 49 : ℝ) ^ ((n + 2) / 2) :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hL (by norm_num)) hpow (by positivity)
    (by positivity)).trans_eq (by ring)

/-- **No order for large `p`**: for `3 / 14 ≤ p ≤ 1 / 2` the random-bond Ising model is not ordered,
since opposite rows of spins would be parallel. -/
theorem not_isNishimoriOrdered (h0 : 3 / 14 ≤ p) (h1 : p ≤ 1 / 2) :
    ¬ToricCode.IsNishimoriOrdered p := fun h =>
  zero_ne_one (tendsto_nhds_unique (tendsto_meanRowCorrelation_half h0 h1)
    (tendsto_meanRowCorrelation (by linarith) (by linarith) h _))

end FurtherNotions.ToricCode
