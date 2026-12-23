/-
From a standard basis with a tight vector to its pairing graph.
-/
import Canon.Lemmas.Greene.Gappy.Bridge
import Canon.Lemmas.Greene.Tight.Graph
import Canon.Lemmas.Greene.Tight.Intervals

/-!
# The pairing graph of a standard basis with a tight vector

If the lattice orthogonal to a changemaker with a tight index is isometric to a sum of linear
lattices, the supports of the other standard vectors, abutting of the intervals and lying inside
the tight interval form a graph in the sense of `Tight.IsTightGraph`.

## Main definitions

* `Greene.Tight.Abutting`, `Within`: the two relations on indices.

## Main statements

* `Greene.Tight.isTightGraph`: the graph properties.
-/

open Finset

namespace Greene.Tight

open Gappy

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} (M : LinearModel σ) (h : IsChangemaker σ) (T : Idx n)

/-- The intervals of two indices abut. -/
def Abutting (i j : ℕ) : Prop :=
  ∃ (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n), (M.graph h).Adj (idx i hi) (idx j hj)

/-- The interval of an index other than that of `T` has a vertex of norm at least three inside
that of `T`. -/
def Within (j : ℕ) : Prop :=
  ∃ hj : 1 ≤ j ∧ j ≤ n, idx j hj ≠ T ∧ M.Inside h (idx j hj) T

variable {M h T}

/-- The index of a value. -/
theorem idx_val (x : Idx n) :
    idx (n := n) ((x : Fin (n + 1)) : ℕ)
      ⟨Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 x.2), Nat.lt_succ_iff.1 (x : Fin (n + 1)).isLt⟩ =
      x :=
  Subtype.ext (Fin.ext rfl)

/-- An index other than the tight one is not tight. -/
theorem not_isTightAt_idx (M : LinearModel σ) (h : IsChangemaker σ) (hT : IsTightAt σ T) {j : ℕ}
    (hj : Other ((T : Fin (n + 1)) : ℕ) n j) :
    idx j ⟨hj.1, hj.2.1⟩ ≠ T ∧ ¬ IsTightAt σ (idx (n := n) j ⟨hj.1, hj.2.1⟩) := by
  have hne : idx j ⟨hj.1, hj.2.1⟩ ≠ T := fun e =>
    hj.2.2 (congrArg (fun x : Idx n => ((x : Fin (n + 1)) : ℕ)) e)
  exact ⟨hne, fun hj' => hne (M.eq_of_isTightAt h hj' hT)⟩

/-- An index different from the tight one, as a number. -/
theorem other_of_idx_ne {j : ℕ} {hj : 1 ≤ j ∧ j ≤ n} (h : idx j hj ≠ T) :
    Other ((T : Fin (n + 1)) : ℕ) n j :=
  ⟨hj.1, hj.2, fun e => h (Subtype.ext (Fin.ext e))⟩

/-- The norm of a vector that is not tight. -/
theorem norm_eq_card (M : LinearModel σ) (h : IsChangemaker σ) (hT : IsTightAt σ T) {j : ℕ}
    (hj : Other ((T : Fin (n + 1)) : ℕ) n j) :
    standardVector σ (idx (n := n) j ⟨hj.1, hj.2.1⟩) ⬝ᵥ
        standardVector σ (idx (n := n) j ⟨hj.1, hj.2.1⟩) = (supports σ j).card + 1 := by
  rw [IsChangemaker.dotProduct_self_of_not_isTightAt (not_isTightAt_idx M h hT hj).2, supports,
    dif_pos (Nat.lt_succ_iff.2 hj.2.1), card_map]
  rfl

/-- A vector of norm at least three is one with two indices in its support. -/
theorem heavy_iff (M : LinearModel σ) (h : IsChangemaker σ) (hT : IsTightAt σ T) {j : ℕ}
    (hj : Other ((T : Fin (n + 1)) : ℕ) n j) :
    3 ≤ standardVector σ (idx (n := n) j ⟨hj.1, hj.2.1⟩) ⬝ᵥ
        standardVector σ (idx (n := n) j ⟨hj.1, hj.2.1⟩) ↔ Heavy (supports σ) j := by
  rw [norm_eq_card M h hT hj, Heavy]
  omega

/-- The pairing of two vectors that are not tight. -/
theorem dotProduct_eq_pairing (M : LinearModel σ) (h : IsChangemaker σ) (hT : IsTightAt σ T)
    {i j : ℕ} (hi : Other ((T : Fin (n + 1)) : ℕ) n i) (hj : Other ((T : Fin (n + 1)) : ℕ) n j)
    (hij : i < j) :
    standardVector σ (idx (n := n) i ⟨hi.1, hi.2.1⟩) ⬝ᵥ
        standardVector σ (idx (n := n) j ⟨hj.1, hj.2.1⟩) = pairing (supports σ) i j := by
  have hjn := hj.2.1
  rw [IsChangemaker.dotProduct_standardVector_eq_card (not_isTightAt_idx M h hT hi).2
    (not_isTightAt_idx M h hT hj).2 (by simpa [idx, Fin.lt_def] using hij), pairing, supports,
    supports, dif_pos (show i < n + 1 by omega), dif_pos (show j < n + 1 by omega), ← map_inter,
    card_map]
  have e : (idx i ⟨hi.1, hi.2.1⟩ : Fin (n + 1)) ∈ maxSet σ (idx (n := n) j ⟨hj.1, hj.2.1⟩) ↔
      i ∈ (maxSet σ ⟨j, by omega⟩).map Fin.valEmbedding :=
    ⟨fun hm => mem_map.2 ⟨_, hm, rfl⟩, fun hm => by
      obtain ⟨x, hx, hxi⟩ := mem_map.1 hm
      rwa [show (idx i ⟨hi.1, hi.2.1⟩ : Fin (n + 1)) = x from Fin.ext hxi.symm]⟩
  rw [if_congr e rfl rfl]
  rfl

/-- The pairing of a vector with the tight one. -/
theorem dotProduct_eq_tightPairing (M : LinearModel σ) (h : IsChangemaker σ) (hT : IsTightAt σ T)
    {j : ℕ} (hj : Other ((T : Fin (n + 1)) : ℕ) n j) :
    standardVector σ (idx (n := n) j ⟨hj.1, hj.2.1⟩) ⬝ᵥ standardVector σ T =
      tightPairing (supports σ) ((T : Fin (n + 1)) : ℕ) j := by
  obtain ⟨hne, hnt⟩ := not_isTightAt_idx M h hT hj
  set J : Fin (n + 1) := (idx (n := n) j ⟨hj.1, hj.2.1⟩ : Fin (n + 1)) with hJ
  have hJv : (J : ℕ) = j := rfl
  have hT0 : ((T : Fin (n + 1)) : ℕ) ≠ 0 := Fin.val_ne_zero_iff.2 T.2
  have val : ∀ x : Fin (n + 1), standardVector σ T x =
      (if (x : ℕ) < ((T : Fin (n + 1)) : ℕ) then 1 else 0) + (if x = 0 then 1 else 0) -
        (if x = (T : Fin (n + 1)) then 1 else 0) := fun x => by
    rw [standardVector_of_isTightAt hT]
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> omega
  rw [IsChangemaker.dotProduct_standardVector_of_not_isTightAt hnt, val J]
  simp only [val, sum_sub_distrib, sum_add_distrib, sum_ite_eq']
  rw [sum_boole]
  have hcard : ((maxSet σ J).filter fun x : Fin (n + 1) => (x : ℕ) < ((T : Fin (n + 1)) : ℕ)).card =
      (supports σ j ∩ range ((T : Fin (n + 1)) : ℕ)).card := by
    rw [← card_map Fin.valEmbedding]
    congr 1
    ext y
    simp only [mem_map, mem_filter, mem_inter, mem_range, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
      exact ⟨hJv ▸ mem_supports.2 hx, hxt⟩
    · rintro ⟨hy, hyt⟩
      refine ⟨⟨y, by omega⟩, ⟨mem_supports.1 ?_, hyt⟩, rfl⟩
      exact hJv.symm ▸ hy
  have h0 : (0 : Fin (n + 1)) ∈ maxSet σ J ↔ 0 ∈ supports σ j := by
    rw [← hJv, ← mem_supports, Fin.val_zero]
  have hmt : (T : Fin (n + 1)) ∈ maxSet σ J ↔ ((T : Fin (n + 1)) : ℕ) ∈ supports σ j := by
    rw [← hJv, ← mem_supports]
  have htlt : ((T : Fin (n + 1)) : ℕ) ∈ supports σ j → ((T : Fin (n + 1)) : ℕ) < j := fun hm =>
    hJv ▸ Fin.lt_def.1 (lt_of_mem_maxSet (hmt.2 hm))
  have hj0 : J ≠ 0 := (idx (n := n) j ⟨hj.1, hj.2.1⟩).2
  have hjT : J ≠ (T : Fin (n + 1)) := fun e => hne (Subtype.ext e)
  rw [tightPairing, hcard, if_congr h0 rfl rfl, if_congr hmt rfl rfl, if_neg hj0, if_neg hjT, hJv]
  by_cases hm : ((T : Fin (n + 1)) : ℕ) ∈ supports σ j
  · have := htlt hm
    simp only [hm, or_true, if_true]
    split_ifs <;> omega
  · simp only [hm, or_false, if_false]
    split_ifs <;> omega

/-- `Abutting` is the graph. -/
theorem abutting_iff {i j : ℕ} (hi : 1 ≤ i ∧ i ≤ n) (hj : 1 ≤ j ∧ j ≤ n) :
    Abutting M h i j ↔ (M.graph h).Adj (idx i hi) (idx j hj) :=
  ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨hi, hj, e⟩⟩

/-- `Abutting` with the tight index. -/
theorem abutting_tight_iff {j : ℕ} (hj : 1 ≤ j ∧ j ≤ n) :
    Abutting M h ((T : Fin (n + 1)) : ℕ) j ↔ (M.graph h).Adj T (idx j hj) := by
  conv_rhs => rw [← idx_val T]
  exact abutting_iff _ hj

/-- A chain of numbers is a chain of indices. -/
theorem connects_of_chain {P : ℕ → Prop} {Q : Idx n → Prop}
    (hPQ : ∀ x (hx : 1 ≤ x ∧ x ≤ n), P x → Q (idx x hx)) {a b : ℕ}
    (hc : Chain (Abutting M h) P a b) (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) :
    M.Connects h Q (idx a ha) (idx b hb) := by
  induction hc with
  | refl => exact .refl
  | @tail c d _ e ih =>
    obtain ⟨⟨hc', _, e1⟩, e2, e3⟩ := e
    exact .tail (ih hc') ⟨e1, hPQ c hc' e2, hPQ _ hb e3⟩

/-- A vertex inside the tight interval of an index other than it makes the tight vector
breakable and that vector of norm at least three. -/
theorem three_le_and_breakable_of_inside (hT : IsTightAt σ T) {x : Idx n} (hx : x ≠ T)
    (hin : M.Inside h x T) :
    3 ≤ standardVector σ x ⬝ᵥ standardVector σ x ∧ ¬ h.Unbreakable T := by
  refine ⟨?_, fun hu => M.separated_unbreakable h x T (M.unbreakable_of_ne h hT hx) hu hx hin⟩
  obtain ⟨z, hz, -⟩ := hin
  rw [← M.form_interval_self h x, LinearLatticeData.Interval.form_self]
  have hz' := mem_filter.1 hz
  have := single_le_sum (f := fun m => (M.data.excess m : ℤ))
    (fun m _ => Int.natCast_nonneg _) hz'.1
  simp only [LinearLatticeData.Interval.commonExcess, max_self, min_self]
  omega

/-- A vector of norm at least three has one vertex, whose excess is one less than the support. -/
theorem exists_heavy_card (hT : IsTightAt σ T) {j : ℕ}
    (hj : Other ((T : Fin (n + 1)) : ℕ) n j) (hh : Heavy (supports σ) j) :
    ∃ z, (M.interval h (idx j ⟨hj.1, hj.2.1⟩)).heavy = {z} ∧
      M.data.excess z + 1 = (supports σ j).card := by
  obtain ⟨z, hz, hn⟩ := M.exists_heavy h (M.unbreakable_of_ne h hT (not_isTightAt_idx M h hT hj).1)
    ((heavy_iff M h hT hj).2 hh)
  rw [norm_eq_card M h hT hj] at hn
  exact ⟨z, hz, by omega⟩

/-- The excesses inside the tight interval sum to two more than its index. -/
theorem sum_excess_tight (hT : IsTightAt σ T) :
    ∑ z ∈ (M.interval h T).heavy, (M.data.excess z : ℤ) = ((T : Fin (n + 1)) : ℕ) + 2 := by
  have hself := M.form_interval_self h T
  rw [LinearLatticeData.Interval.form_self, IsChangemaker.dotProduct_self_of_isTightAt T.2 hT]
    at hself
  simp only [LinearLatticeData.Interval.commonExcess, max_self, min_self] at hself
  rw [LinearLatticeData.Interval.heavy, sum_filter_of_ne fun x _ hx => by omega]
  omega

/-- A vector inside the tight interval shares an end with it or crosses it (Greene, Lemma 4.2). -/
theorem relation_of_within (hT : IsTightAt σ T) {j : ℕ} (hw : Within M h T j) :
    Other ((T : Fin (n + 1)) : ℕ) n j ∧ Heavy (supports σ) j ∧
      ((Abutting M h ((T : Fin (n + 1)) : ℕ) j ∧
          tightPairing (supports σ) ((T : Fin (n + 1)) : ℕ) j = (supports σ j).card) ∨
        (¬ Abutting M h ((T : Fin (n + 1)) : ℕ) j ∧
          (tightPairing (supports σ) ((T : Fin (n + 1)) : ℕ) j = (supports σ j).card - 1 ∨
            ((supports σ j).card = 2 ∧
              tightPairing (supports σ) ((T : Fin (n + 1)) : ℕ) j = -1)))) := by
  obtain ⟨hj, hne, hin⟩ := hw
  have ho := other_of_idx_ne hne
  obtain ⟨h3, hb⟩ := three_le_and_breakable_of_inside hT hne hin
  have hheavy := (heavy_iff M h hT ho).1 h3
  obtain ⟨z, hz, -⟩ := exists_heavy_card (M := M) (h := h) hT ho hheavy
  obtain ⟨z', hz', hzin⟩ := hin
  rw [hz, mem_singleton] at hz'
  subst hz'
  have hzm := M.mem_of_mem_heavy
    (show z' ∈ (M.interval h (idx j hj)).heavy by rw [hz]; exact mem_singleton_self _)
  have hn := norm_eq_card M h hT ho
  have hv := dotProduct_eq_tightPairing M h hT ho
  refine ⟨ho, hheavy, ?_⟩
  rw [abutting_tight_iff hj]
  rcases M.tight_relation_cases h hne hT hb h3 hz with
    ⟨hs, -, -, hd⟩ | ⟨hc, -, -⟩ | ⟨hx, -, hd⟩ | ⟨-, hout, -⟩
  · refine Or.inl ⟨⟨M.interval_ne h hne.symm, Or.inr ?_⟩, by omega⟩
    simp only [LinearLatticeData.Interval.SharesEnd] at hs ⊢
    omega
  · simp only [LinearLatticeData.Interval.Consecutive] at hc
    omega
  · refine Or.inr ⟨fun ha => ?_, ?_⟩
    · have h1 := ha.2
      simp only [LinearLatticeData.Interval.Crosses, LinearLatticeData.Interval.Consecutive,
        LinearLatticeData.Interval.SharesEnd] at hx h1
      omega
    · rcases hd with hd | ⟨hd, hd', -⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩
  · exact absurd hzin hout

/-- A heavy vertex outside. -/
theorem exists_mem_heavy_idx (hT : IsTightAt σ T) {j : ℕ}
    (hj : Other ((T : Fin (n + 1)) : ℕ) n j) (hh : Heavy (supports σ) j) :
    ∃ z, z ∈ (M.interval h (idx j ⟨hj.1, hj.2.1⟩)).heavy := by
  obtain ⟨z, hz, -⟩ := exists_heavy_card (M := M) (h := h) hT hj hh
  exact ⟨z, by rw [hz]; exact mem_singleton_self z⟩

/-- Lemma 8.4(c): `v_j - v_t` is irreducible when `v_j` has two indices above `t` besides all
those below it. -/
theorem not_within_three (hT : IsTightAt σ T) {j m : ℕ} (hjn : j ≤ n)
    (htm : ((T : Fin (n + 1)) : ℕ) < m) (hmj : m + 1 < j)
    (hsupp : supports σ j = insert m (insert (j - 1) (range ((T : Fin (n + 1)) : ℕ)))) :
    ¬ Within M h T j := by
  intro hw
  obtain ⟨hj, hne, hin⟩ := hw
  have ho := other_of_idx_ne hne
  obtain ⟨hne', hnt⟩ := not_isTightAt_idx M h hT ho
  obtain ⟨h3, hb⟩ := three_le_and_breakable_of_inside hT hne hin
  obtain ⟨z, hz, -⟩ := exists_heavy_card (M := M) (h := h) hT ho ((heavy_iff M h hT ho).1 h3)
  have hT0 : 1 ≤ ((T : Fin (n + 1)) : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 T.2)
  have hcard : (supports σ j).card = ((T : Fin (n + 1)) : ℕ) + 2 := by
    rw [hsupp, card_insert_of_notMem (by simp only [mem_insert, mem_range]; omega),
      card_insert_of_notMem (by simp only [mem_range]; omega), card_range]
  have htp : tightPairing (supports σ) ((T : Fin (n + 1)) : ℕ) j =
      ((T : Fin (n + 1)) : ℕ) + 1 := by
    have hi : supports σ j ∩ range ((T : Fin (n + 1)) : ℕ) = range ((T : Fin (n + 1)) : ℕ) := by
      rw [hsupp]
      ext x
      simp only [mem_inter, mem_insert, mem_range]
      omega
    rw [tightPairing, hi, card_range, if_pos (hsupp ▸ mem_insert_of_mem (mem_insert_of_mem (mem_range.2 (by omega)))),
      if_neg (by rw [hsupp]; simp only [mem_insert, mem_range]; omega)]
    omega
  obtain ⟨-, -, ⟨-, e⟩ | ⟨hna, -⟩⟩ := relation_of_within hT ⟨hj, hne, hin⟩
  · omega
  obtain ⟨z', hz', hn⟩ := M.exists_heavy h (M.unbreakable_of_ne h hT hne) h3
  obtain ⟨z'', hz'', hzin⟩ := hin
  rw [hz', mem_singleton] at hz''
  subst hz''
  have hd := M.dotProduct_eq h (idx j hj) T
  rw [dotProduct_eq_tightPairing M h hT ho, htp] at hd
  have hx : (M.interval h (idx j hj)).Crosses (M.interval h T) ∧
      0 ≤ M.data.form (M.interval h (idx j hj)).vec (M.interval h T).vec := by
    have hnn := (M.interval h (idx j hj)).commonExcess_nonneg (M.interval h T)
    have hna' : ¬ ((M.interval h (idx j hj)).Consecutive (M.interval h T) ∨
        (M.interval h (idx j hj)).SharesEnd (M.interval h T)) := fun e =>
      hna ((abutting_tight_iff hj).2
        (SimpleGraph.Adj.symm (G := M.graph h) ⟨M.interval_ne h hne, e⟩))
    rcases LinearLatticeData.Interval.relation_cases (M.interval_ne h hne) with
      h' | h' | h' | h'
    · exact absurd (Or.inl h'.1) hna'
    · exact absurd (Or.inr h'.1) hna'
    · exact ⟨h'.1, by omega⟩
    · rw [h'.2.2.2, mul_zero] at hd
      omega
  have hred := M.isReducible_of_crosses h hx.1
  rcases M.sign_mul_sign h (idx j hj) T with e | e
  swap
  · rw [e] at hd
    omega
  rw [e, one_smul] at hred
  set J : Fin (n + 1) := (idx (n := n) j hj : Fin (n + 1)) with hJ
  set K : Fin (n + 1) := ⟨m, by omega⟩ with hK
  set L : Fin (n + 1) := ⟨j - 1, by omega⟩ with hL
  have mem : ∀ l : Fin (n + 1), l ∈ maxSet σ J ↔
      (l : ℕ) = m ∨ (l : ℕ) = j - 1 ∨ (l : ℕ) < ((T : Fin (n + 1)) : ℕ) := fun l => by
    rw [← mem_supports, show (J : ℕ) = j from rfl, hsupp]
    simp
  refine not_isReducible_of_forall (fun x y hx0 hy0 hxne hyne hxy hB => ?_) hred
  replace hxy : x + y = fun l => standardVector σ J l - standardVector σ T l := hxy
  have hval : ∀ l, x l + y l = if l = J then -1 else if l = 0 then -1 else
      if l = (T : Fin (n + 1)) ∨ l = K ∨ l = L then 1 else 0 := fun l => by
    rw [← Pi.add_apply x y l, hxy]
    dsimp only
    rw [standardVector_of_not_isTightAt hnt, standardVector_of_isTightAt hT]
    simp only [mem l, Fin.ext_iff, Fin.lt_def, Fin.val_zero, hK, hL, show (J : ℕ) = j from rfl]
    split_ifs <;> omega
  have hzero := exists_mul_eq_zero_of_add_eq (x := x) (y := y) (fun l => by
    rw [hval l, abs_le]
    split_ifs <;> exact ⟨by norm_num, by norm_num⟩) hB
  wlog hyJ : y J = 0 generalizing x y with key
  · refine key y x hy0 hx0 hyne hxne (by rwa [dotProduct_comm]) ((add_comm y x).trans hxy)
      (fun l => (add_comm _ _).trans (hval l)) (fun l => by rw [mul_comm]; exact hzero l) ?_
    rcases mul_eq_zero.1 (hzero J) with e' | e'
    · exact e'
    · exact absurd e' hyJ
  have hother : ∀ l, l ≠ 0 → 0 ≤ y l ∧ (y l ≠ 0 → 2 ≤ σ l) := fun l hl => by
    by_cases hlJ : l = J
    · rw [hlJ, hyJ]
      exact ⟨le_rfl, fun e' => absurd rfl e'⟩
    have hv := hval l
    rw [if_neg hlJ, if_neg hl] at hv
    rcases mul_eq_zero.1 (hzero l) with e' | e'
    · rw [e', zero_add] at hv
      refine ⟨by rw [hv]; split_ifs <;> norm_num, fun hy => ?_⟩
      have hl' : l = (T : Fin (n + 1)) ∨ l = K ∨ l = L := by
        by_contra hc
        rw [if_neg hc] at hv
        exact hy hv
      have hge : (T : Fin (n + 1)) ≤ l := by
        rw [Fin.le_def]
        rcases hl' with e'' | e'' | e'' <;> rw [e''] <;> simp only [hK, hL] <;> omega
      have h1 : (0 : Fin (n + 1)) ∈ Iio (T : Fin (n + 1)) :=
        mem_Iio.2 (Fin.pos_iff_ne_zero.2 T.2)
      have h2 := single_le_sum (f := σ) (fun i _ => (h.pos i).le) h1
      have h3' : σ (T : Fin (n + 1)) = 1 + ∑ i ∈ Iio (T : Fin (n + 1)), σ i := hT
      have := h.monotone hge
      have := h.zero_eq
      omega
    · rw [e']
      exact ⟨le_rfl, fun e'' => absurd rfl e''⟩
  have hy00 : y 0 = -1 := by
    have hv := hval 0
    rw [if_neg (fun e' : (0 : Fin (n + 1)) = J => (idx (n := n) j hj).2 e'.symm), if_pos rfl] at hv
    rcases mul_eq_zero.1 (hzero 0) with e' | e'
    · omega
    · refine absurd (h.eq_zero_of_nonneg hy0 fun l => ?_) hyne
      by_cases hl : l = 0
      · rw [hl, e']
      · exact (hother l hl).1
  have hsum : ∑ l, y l * σ l = 0 := hy0
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin (n + 1))), hy00, h.zero_eq] at hsum
  have hne0 : ∑ l ∈ univ.erase (0 : Fin (n + 1)), y l * σ l ≠ 0 := by omega
  obtain ⟨l, hl, hl0⟩ := exists_ne_zero_of_sum_ne_zero hne0
  have hle := single_le_sum (f := fun l => y l * σ l)
    (fun i hi => mul_nonneg (hother i (ne_of_mem_erase hi)).1 (h.pos i).le) hl
  obtain ⟨hy1, hσ⟩ := hother l (ne_of_mem_erase hl)
  have hyl : y l ≠ 0 := fun e' => hl0 (by rw [e', zero_mul])
  have : 2 ≤ y l * σ l := by
    have h1 : 1 ≤ y l := by omega
    nlinarith [hσ hyl]
  omega

/-- A natural sum over a union is at most the sum of the sums. -/
theorem sum_biUnion_le_sum {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (Z : ι → Finset κ)
    (f : κ → ℕ) : ∑ z ∈ s.biUnion Z, f z ≤ ∑ x ∈ s, ∑ z ∈ Z x, f z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := Z a) (s₂ := s.biUnion Z) (f := f)
    omega

/-- **The pairing graph of a standard basis with a tight vector** (Greene, Section 4). -/
theorem isTightGraph (M : LinearModel σ) (h : IsChangemaker σ) (T : Idx n) (hT : IsTightAt σ T) :
    IsTightGraph (supports σ) ((T : Fin (n + 1)) : ℕ) n (Abutting M h) (Within M h T) where
  one_le := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 T.2)
  le := Nat.lt_succ_iff.1 (T : Fin (n + 1)).isLt
  lt_of_mem j hj i hi := by
    simp only [supports, dif_pos (Nat.lt_succ_iff.2 hj.2.1), mem_map] at hi
    obtain ⟨x, hx, rfl⟩ := hi
    exact lt_of_mem_maxSet hx
  pred_mem j hj := by
    have hj1 := hj.1
    have hjn := hj.2.1
    exact mem_supports.2 (h.mem_maxSet_of_succ (i := ⟨j - 1, by omega⟩) (j := ⟨j, by omega⟩)
      (by simp; omega) (not_isTightAt_idx M h hT hj).2)
  heavy_of_gap j i hj hi hij hgap := by
    have hjn := hj.2.1
    by_cases hit : i + 1 = ((T : Fin (n + 1)) : ℕ)
    · exact Or.inl hit
    have := h.three_le_dotProduct_self_of_gappy (j := ⟨j, by omega⟩) (k := ⟨i, by omega⟩)
      (l := ⟨i + 1, by omega⟩) (not_isTightAt_idx M h hT hj).2 (mem_supports.1 hi) rfl
      (by simpa [Fin.lt_def] using hij) (fun hm => hgap (mem_supports.2 hm))
    exact Or.inr ((heavy_iff M h hT ⟨by omega, by omega, hit⟩).1 this)
  symm i j := fun ⟨hi, hj, e⟩ => ⟨hj, hi, e.symm⟩
  dom i j := fun ⟨hi, hj, e⟩ => ⟨hi.1, hi.2, fun hij => by subst hij; exact e.ne rfl⟩
  adj_iff i j hi hj hij := by
    have hp : pair (supports σ) ((T : Fin (n + 1)) : ℕ) i j =
        standardVector σ (idx (n := n) i ⟨hi.1, hi.2.1⟩) ⬝ᵥ
          standardVector σ (idx (n := n) j ⟨hj.1, hj.2.1⟩) := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [pair_of_lt hi.2.2 hj.2.2 hlt, dotProduct_eq_pairing M h hT hi hj hlt]
      · rw [pair_comm hij, pair_of_lt hj.2.2 hi.2.2 hgt, dotProduct_comm,
          dotProduct_eq_pairing M h hT hj hi hgt]
    rw [hp, abutting_iff ⟨hi.1, hi.2.1⟩ ⟨hj.1, hj.2.1⟩]
    exact M.abuts_iff_dotProduct_ne_zero h (Gappy.idx_ne _ _ hij)
      (h.unbreakable_of_not_isTightAt (not_isTightAt_idx M h hT hi).2)
      (h.unbreakable_of_not_isTightAt (not_isTightAt_idx M h hT hj).2)
  adj_tight j hj hI := by
    obtain ⟨hne, -⟩ := not_isTightAt_idx M h hT hj
    have hs := (M.separated_tight h hT).adj_iff (i := T) (j := idx j ⟨hj.1, hj.2.1⟩) (Or.inl rfl)
      (Or.inr ⟨hne, fun hin => hI ⟨⟨hj.1, hj.2.1⟩, hne, hin⟩⟩) hne.symm
    rw [dotProduct_comm, dotProduct_eq_tightPairing M h hT hj] at hs
    rwa [abutting_tight_iff ⟨hj.1, hj.2.1⟩]
  of_inside j hj := relation_of_within hT hj
  not_inside_pred_add j hjn htj hsupp hw := by
    obtain ⟨hj, hne, z, hz, hzin⟩ := hw
    obtain ⟨hne', hnt⟩ := not_isTightAt_idx M h hT (other_of_idx_ne hne)
    have hc := M.consecutive_of_pred_add_tight h (t := T) (j := idx j hj)
      (i := ⟨j - 1, by omega⟩) (by rw [Fin.lt_def]; simp; omega)
      (by simp only [idx]; omega) hT fun l => by
        rw [standardVector_of_not_isTightAt hnt]
        have hm : l ∈ maxSet σ (idx (n := n) j hj : Fin (n + 1)) ↔
            (l : ℕ) = ((T : Fin (n + 1)) : ℕ) ∨ (l : ℕ) = j - 1 := by
          rw [← mem_supports, show ((idx (n := n) j hj : Fin (n + 1)) : ℕ) = j from rfl, hsupp]
          simp
        simp only [hm, Fin.ext_iff]
        split_ifs <;> omega
    have := M.mem_of_mem_heavy hz
    simp only [LinearLatticeData.Interval.Consecutive] at hc
    omega
  not_inside_succ htn hsupp := by
    have ho : Other ((T : Fin (n + 1)) : ℕ) n (((T : Fin (n + 1)) : ℕ) + 1) :=
      ⟨by omega, htn, by omega⟩
    obtain ⟨hne, hnt⟩ := not_isTightAt_idx M h hT ho
    obtain ⟨h1, hc⟩ := M.eq_one_and_consecutive_of_succ_tight h (t := T)
      (j := idx _ ⟨ho.1, ho.2.1⟩) rfl hT fun l => by
        rw [standardVector_of_not_isTightAt hnt]
        have hm : l ∈ maxSet σ (idx (n := n) (((T : Fin (n + 1)) : ℕ) + 1) ⟨ho.1, ho.2.1⟩ :
            Fin (n + 1)) ↔ (l : ℕ) < ((T : Fin (n + 1)) : ℕ) + 1 := by
          rw [← mem_supports, show ((idx (n := n) (((T : Fin (n + 1)) : ℕ) + 1) ⟨ho.1, ho.2.1⟩ :
            Fin (n + 1)) : ℕ) = ((T : Fin (n + 1)) : ℕ) + 1 from rfl, hsupp, mem_range]
        simp only [hm, Fin.lt_def, Fin.ext_iff, show ((idx (n := n) (((T : Fin (n + 1)) : ℕ) + 1)
          ⟨ho.1, ho.2.1⟩ : Fin (n + 1)) : ℕ) = ((T : Fin (n + 1)) : ℕ) + 1 from rfl]
    refine ⟨h1, fun ⟨_, _, z, hz, hzin⟩ => ?_⟩
    have := M.mem_of_mem_heavy hz
    simp only [LinearLatticeData.Interval.Consecutive] at hc
    omega
  not_inside_three j m hjn htm hmj hsupp := not_within_three hT hjn htm hmj hsupp
  no_claw c a b d hab had hbd := by
    rintro ⟨hc, ha, e1⟩ ⟨_, hb, e2⟩ ⟨_, hd, e3⟩
    rcases M.not_claw h (Gappy.idx_ne ha hb hab) (Gappy.idx_ne ha hd had)
      (Gappy.idx_ne hb hd hbd) e1 e2 e3 with e | e | e
    · exact Or.inl ⟨ha, hb, e⟩
    · exact Or.inr (Or.inl ⟨ha, hd, e⟩)
    · exact Or.inr (Or.inr ⟨hb, hd, e⟩)
  adj_of_chain m a b := fun ⟨hm, ha, e1⟩ ⟨_, hb, e2⟩ hab hc =>
    ⟨ha, hb, M.adj_of_connects h (P := fun x => x ≠ idx m hm) (fun _ hx => hx) e1 e2
      (Gappy.idx_ne ha hb hab)
      (connects_of_chain (fun x hx hxm => Gappy.idx_ne hx hm hxm) hc ha hb)⟩
  pair_triangle a b c := fun ⟨ha, hb, e1⟩ ⟨_, hc, e2⟩ ⟨_, _, e3⟩ => by
    have hp : ∀ x y (hx : 1 ≤ x ∧ x ≤ n) (hy : 1 ≤ y ∧ y ≤ n), x ≠ y →
        pair (supports σ) ((T : Fin (n + 1)) : ℕ) x y =
          standardVector σ (idx (n := n) x hx) ⬝ᵥ standardVector σ (idx (n := n) y hy) := by
      intro x y hx hy hxy
      by_cases hxt : x = ((T : Fin (n + 1)) : ℕ)
      · subst hxt
        rw [pair_self_left, idx_val T, dotProduct_comm]
        exact (dotProduct_eq_tightPairing M h hT ⟨hy.1, hy.2, fun e => hxy e.symm⟩).symm
      by_cases hyt : y = ((T : Fin (n + 1)) : ℕ)
      · subst hyt
        rw [pair_comm hxy, pair_self_left, idx_val T]
        exact (dotProduct_eq_tightPairing M h hT ⟨hx.1, hx.2, hxt⟩).symm
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · rw [pair_of_lt hxt hyt hlt, ← dotProduct_eq_pairing M h hT ⟨hx.1, hx.2, hxt⟩
          ⟨hy.1, hy.2, hyt⟩ hlt]
      · rw [pair_comm hxy, pair_of_lt hyt hxt hgt, dotProduct_comm,
          ← dotProduct_eq_pairing M h hT ⟨hy.1, hy.2, hyt⟩ ⟨hx.1, hx.2, hxt⟩ hgt]
    have ne : ∀ {x y} {hx : 1 ≤ x ∧ x ≤ n} {hy : 1 ≤ y ∧ y ≤ n},
        (M.graph h).Adj (idx x hx) (idx y hy) → x ≠ y := fun e hxy => by
      subst hxy; exact e.ne rfl
    rw [hp a b ha hb (ne e1), hp b c hb hc (ne e3), hp c a hc ha (ne e2).symm]
    exact M.dotProduct_triangle_pos h e1 e2 e3
  no_triple P hP a b c hab hac hbc hPa hPb hPc ha' hb' hc' c1 c2 c3 := by
    have dom : ∀ {Q : ℕ → Prop} {x y : ℕ}, x ≠ y → Chain (Abutting M h) Q x y →
        (1 ≤ x ∧ x ≤ n) ∧ (1 ≤ y ∧ y ≤ n) := fun {Q x y} hxy hc => by
      refine ⟨?_, ?_⟩
      · cases Relation.ReflTransGen.cases_head hc with
        | inl e => exact absurd e hxy
        | inr e => obtain ⟨z, ⟨⟨hx, -, -⟩, -⟩, -⟩ := e; exact hx
      · cases Relation.ReflTransGen.cases_tail hc with
        | inl e => exact absurd e.symm hxy
        | inr e => obtain ⟨z, -, ⟨-, hy, -⟩, -⟩ := e; exact hy
    obtain ⟨ha, hb⟩ := dom hab c1
    obtain ⟨-, hc⟩ := dom hac c2
    have three : ∀ x (hx : 1 ≤ x ∧ x ≤ n), (x = ((T : Fin (n + 1)) : ℕ) ∨ Heavy (supports σ) x) →
        3 ≤ standardVector σ (idx (n := n) x hx) ⬝ᵥ standardVector σ (idx (n := n) x hx) := by
      intro x hx hh
      by_cases hxt : x = ((T : Fin (n + 1)) : ℕ)
      · subst hxt
        rw [idx_val T, IsChangemaker.dotProduct_self_of_isTightAt T.2 hT]
        omega
      · exact (heavy_iff M h hT ⟨hx.1, hx.2, hxt⟩).2 (hh.resolve_left hxt)
    rcases hP with hP | hP
    · have hu : ∀ x (hx : 1 ≤ x ∧ x ≤ n), P x → h.Unbreakable (idx x hx) := fun x hx hPx =>
        h.unbreakable_of_not_isTightAt (not_isTightAt_idx M h hT ⟨hx.1, hx.2, hP x hPx⟩).2
      exact M.not_heavyTriple h (Gappy.idx_ne ha hb hab) (Gappy.idx_ne ha hc hac)
        (Gappy.idx_ne hb hc hbc) (hu a ha hPa) (hu b hb hPb) (hu c hc hPc) (three a ha ha')
        (three b hb hb') (three c hc hc')
        (connects_of_chain (fun x hx hq => ⟨hu x hx hq.1, Gappy.idx_ne hx hc hq.2⟩) c1 ha hb)
        (connects_of_chain (fun x hx hq => ⟨hu x hx hq.1, Gappy.idx_ne hx hb hq.2⟩) c2 ha hc)
        (connects_of_chain (fun x hx hq => ⟨hu x hx hq.1, Gappy.idx_ne hx ha hq.2⟩) c3 hb hc)
    · have hs : ∀ x (hx : 1 ≤ x ∧ x ≤ n), P x →
          idx x hx = T ∨ (idx x hx ≠ T ∧ ¬ M.Inside h (idx x hx) T) := fun x hx hPx => by
        by_cases hxt : idx x hx = T
        · exact Or.inl hxt
        · exact Or.inr ⟨hxt, fun hin => hP x hPx ⟨hx, hxt, hin⟩⟩
      exact (M.separated_tight h hT).not_heavyTriple (Gappy.idx_ne ha hb hab)
        (Gappy.idx_ne ha hc hac) (Gappy.idx_ne hb hc hbc) (hs a ha hPa) (hs b hb hPb) (hs c hc hPc)
        (three a ha ha') (three b hb hb') (three c hc hc')
        (connects_of_chain (fun x hx hq => ⟨hs x hx hq.1, Gappy.idx_ne hx hc hq.2⟩) c1 ha hb)
        (connects_of_chain (fun x hx hq => ⟨hs x hx hq.1, Gappy.idx_ne hx hb hq.2⟩) c2 ha hc)
        (connects_of_chain (fun x hx hq => ⟨hs x hx hq.1, Gappy.idx_ne hx ha hq.2⟩) c3 hb hc)
  not_adj_ends i j hi hj ai aj := by
    rintro ⟨hi', hj', e⟩
    have end' : ∀ x (hx : 1 ≤ x ∧ x ≤ n), Within M h T x →
        Abutting M h ((T : Fin (n + 1)) : ℕ) x →
        3 ≤ standardVector σ (idx (n := n) x hx) ⬝ᵥ standardVector σ (idx (n := n) x hx) ∧
        idx x hx ≠ T ∧ (M.interval h T).SharesEnd (M.interval h (idx x hx)) ∧
          (M.graph h).Adj T (idx x hx) := by
      intro x hx ⟨_, hne, hin⟩ ha
      obtain ⟨h3, -⟩ := three_le_and_breakable_of_inside hT hne hin
      have ha' := (abutting_tight_iff hx).1 ha
      refine ⟨h3, hne, ?_, ha'⟩
      obtain ⟨z, hz, hzin⟩ := hin
      have := M.mem_of_mem_heavy hz
      rcases ha'.2 with hc | hs
      · simp only [LinearLatticeData.Interval.Consecutive] at hc
        omega
      · exact hs
    obtain ⟨i3, i1, i2, i4⟩ := end' i hi' hi ai
    obtain ⟨j3, j1, j2, j4⟩ := end' j hj' hj aj
    exact M.not_adj_of_shared_ends h hT i1 j1 i3 j3 ⟨i2, i4⟩ ⟨j2, j4⟩ e
  between i j c r P hi hj := fun ⟨hi', hj', e⟩ ⟨_, hc, e1⟩ ⟨_, _, e2⟩ hP hPr hPc hch htr => by
    obtain ⟨hT', hr, htr'⟩ := htr
    obtain ⟨_, hit, hiI⟩ := hi
    obtain ⟨_, hjt, hjI⟩ := hj
    refine M.not_adj_of_between h hT hit hjt hiI hjI e e1 e2
      (P := fun x => x ≠ T ∧ ¬ M.Inside h x T) (fun _ hx => hx) ?_
      (connects_of_chain (fun x hx hPx => ?_) hch hr hc) ((abutting_tight_iff hr).1 ⟨hT', hr, htr'⟩)
    all_goals
      have key : ∀ x (hx : 1 ≤ x ∧ x ≤ n), P x → idx x hx ≠ T ∧ ¬ M.Inside h (idx x hx) T :=
        fun x hx hPx => by
          obtain ⟨h1, h2⟩ := hP x hPx
          have hne : idx x hx ≠ T := fun e' =>
            h1 (congrArg (fun y : Idx n => ((y : Fin (n + 1)) : ℕ)) e')
          exact ⟨hne, fun hin => h2 ⟨hx, hne, hin⟩⟩
    · exact key c hc hPc
    · exact key x hx hPx
  engulf i b m hi hti hib hbt htb hch hb hmt hmh := by
    obtain ⟨hi', hb', e⟩ := hib
    obtain ⟨hi1, hit, hin⟩ := hi
    obtain ⟨h3, hbr⟩ := three_le_and_breakable_of_inside hT hit hin
    have hm : 1 ≤ m ∧ m ≤ n ∧ ¬ Within M h T m := by
      cases Relation.ReflTransGen.cases_tail hch with
      | inl e' => exact ⟨e' ▸ hb'.1, e' ▸ hb'.2, e' ▸ hb⟩
      | inr e' => obtain ⟨x, -, ⟨-, hx', -⟩, -, hx⟩ := e'; exact ⟨hx'.1, hx'.2, hx.2⟩
    obtain ⟨hm1, hmn, hmI⟩ := hm
    have hio := other_of_idx_ne hit
    have hbne : idx b hb' ≠ T := fun e' => hbt (congrArg (fun x : Idx n => ((x : Fin (n + 1)) : ℕ)) e')
    obtain ⟨z, hz, hzc⟩ := exists_heavy_card (M := M) (h := h) hT hio
      ((heavy_iff M h hT hio).1 h3)
    obtain ⟨hs, hsub⟩ : (M.interval h T).SharesEnd (M.interval h (idx i hi1)) ∧
        ((M.interval h T).left ≤ (M.interval h (idx i hi1)).left ∧
          (M.interval h (idx i hi1)).right ≤ (M.interval h T).right) := by
      have ha := (abutting_tight_iff hi1).1 hti
      obtain ⟨z', hz', hzin⟩ := id hin
      rw [hz, mem_singleton] at hz'
      subst hz'
      have := M.mem_of_mem_heavy
        (show z' ∈ (M.interval h (idx i hi1)).heavy by rw [hz]; exact mem_singleton_self _)
      have hc := ha.2
      rcases M.tight_relation_cases h hit hT hbr h3 hz with
        ⟨hs, h1, h2, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨-, hs, -⟩
      · refine ⟨?_, h1, h2⟩
        simp only [LinearLatticeData.Interval.SharesEnd] at hs ⊢
        omega
      · simp only [LinearLatticeData.Interval.Consecutive] at hs
        omega
      · simp only [LinearLatticeData.Interval.Crosses, LinearLatticeData.Interval.SharesEnd,
          LinearLatticeData.Interval.Consecutive] at hs hc
        omega
      · exact absurd hzin hs
    have hconv : ∀ x (hx : 1 ≤ x ∧ x ≤ n), x ≠ ((T : Fin (n + 1)) : ℕ) → ¬ Within M h T x →
        ¬ M.Inside h (idx x hx) T := fun x hx hxt hI hin' => hI ⟨hx,
      fun e' => hxt (congrArg (fun y : Idx n => ((y : Fin (n + 1)) : ℕ)) e'), hin'⟩
    have hsubset := M.heavy_subset_of_engulf h hin hsub hs e hbne
      (fun hadj => htb ((abutting_tight_iff hb').2 hadj)) hz
      (P := fun x => ¬ M.Inside h x T) (fun _ hx => hx) (hconv b hb' hbt hb)
      (connects_of_chain (fun x hx hq => hconv x hx hq.1 hq.2) hch hb' ⟨hm1, hmn⟩)
      (hconv m ⟨hm1, hmn⟩ hmt hmI) (exists_mem_heavy_idx hT ⟨hm1, hmn, hmt⟩ hmh)
    have hle := sum_le_sum_of_subset (f := M.data.excess) hsubset
    rw [sum_singleton] at hle
    have htot := sum_excess_tight (M := M) (h := h) hT
    have : (∑ x ∈ (M.interval h T).heavy, (M.data.excess x : ℤ)) =
        ((∑ x ∈ (M.interval h T).heavy, M.data.excess x : ℕ) : ℤ) := by push_cast; rfl
    omega
  crossing i a b r m S P hi hiS hP htr hia hib hab hnab hPr hPb hmI hmh cra cbm := by
    classical
    obtain ⟨hT', hr, htr'⟩ := htr
    obtain ⟨hi', ha, e1⟩ := hia
    obtain ⟨_, hb, e2⟩ := hib
    obtain ⟨hi1, hit, hin⟩ := hi
    have hm : 1 ≤ m ∧ m ≤ n ∧ P m := by
      cases Relation.ReflTransGen.cases_tail cbm with
      | inl e' => exact ⟨e' ▸ hb.1, e' ▸ hb.2, e' ▸ hPb⟩
      | inr e' => obtain ⟨x, -, ⟨-, hx', -⟩, -, hx⟩ := e'; exact ⟨hx'.1, hx'.2, hx⟩
    obtain ⟨hm1, hmn, hPm⟩ := hm
    have hmt : m ≠ ((T : Fin (n + 1)) : ℕ) := (hP m hPm).1
    let Q : Idx n → Prop := fun x => P ((x : Fin (n + 1)) : ℕ)
    have hmne : idx m ⟨hm1, hmn⟩ ≠ T :=
      fun e' => hmt (congrArg (fun x : Idx n => ((x : Fin (n + 1)) : ℕ)) e')
    let Z : ℕ → Finset ℕ := fun x =>
      if hx : Other ((T : Fin (n + 1)) : ℕ) n x then
        (M.interval h (idx x ⟨hx.1, hx.2.1⟩)).heavy else ∅
    have hsub : (M.interval h T).heavy ⊆ S.biUnion Z := fun z hz => by
      have hio := other_of_idx_ne hit
      rcases M.exists_mem_of_crossing h hT hit hin e1 e2 (Gappy.idx_ne ha hb hab)
        (fun e' => hnab ⟨ha, hb, e'⟩) ((abutting_tight_iff hr).1 ⟨hT', hr, htr'⟩) (P := Q)
        (fun x hx => ⟨fun e' => (hP _ hx).1 (congrArg (fun y : Idx n => ((y : Fin (n + 1)) : ℕ)) e'),
          fun e' => (hP _ hx).2.1 (congrArg (fun y : Idx n => ((y : Fin (n + 1)) : ℕ)) e')⟩)
        hPr hPb (connects_of_chain (fun _ _ hq => hq) cra hr ha)
        (connects_of_chain (fun _ _ hq => hq) cbm hb ⟨hm1, hmn⟩)
        (fun hin' => hmI ⟨⟨hm1, hmn⟩, hmne, hin'⟩)
        (exists_mem_heavy_idx hT ⟨hm1, hmn, hmt⟩ hmh) hz with hzi | ⟨x, hx, hzx⟩
      · refine mem_biUnion.2 ⟨i, hiS, ?_⟩
        simp only [Z, dif_pos hio]
        exact hzi
      · obtain ⟨hxt, -, hxS⟩ := hP _ hx
        have hxo : Other ((T : Fin (n + 1)) : ℕ) n ((x : Fin (n + 1)) : ℕ) :=
          ⟨Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.2 x.2),
            Nat.lt_succ_iff.1 (x : Fin (n + 1)).isLt, hxt⟩
        refine mem_biUnion.2 ⟨((x : Fin (n + 1)) : ℕ), hxS ⟨⟨hxo.1, hxo.2.1⟩, ?_, ?_⟩, ?_⟩
        · exact fun e' => hxt (congrArg (fun y : Idx n => ((y : Fin (n + 1)) : ℕ)) e')
        · rw [idx_val x]
          exact ⟨z, hzx, M.mem_of_mem_heavy hz⟩
        · simp only [Z, dif_pos hxo]
          rw [idx_val x]
          exact hzx
    have hsum : ∀ x ∈ S, ∑ z ∈ Z x, M.data.excess z ≤ (supports σ x).card - 1 := fun x _ => by
      simp only [Z]
      split_ifs with hx
      · by_cases hh : Heavy (supports σ) x
        · obtain ⟨z, hz, hzc⟩ := exists_heavy_card (M := M) (h := h) hT hx hh
          rw [hz, sum_singleton]
          omega
        · refine (sum_eq_zero fun z hz => ?_).le.trans (Nat.zero_le _)
          exfalso
          refine hh ((heavy_iff M h hT hx).1 ?_)
          rw [← M.form_interval_self h, LinearLatticeData.Interval.form_self]
          have hz' := mem_filter.1 hz
          have := single_le_sum (f := fun m => (M.data.excess m : ℤ))
            (fun m _ => Int.natCast_nonneg _) hz'.1
          simp only [LinearLatticeData.Interval.commonExcess, max_self, min_self]
          omega
      · simp
    have hle : ∑ z ∈ (M.interval h T).heavy, M.data.excess z ≤
        ∑ x ∈ S, ∑ z ∈ Z x, M.data.excess z :=
      (sum_le_sum_of_subset hsub).trans (sum_biUnion_le_sum S Z M.data.excess)
    have := hle.trans (sum_le_sum hsum)
    have htot := sum_excess_tight (M := M) (h := h) hT
    have : (∑ x ∈ (M.interval h T).heavy, (M.data.excess x : ℤ)) =
        ((∑ x ∈ (M.interval h T).heavy, M.data.excess x : ℕ) : ℤ) := by push_cast; rfl
    omega

end Greene.Tight
