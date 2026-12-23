/-
The restriction of the regular module of a Khovanov–Lauda–Rouquier algebra is free on the diagrams
of shuffles.
-/
import Canon.Lemmas.KLR.RestrictionSequence
import Canon.Published3.KLR.Shuffle

/-!
# Diagrams of shuffles

The shuffles of sequences of contents `ν` and `ν'` are the sequences of content `ν + ν'` with a
marking `t` of their positions, and the diagram of a shuffle is the product `τ_t 1_u` along the
reduced word of the marking.

## Main results

* `Published3.KLR.Shuffle.diagram_eq`: the diagram through the word of the marking.
* `Published3.KLR.Shuffle.equivMarking`: shuffles are marked sequences.
* `Published3.KLR.Shuffle.existsUnique_positions`: a shuffle of two sequences is determined by the
  positions of the first, which are arbitrary.
* `Published3.KLR.Shuffle.existsUnique_finsum_juxt_mul_diagram`: `1_{ν,ν'} R(ν + ν')` is free over
  `R(ν) ⊗ R(ν')` on the diagrams of shuffles.
-/

universe u v

open KLRAlgebra

open scoped TensorProduct

namespace Published3.KLR

section Word

variable {m : ℕ}

/-- The values of the transposition of `a` and `a + 1`. -/
private theorem adjSwap_apply_val {a : ℕ} (h : a + 1 < m) (x : Fin m) :
    (adjSwap m a x).1 = if x.1 = a then a + 1 else if x.1 = a + 1 then a else x.1 := by
  rw [adjSwap_of_lt h, Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

/-- The permutation of the word `j (j+1) ⋯ (j+r-1)` takes `j + r` to `j` and moves the positions
from `j` to `j + r - 1` up by one. -/
private theorem wordPerm_range'_val {j r : ℕ} (h : j + r < m) (x : Fin m) :
    (wordPerm m (List.range' j r) x).1 =
      if x.1 = j + r then j else if j ≤ x.1 ∧ x.1 < j + r then x.1 + 1 else x.1 := by
  induction r generalizing j with
  | zero =>
    rw [List.range'_zero, wordPerm_nil, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ r ih =>
    rw [List.range'_succ, wordPerm_cons, Equiv.Perm.mul_apply, adjSwap_apply_val (by omega),
      ih (j := j + 1) (by omega)]
    split_ifs <;> omega

variable (S : Finset (Fin m))

/-- The word along which the positions in `S` below `n` are taken to the front, one after the
other. -/
private def frontWord (n : ℕ) : List ℕ :=
  ((S.filter (·.1 < n)).sort (· ≥ ·)).flatMap fun q => List.Ico (S.filter (· < q)).card q

/-- The word for the positions up to `n` takes the position `n` to the front last. -/
private theorem frontWord_succ {n : ℕ} (h : n < m) :
    frontWord S (n + 1) = if ⟨n, h⟩ ∈ S then
      List.Ico (S.filter (· < (⟨n, h⟩ : Fin m))).card n ++ frontWord S n else frontWord S n := by
  unfold frontWord
  split_ifs with hn
  · have h1 : S.filter (·.1 < n + 1) = insert ⟨n, h⟩ (S.filter (·.1 < n)) := by
      ext x
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, Nat.lt_succ_iff_lt_or_eq,
        Fin.ext_iff]
      refine ⟨fun h => h.2.elim (fun h' => .inr ⟨h.1, h'⟩) .inl, ?_⟩
      rintro (h' | h')
      · exact ⟨(Fin.ext h' : x = ⟨n, h⟩) ▸ hn, .inr h'⟩
      · exact ⟨h'.1, .inl h'.2⟩
    have h2 : ∀ b ∈ S.filter (·.1 < n), (⟨n, h⟩ : Fin m) ≥ b := fun b hb =>
      Fin.le_def.2 (Finset.mem_filter.1 hb).2.le
    rw [h1, Finset.sort_insert (· ≥ ·) h2 fun h => lt_irrefl _ (Finset.mem_filter.1 h).2,
      List.flatMap_cons]
  · congr 2
    ext x
    rw [Finset.mem_filter, Finset.mem_filter, Nat.lt_succ_iff_lt_or_eq]
    refine and_congr_right fun hx => or_iff_left fun h' => hn ?_
    exact (Fin.ext h' : x = ⟨n, h⟩) ▸ hx

/-- At most `x` positions in `S` are before the position `x`. -/
private theorem card_filter_lt_le (x : Fin m) : (S.filter (· < x)).card ≤ x.1 := by
  refine (Finset.card_le_card fun y hy => Finset.mem_Iio.2 (Finset.mem_filter.1 hy).2).trans ?_
  rw [Fin.card_Iio]

/-- The word is a reduced word of the spanning set. -/
private theorem frontWord_mem_codeWords {n : ℕ} (h : n ≤ m) : frontWord S n ∈ codeWords n := by
  induction n with
  | zero => simp [frontWord, codeWords]
  | succ n ih =>
    rw [mem_codeWords_succ, frontWord_succ S h]
    split_ifs
    · have h1 := card_filter_lt_le S ⟨n, h⟩
      refine ⟨n - (S.filter (· < (⟨n, h⟩ : Fin m))).card, Nat.sub_le _ _, _, ih (by omega), ?_⟩
      rw [Nat.sub_sub_self h1]
      rfl
    · exact ⟨0, Nat.zero_le _, _, ih (by omega), rfl⟩

/-- The positions in `S` are taken to the front, in their order. -/
private theorem wordPerm_frontWord_of_mem {n : ℕ} (h : n ≤ m) {x : Fin m} (hx : x ∈ S)
    (hn : x.1 < n) : (wordPerm m (frontWord S n) x).1 = (S.filter (· < x)).card := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hle := card_filter_lt_le S ⟨n, h⟩
    have hfix := wordPerm_apply_of_le (m := m)
      (lt_of_mem_codeWords (frontWord_mem_codeWords S (n := n) (by omega))) x
    rw [frontWord_succ S h]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn' | hn'
    · have h1 := ih (by omega) hn'
      split_ifs
      · have h2 : (S.filter (· < x)).card < (S.filter (· < (⟨n, h⟩ : Fin m))).card := by
          refine Finset.card_lt_card ⟨fun y hy => ?_, fun hs => ?_⟩
          · rw [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, hy.2.trans hn'⟩
          · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨hx, hn'⟩))).2
        rw [wordPerm_append, Equiv.Perm.mul_apply, List.Ico, wordPerm_range'_val (by omega), h1]
        split_ifs <;> omega
      · exact h1
    · obtain rfl : x = ⟨n, h⟩ := Fin.ext hn'
      rw [if_pos hx, wordPerm_append, Equiv.Perm.mul_apply, hfix le_rfl, List.Ico,
        wordPerm_range'_val (by omega), if_pos (by simp only; omega)]

/-- The number of the positions in `S` up to `n` with a property, from the number of those below
`n`. -/
private theorem card_filter_succ {n : ℕ} (h : n < m) (P : Fin m → Prop) [DecidablePred P] :
    (S.filter fun y => P y ∧ y.1 < n + 1).card =
      (S.filter fun y => P y ∧ y.1 < n).card + if ⟨n, h⟩ ∈ S ∧ P ⟨n, h⟩ then 1 else 0 := by
  have h1 : (S.filter fun y => P y ∧ y.1 < n + 1) = (S.filter fun y => P y ∧ y.1 < n) ∪
      ((S.filter P).filter (· = ⟨n, h⟩)) := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Fin.ext_iff, Nat.lt_succ_iff_lt_or_eq]
    tauto
  rw [h1, Finset.card_union_of_disjoint, Finset.filter_eq']
  · split_ifs with h2 h3 h3
    · rfl
    · exact absurd (Finset.mem_filter.1 h2) h3
    · exact absurd (Finset.mem_filter.2 h3) h2
    · rfl
  · rw [Finset.disjoint_left]
    intro y hy hy'
    have h2 := (Finset.mem_filter.1 hy).2.2
    rw [(Finset.mem_filter.1 hy').2] at h2
    exact lt_irrefl _ h2

/-- A position that is not in `S` moves up by the positions in `S` after it. -/
private theorem wordPerm_frontWord_of_notMem {n : ℕ} (h : n ≤ m) {x : Fin m} (hx : x ∉ S)
    (hn : x.1 < n) :
    (wordPerm m (frontWord S n) x).1 = x + (S.filter fun y => x < y ∧ y.1 < n).card ∧
      (S.filter (·.1 < n)).card ≤ x + (S.filter fun y => x < y ∧ y.1 < n).card ∧
      x + (S.filter fun y => x < y ∧ y.1 < n).card < n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hle := card_filter_lt_le S ⟨n, h⟩
    have hfix := wordPerm_apply_of_le (m := m)
      (lt_of_mem_codeWords (frontWord_mem_codeWords S (n := n) (by omega))) x
    have h0 := card_filter_succ S h (x < ·)
    have h0' := card_filter_succ S h fun _ => True
    simp only [true_and, and_true] at h0'
    rw [frontWord_succ S h, h0, h0']
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn' | hn'
    · obtain ⟨h1, h2, h3⟩ := ih (by omega) hn'
      have hlt : x < ⟨n, h⟩ := hn'
      simp only [hlt, and_true]
      split_ifs with hN
      · refine ⟨?_, by omega, by omega⟩
        change (S.filter (· < (⟨n, h⟩ : Fin m))).card ≤ _ at h2
        rw [wordPerm_append, Equiv.Perm.mul_apply, List.Ico, wordPerm_range'_val (by omega), h1]
        split_ifs <;> omega
      · exact ⟨h1, h2, by omega⟩
    · obtain rfl : x = ⟨n, h⟩ := Fin.ext hn'
      have h1 : (S.filter fun y => (⟨n, h⟩ : Fin m) < y ∧ y.1 < n) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun y _ hy => lt_asymm hy.1 hy.2
      rw [h1, if_neg hx, if_neg fun h => hx h.1, if_neg hx, hfix le_rfl]
      exact ⟨rfl, hle, Nat.lt_succ_self n⟩

/-- The word that takes the positions in `S` to the front is the word of the marking of `S`. -/
private theorem shuffleWord_decide_mem :
    shuffleWord (fun x => decide (x ∈ S)) = frontWord S m := by
  have h : shufflePerm (fun x => decide (x ∈ S)) = wordPerm m (frontWord S m) := by
    ext x
    have h1 : (shufflePerm (fun x => decide (x ∈ S)) x).1 =
        if decide (x ∈ S) = true then
          (Finset.univ.filter fun y => y < x ∧ decide (y ∈ S) = true).card
        else (Finset.univ.filter fun y => decide (y ∈ S) = true).card +
          (Finset.univ.filter fun y => y < x ∧ decide (y ∈ S) = false).card := rfl
    rw [h1]
    simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    have hS : (Finset.univ.filter fun y => y ∈ S) = S := by ext; simp
    have hx' : (S.filter (· < x)).card + (Finset.univ.filter fun y => y < x ∧ y ∉ S).card = x := by
      rw [← Finset.card_union_of_disjoint]
      · convert Fin.card_Iio x
        ext y
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Iio, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro y hy hy'
        exact (Finset.mem_filter.1 hy').2.2 (Finset.mem_filter.1 hy).1
    split_ifs with hx
    · rw [wordPerm_frontWord_of_mem S le_rfl hx x.2]
      congr 1
      ext y
      simp [and_comm]
    · rw [(wordPerm_frontWord_of_notMem S le_rfl hx x.2).1, hS]
      have h2 := Finset.card_filter_add_card_filter_not (s := S) (· < x)
      have h3 : (S.filter fun y => ¬ y < x) = S.filter fun y => x < y ∧ y.1 < m := by
        refine Finset.filter_congr fun y hy => ?_
        simp only [not_lt, y.2, and_true]
        exact ⟨fun h => lt_of_le_of_ne h fun h => hx (h ▸ hy), le_of_lt⟩
      rw [h3] at h2
      omega
  rw [shuffleWord, h, permWord_wordPerm (frontWord_mem_codeWords S le_rfl)]

/-- The elements of a set of positions in increasing order. -/
private theorem sort_eq_filter :
    S.sort (· ≤ ·) = (List.finRange m).filter fun x => decide (x ∈ S) == true := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (Finset.sortedLT_sort S).pairwise
    ((List.sortedLT_finRange _).pairwise.filter _) fun x => ?_
  simp

/-- The other positions in increasing order. -/
private theorem sort_compl_eq_filter :
    Sᶜ.sort (· ≤ ·) = (List.finRange m).filter fun x => decide (x ∈ S) == false := by
  rw [sort_eq_filter]
  refine List.filter_congr fun x _ => ?_
  simp

end Word

namespace Shuffle

variable {I : Type u} {ν ν' : Multiset I}

section Marking

variable {i : Seq ν} {j : Seq ν'} (s : Shuffle i j)

/-- The positions of a shuffle form a marking of its sequence. -/
theorem isMarking : s.seq.IsMarking fun x => decide (x ∈ s.positions) := by
  have h : List.ofFn i =
      QuantumGroup.LusztigFree.subword s.seq.1 (fun x => decide (x ∈ s.positions)) true := by
    rw [← s.map_positions, sort_eq_filter]
    rfl
  rw [Seq.isMarking_iff_coe_subword, ← h, ← Fin.univ_val_map]
  exact i.2

/-- The marked subsequence of a shuffle. -/
theorem markedLeft_eq : s.seq.markedLeft _ s.isMarking = i :=
  Seq.ext_ofFn ((Seq.ofFn_markedLeft s.isMarking).trans (by
    rw [← sort_eq_filter]
    exact s.map_positions))

/-- The entries of a shuffle at the positions that are not marked. -/
theorem markedRight_eq : s.seq.markedRight _ s.isMarking = j :=
  Seq.ext_ofFn ((Seq.ofFn_markedRight s.isMarking).trans (by
    rw [← sort_compl_eq_filter]
    exact s.map_compl))

/-- The diagram of a shuffle is the product of crossings along the reduced word of its marking. -/
theorem diagram_eq {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) :
    s.diagram Q = tauWord Q (shuffleWord fun x => decide (x ∈ s.positions)) * idem Q s.seq := by
  have h : s.positions.filter (·.1 < Multiset.card (ν + ν')) = s.positions :=
    Finset.filter_true_of_mem fun x _ => x.2
  rw [shuffleWord_decide_mem, frontWord, h]
  rfl

/-- A shuffle of two sequences is determined by its sequence and the positions. -/
theorem sigma_ext {p q : (i : Seq ν) × (j : Seq ν') × Shuffle i j} (h : p.2.2.seq = q.2.2.seq)
    (h' : p.2.2.positions = q.2.2.positions) : p = q := by
  obtain ⟨i, j, s⟩ := p
  obtain ⟨i', j', s'⟩ := q
  simp only at h h'
  obtain rfl : i = i' := Seq.ext_ofFn (by
    have h1 := s.map_positions
    rw [h, h'] at h1
    exact h1.symm.trans s'.map_positions)
  obtain rfl : j = j' := Seq.ext_ofFn (by
    have h1 := s.map_compl
    rw [h, h'] at h1
    exact h1.symm.trans s'.map_compl)
  obtain ⟨u, S, _, _⟩ := s
  obtain ⟨u', S', _, _⟩ := s'
  simp only at h h'
  subst h h'
  rfl

end Marking

/-- The shuffle of the two subsequences of a marked sequence. -/
def ofMarking {u : Seq (ν + ν')} {t : Fin (Multiset.card (ν + ν')) → Bool} (h : u.IsMarking t) :
    Shuffle (u.markedLeft t h) (u.markedRight t h) where
  seq := u
  positions := Finset.univ.filter fun x => t x = true
  map_positions := by
    rw [sort_eq_filter]
    refine Eq.trans ?_ (Seq.ofFn_markedLeft h).symm
    simp
  map_compl := by
    rw [sort_compl_eq_filter]
    refine Eq.trans ?_ (Seq.ofFn_markedRight h).symm
    simp

variable (ν ν') in
/-- The sequences of content `ν + ν'` with a marked subsequence of content `ν`. -/
abbrev Marked : Type u :=
  (u : Seq (ν + ν')) × {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t}

/-- Shuffles are marked sequences. -/
noncomputable def equivMarking : ((i : Seq ν) × (j : Seq ν') × Shuffle i j) ≃ Marked ν ν' where
  toFun p := ⟨p.2.2.seq, _, p.2.2.isMarking⟩
  invFun q := ⟨_, _, ofMarking q.2.2⟩
  left_inv p := sigma_ext rfl (by simp [ofMarking])
  right_inv q := by
    obtain ⟨u, t, h⟩ := q
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    funext x
    simp [ofMarking]

/-- The sequence of a shuffle, from the two subsequences. -/
theorem seq_eq {i : Seq ν} {j : Seq ν'} (s : Shuffle i j) :
    s.seq = (i.append j).comp (shufflePerm fun x => decide (x ∈ s.positions)) := by
  have h := Seq.markedLeft_append_markedRight s.isMarking
  rw [s.markedLeft_eq, s.markedRight_eq] at h
  rw [h, Seq.comp_comp, inv_mul_cancel, Seq.comp_one]

/-- The first of the two sequences can stand at any positions, and a shuffle is determined by
them. -/
theorem existsUnique_positions (i : Seq ν) (j : Seq ν')
    {S : Finset (Fin (Multiset.card (ν + ν')))} (hS : S.card = Multiset.card ν) :
    ∃! s : Shuffle i j, s.positions = S := by
  refine existsUnique_of_exists_of_unique ?_ fun s s' h h' => ?_
  · have hc : markCount (fun x => decide (x ∈ S)) = Multiset.card ν := by
      rw [← hS, markCount]
      congr 1
      ext
      simp
    have h : ((i.append j).comp (shufflePerm fun x => decide (x ∈ S))).comp
        (shufflePerm fun x => decide (x ∈ S))⁻¹ = i.append j := by
      rw [Seq.comp_comp, mul_inv_cancel, Seq.comp_one]
    have h1 := Seq.isMarking_markOf h
    have h2 : markOf (Multiset.card ν) (shufflePerm fun x => decide (x ∈ S)) =
        fun x => decide (x ∈ S) := by
      funext x
      rw [Bool.eq_iff_iff, markOf_eq_true_iff, ← hc, shufflePerm_lt_iff]
    rw [h2] at h1
    obtain ⟨h3, h4⟩ := Seq.append_inj ((Seq.markedLeft_append_markedRight h1).trans h)
    have key : ∀ {i' : Seq ν} {j' : Seq ν'} (s : Shuffle i' j'), i' = i → j' = j →
        s.positions = S → ∃ s : Shuffle i j, s.positions = S := by
      rintro _ _ s rfl rfl hs
      exact ⟨s, hs⟩
    exact key (ofMarking h1) h3 h4 (by simp [ofMarking])
  · have h1 := s.seq_eq
    rw [h, ← h', ← s'.seq_eq] at h1
    have h2 := sigma_ext (p := ⟨i, j, s⟩) (q := ⟨i, j, s'⟩) h1 (h.trans h'.symm)
    simpa using h2

section Diagram

variable {i : Seq ν} {j : Seq ν'} (s : Shuffle i j) {k : Type v} [CommRing k]
  (Q : I → I → MvPolynomial (Fin 2) k)

/-- The diagram of a shuffle of `i` and `j` has `i j` at the top. -/
theorem idem_append_mul_diagram : idem Q (i.append j) * s.diagram Q = s.diagram Q := by
  have h := idem_mul_tauWord_mul_idem Q (shuffleWord fun x => decide (x ∈ s.positions)) s.seq
  have h1 := Seq.markedLeft_append_markedRight s.isMarking
  rw [s.markedLeft_eq, s.markedRight_eq] at h1
  rw [wordPerm_shuffleWord, ← h1] at h
  rw [s.diagram_eq, h]

/-- The diagram of a shuffle is homogeneous of the degree of the shuffle. -/
theorem diagram_mem_grading (c : I → I → ℤ) :
    s.diagram Q ∈ grading c Q (ν + ν') (s.degree c) := by
  have h := tauWord_shuffleWord_mul_idem_mem_grading Q c s.seq fun x => decide (x ∈ s.positions)
  rw [← s.diagram_eq] at h
  convert h using 2
  have h1 := Fintype.sum_prod_type' fun a b : Fin (Multiset.card (ν + ν')) =>
    if a < b ∧ decide (a ∈ s.positions) = false ∧ decide (b ∈ s.positions) = true then
      c (s.seq a) (s.seq b) else 0
  refine Eq.trans ?_ (congrArg Neg.neg h1)
  rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp [and_comm]

end Diagram

section Free

variable {k : Type v} [Field k] (c : I → I → ℤ) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsHomogeneous c Q)] (hpos : ∀ i, 0 < c i i)
  (hQ : ∀ c d, c ≠ d → Q c d ≠ 0 ∧ Q d c = MvPolynomial.rename (Equiv.swap 0 1) (Q c d))
include c hpos hQ

/-- The elements of `R(ν) 1_i ⊗ R(ν') 1_j` are combinations of tensors of basis elements. -/
theorem mem_span_tmul (i : Seq ν) (j : Seq ν') {z : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν'}
    (hz : z * (idem Q i ⊗ₜ[k] idem Q j) = z) :
    z ∈ Submodule.span k (Set.range fun p :
        (Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ)) ×
          (Equiv.Perm (Fin (Multiset.card ν')) × (Fin (Multiset.card ν') →₀ ℕ)) =>
      (dotMonomial Q p.1.2 * tauWord Q (permWord p.1.1) * idem Q i) ⊗ₜ[k]
        (dotMonomial Q p.2.2 * tauWord Q (permWord p.2.1) * idem Q j)) := by
  rw [← hz]
  clear hz
  induction z using TensorProduct.induction_on with
  | zero => rw [zero_mul]; exact zero_mem _
  | add z z' h h' => rw [add_mul]; exact add_mem h h'
  | tmul x y =>
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    have hx := mem_span_dotMonomial_mul_tauWord_mul_idem_of_mul_idem c Q hpos hQ i
      (x := x * idem Q i) (by rw [mul_assoc, idem_mul_idem])
    have hy := mem_span_dotMonomial_mul_tauWord_mul_idem_of_mul_idem c Q hpos hQ j
      (x := y * idem Q j) (by rw [mul_assoc, idem_mul_idem])
    have h := Submodule.apply_mem_map₂ (TensorProduct.mk k _ _) hx hy
    rw [Submodule.map₂_span_span, Set.image2_range] at h
    exact h

omit c [Fact (IsHomogeneous c Q)] hpos hQ in
/-- A combination of the diagrams of the markings of a sequence with one coefficient. -/
theorem sum_single {u : Seq (ν + ν')}
    [Fintype {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t}]
    [DecidableEq {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t}]
    (s : {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t})
    (z : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    ∑ t, juxt Q ν ν' ((Pi.single s z : {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t} →
        KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') t) * (tauWord Q (shuffleWord t.1) * idem Q u) =
      juxt Q ν ν' z * (tauWord Q (shuffleWord s.1) * idem Q u) := by
  rw [Finset.sum_eq_single s (fun t _ ht => by rw [Pi.single_eq_of_ne ht, map_zero, zero_mul])
    fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same]

/-- A combination of the diagrams of the markings of a sequence with coefficients in
`R(ν) ⊗ R(ν')` vanishes only if its coefficients do. -/
theorem eq_zero_of_sum_marking {u : Seq (ν + ν')}
    [Fintype {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t}]
    {x : {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t} →
      KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν'}
    (hx : ∀ t, x t * (idem Q (u.markedLeft _ t.2) ⊗ₜ[k] idem Q (u.markedRight _ t.2)) = x t)
    (h : ∑ t, juxt Q ν ν' (x t) * (tauWord Q (shuffleWord t.1) * idem Q u) = 0) : x = 0 := by
  classical
  have hred : ∀ {m : ℕ} (v : Equiv.Perm (Fin m)),
      Garside.Perm.invCount (wordPerm m (permWord v)) = (permWord v).length := fun v => by
    rw [wordPerm_permWord, length_permWord]
  have hli := linearIndependent_juxt_mul_tauWord_shuffleWord (k := k) Q hQ u
    (fun a : {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t} => a.1)
    Subtype.val_injective (fun a => a.2.markCount_eq)
    (fun a => u.markedLeft a.1 a.2) (fun a => u.markedRight a.1 a.2)
    (fun a => Seq.markedLeft_append_markedRight a.2)
    (fun v : Equiv.Perm (Fin (Multiset.card ν)) => permWord v)
    (fun v : Equiv.Perm (Fin (Multiset.card ν')) => permWord v)
    (fun v => lt_of_mem_of_invCount_wordPerm_eq (hred v))
    (fun v => lt_of_mem_of_invCount_wordPerm_eq (hred v)) (fun v => hred v) (fun v => hred v)
    (fun v w h => by simpa only [wordPerm_permWord] using h)
    (fun v w h => by simpa only [wordPerm_permWord] using h)
  let Φ : ({t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t} →
      KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') →ₗ[k] KLRAlgebra Q (ν + ν') :=
    { toFun := fun x => ∑ t, juxt Q ν ν' (x t) * (tauWord Q (shuffleWord t.1) * idem Q u)
      map_add' := fun x y => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum, RingHom.id_apply] }
  have hspan : x ∈ Submodule.span k (Set.range fun p :
      (_ : {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t}) ×
        (Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ)) ×
          (Equiv.Perm (Fin (Multiset.card ν')) × (Fin (Multiset.card ν') →₀ ℕ)) =>
      (Pi.single p.1 ((dotMonomial Q p.2.1.2 * tauWord Q (permWord p.2.1.1) *
          idem Q (u.markedLeft _ p.1.2)) ⊗ₜ[k] (dotMonomial Q p.2.2.2 *
            tauWord Q (permWord p.2.2.1) * idem Q (u.markedRight _ p.1.2))) :
        {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t} →
          KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν')) := by
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun a _ => ?_
    have h1 := Submodule.mem_map_of_mem (f := LinearMap.single k
      (fun _ : {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t} =>
        KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') a) (mem_span_tmul c Q hpos hQ _ _ (hx a))
    rw [Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨⟨a, p⟩, rfl⟩
  rw [← Finsupp.range_linearCombination] at hspan
  obtain ⟨l, rfl⟩ := hspan
  have h2 : Φ (Finsupp.linearCombination k _ l) = 0 := h
  rw [LinearMap.map_finsupp_linearCombination] at h2
  have h3 := linearIndependent_iff.1 hli l (by
    refine Eq.trans ?_ h2
    congr 2
    funext p
    exact (sum_single Q p.1 _).symm)
  rw [h3, map_zero]

/-- Every element of `1_{ν,ν'} R(ν + ν') 1_u` is a combination of the diagrams of the markings of
`u` with coefficients in `R(ν) ⊗ R(ν')`. -/
theorem exists_sum_marking {u : Seq (ν + ν')}
    [Fintype {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t}]
    {y : KLRAlgebra Q (ν + ν')} (hy : splitIdem Q ν ν' * y = y) (hy' : y * idem Q u = y) :
    ∃ x : {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t} →
      KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν',
    (∀ t, x t * (idem Q (u.markedLeft _ t.2) ⊗ₜ[k] idem Q (u.markedRight _ t.2)) = x t) ∧
    ∑ t, juxt Q ν ν' (x t) * (tauWord Q (shuffleWord t.1) * idem Q u) = y := by
  classical
  have h := mem_span_juxt_mul_tauWord_shuffleWord c Q hpos hQ u hy' hy
  clear hy hy'
  induction h using Submodule.span_induction with
  | zero => exact ⟨0, fun t => zero_mul _, by simp⟩
  | add y z _ _ h h' =>
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨x', hx', rfl⟩ := h'
    exact ⟨x + x', fun t => by rw [Pi.add_apply, add_mul, hx, hx'], by
      simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]⟩
  | smul r y _ h =>
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨r • x, fun t => by rw [Pi.smul_apply, smul_mul_assoc, hx], by
      simp only [Pi.smul_apply, map_smul, smul_mul_assoc, Finset.smul_sum]⟩
  | mem y h =>
    obtain ⟨s, h, v', e', v'', e'', rfl⟩ := h
    refine ⟨Pi.single ⟨s, h⟩ ((dotMonomial Q e' * tauWord Q (permWord v') *
      idem Q (u.markedLeft s h)) ⊗ₜ[k] (dotMonomial Q e'' * tauWord Q (permWord v'') *
        idem Q (u.markedRight s h))), fun t => ?_, sum_single Q ⟨s, h⟩ _⟩
    by_cases ht : t = ⟨s, h⟩
    · subst ht
      rw [Pi.single_eq_same, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc, idem_mul_idem,
        mul_assoc _ (idem Q _), idem_mul_idem]
    · rw [Pi.single_eq_of_ne ht, zero_mul]

/-- The restriction of the regular module is free on the diagrams of shuffles: every element of
`1_{ν,ν'} R(ν + ν')` is in exactly one way a combination of them with coefficients in
`R(ν) 1_i ⊗ R(ν') 1_j`. -/
theorem existsUnique_finsum_juxt_mul_diagram {y : KLRAlgebra Q (ν + ν')}
    (hy : splitIdem Q ν ν' * y = y) :
    ∃! x : (i : Seq ν) × (j : Seq ν') × Shuffle i j → KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν',
      (∀ s, x s * (idem Q s.1 ⊗ₜ[k] idem Q s.2.1) = x s) ∧
      ∑ᶠ s, juxt Q ν ν' (x s) * s.2.2.diagram Q = y := by
  classical
  let _ (u : Seq (ν + ν')) : Fintype {t : Fin (Multiset.card (ν + ν')) → Bool // u.IsMarking t} :=
    Fintype.ofFinite _
  let _ : Fintype ((i : Seq ν) × (j : Seq ν') × Shuffle i j) :=
    Fintype.ofEquiv _ equivMarking.symm
  have hsum : ∀ x : Marked ν ν' → KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν',
      ∑ᶠ s, juxt Q ν ν' (x (equivMarking s)) * s.2.2.diagram Q =
        ∑ u, ∑ t, juxt Q ν ν' (x ⟨u, t⟩) * (tauWord Q (shuffleWord t.1) * idem Q u) := fun x => by
    rw [finsum_eq_sum_of_fintype, ← Fintype.sum_sigma', ← equivMarking.sum_comp]
    exact Finset.sum_congr rfl fun s _ => by rw [s.2.2.diagram_eq]; rfl
  have hidem : ∀ x : Marked ν ν' → KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν',
      (∀ s : (i : Seq ν) × (j : Seq ν') × Shuffle i j,
        x (equivMarking s) * (idem Q s.1 ⊗ₜ[k] idem Q s.2.1) = x (equivMarking s)) ↔
      ∀ u t, x ⟨u, t⟩ * (idem Q (u.markedLeft _ t.2) ⊗ₜ[k] idem Q (u.markedRight _ t.2)) =
        x ⟨u, t⟩ := fun x => by
    refine ⟨fun h u t => ?_, fun h s => ?_⟩
    · have h1 := h (equivMarking.symm ⟨u, t⟩)
      rw [Equiv.apply_symm_apply] at h1
      exact h1
    · have h1 := h s.2.2.seq ⟨_, s.2.2.isMarking⟩
      rw [s.2.2.markedLeft_eq, s.2.2.markedRight_eq] at h1
      exact h1
  choose x hx hxy using fun u : Seq (ν + ν') => exists_sum_marking c Q hpos hQ
    (y := y * idem Q u) (u := u) (by rw [← mul_assoc, hy]) (by rw [mul_assoc, idem_mul_idem])
  refine ⟨fun s => x (equivMarking s).1 (equivMarking s).2, ⟨?_, ?_⟩, fun x' hx' => ?_⟩
  · exact (hidem fun q => x q.1 q.2).2 hx
  · refine (hsum fun q => x q.1 q.2).trans ?_
    simp only [hxy]
    rw [← Finset.mul_sum, sum_idem, mul_one]
  · obtain ⟨x', rfl⟩ : ∃ z : Marked ν ν' → KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν',
        x' = fun s => z (equivMarking s) :=
      ⟨fun q => x' (equivMarking.symm q), by simp only [Equiv.symm_apply_apply]⟩
    have h1 := (hidem x').1 hx'.1
    have h2 := (hsum x').symm.trans hx'.2
    have h3 : ∀ u, (fun t => x' ⟨u, t⟩) - x u = 0 := fun u => by
      refine eq_zero_of_sum_marking c Q hpos hQ (fun t => ?_) ?_
      · rw [Pi.sub_apply, sub_mul, h1, hx]
      · simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, hxy]
        rw [← h2, Finset.sum_mul, Finset.sum_eq_single u, sub_eq_zero, Finset.sum_mul]
        · exact Finset.sum_congr rfl fun t _ => by rw [mul_assoc, mul_assoc, idem_mul_idem]
        · intro v _ hv
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun t _ => ?_
          rw [mul_assoc, mul_assoc, idem_mul_idem_of_ne _ hv, mul_zero, mul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
    funext s
    exact congrFun (sub_eq_zero.1 (h3 (equivMarking s).1)) (equivMarking s).2

end Free

end Shuffle

end Published3.KLR
