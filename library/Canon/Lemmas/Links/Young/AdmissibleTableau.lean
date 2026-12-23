/-
Differences of contents in admissible standard tableaux.
-/
import Canon.Lemmas.Links.Hecke.OrthogonalForm
import Canon.Published.Young.AdmissibleTableau

/-!
# Differences of contents in admissible standard tableaux

In a `(k, r)`-admissible standard tableau the contents of the cells with the numbers `i` and
`i + 1`, and those of the cells with the numbers `i` and `i + 2`, are different modulo `r`. If the
exchange of the numbers `i` and `i + 1` does not give a `(k, r)`-admissible standard tableau, then
the contents of their cells differ by `1` or `-1` modulo `r`.
-/

namespace Published.Young

variable {μ : YoungDiagram} {n : ℕ}

/-- The cells of the shape that remains after the removal of the numbers `j`, `j + 1`, …. -/
theorem mem_truncatedShape (t : StandardTableau μ.cells n) (j : ℕ) (c : ℕ × ℕ) :
    c ∈ truncatedShape t j ↔ ∃ h : c ∈ μ.cells, (t.1 ⟨c, h⟩ : ℕ) < j := by
  rw [← YoungDiagram.mem_cells]
  simp [truncatedShape]

/-- The cell with the number `j` is the one that is added to the shape of the smaller numbers. -/
theorem mem_truncatedShape_succ (t : StandardTableau μ.cells n) (j : Fin n) (c : ℕ × ℕ) :
    c ∈ truncatedShape t (j + 1) ↔ c = t.1.symm j ∨ c ∈ truncatedShape t j := by
  rw [mem_truncatedShape, mem_truncatedShape]
  constructor
  · rintro ⟨h, hj⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | h'
    · exact Or.inr ⟨h, h'⟩
    · exact Or.inl (congrArg Subtype.val ((Equiv.eq_symm_apply _).2 (Fin.ext h')))
  · rintro (rfl | ⟨h, hj⟩)
    · exact ⟨(t.1.symm j).2, by simp⟩
    · exact ⟨h, hj.trans j.val.lt_succ_self⟩

/-- The cell with the number `j` is put at the end of its row. -/
theorem snd_symm (t : StandardTableau μ.cells n) (j : Fin n) :
    (t.1.symm j).1.2 = (truncatedShape t j).rowLen (t.1.symm j).1.1 := by
  have hx : (t.1.symm j : ℕ × ℕ) ∉ truncatedShape t j := by
    rw [mem_truncatedShape]
    rintro ⟨_, h⟩
    simp at h
  refine le_antisymm (le_of_not_gt fun h => ?_)
    (le_of_not_gt fun h => hx (YoungDiagram.mem_iff_lt_rowLen.2 h))
  have h' := (truncatedShape t (j + 1)).up_left_mem le_rfl h.le
    ((mem_truncatedShape_succ t j _).2 (Or.inl rfl))
  rcases (mem_truncatedShape_succ t j _).1 h' with h' | h'
  · exact h.ne (congrArg Prod.snd h')
  · exact lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.1 h')

/-- The cell with the number `j` makes its row longer by one. -/
theorem rowLen_truncatedShape_succ (t : StandardTableau μ.cells n) (j : Fin n) (a : ℕ) :
    (truncatedShape t (j + 1)).rowLen a =
      (truncatedShape t j).rowLen a + if a = (t.1.symm j).1.1 then 1 else 0 := by
  refine eq_of_forall_lt_iff fun b => ?_
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_truncatedShape_succ, YoungDiagram.mem_iff_lt_rowLen,
    Prod.ext_iff, snd_symm]
  split_ifs with h
  · subst h
    simp
    omega
  · simp [h]

variable {k r : ℕ}

/-- The cells of a `(k, r)`-admissible standard tableau lie in the first `k` rows. -/
theorem IsAdmissible.fst_lt {t : StandardTableau μ.cells n} (ht : IsAdmissible k r t) (j : Fin n) :
    (t.1.symm j).1.1 < k := by
  have h := (mem_truncatedShape_succ t j _).2 (Or.inl rfl)
  exact (YoungDiagram.mem_iff_lt_colLen.1
    (YoungDiagram.up_left_mem _ le_rfl (Nat.zero_le _) h)).trans_le (ht (j + 1) j.2).1

open Hecke.OrthogonalForm

/-- The contents of the cells with the numbers `i` and `i + 1` differ by less than `r`, and they are
not the same. -/
theorem IsAdmissible.difference_lt {t : StandardTableau μ.cells n} (ht : IsAdmissible k r t)
    (hr : 2 < r) (i : Fin (n - 1)) :
    difference (fun x : μ.cells => content x) i t.1 ≠ 0 ∧
      |difference (fun x : μ.cells => content x) i t.1| < r := by
  have h0 : i.val < n := by omega
  have h1 : i.val + 1 < n := by omega
  have ha := ht.fst_lt ⟨i, h0⟩
  have hb := ht.fst_lt ⟨i + 1, h1⟩
  have ht0 := (ht i h0.le).2
  have e := rowLen_truncatedShape_succ t ⟨i, h0⟩ (t.1.symm ⟨i + 1, h1⟩).1.1
  simp only [difference, content, snd_symm]
  generalize (t.1.symm ⟨i, h0⟩).1.1 = a at *
  generalize (t.1.symm ⟨i + 1, h1⟩).1.1 = b at *
  simp only [e]
  have := (truncatedShape t i).rowLen_anti a b
  have := (truncatedShape t i).rowLen_anti b a
  have := (truncatedShape t i).rowLen_anti 0 a a.zero_le
  have := (truncatedShape t i).rowLen_anti 0 b b.zero_le
  have := (truncatedShape t i).rowLen_anti a (k - 1) (by omega)
  have := (truncatedShape t i).rowLen_anti b (k - 1) (by omega)
  split_ifs <;> rw [abs_lt] <;> push_cast <;> omega

/-- The contents of the cells with the numbers `i` and `i + 2` are different modulo `r`. -/
theorem IsAdmissible.not_dvd_add {t : StandardTableau μ.cells n} (ht : IsAdmissible k r t)
    (hr : 2 < r) {i j : Fin (n - 1)} (hij : j.val = i.val + 1) :
    ¬ (r : ℤ) ∣ difference (fun x : μ.cells => content x) i t.1 +
      difference (fun x : μ.cells => content x) j t.1 := by
  obtain ⟨j, hj⟩ := j
  obtain rfl : j = i + 1 := hij
  have h0 : i.val < n := by omega
  have h1 : i.val + 1 < n := by omega
  have h2 : i.val + 1 + 1 < n := by omega
  have ha := ht.fst_lt ⟨i, h0⟩
  have hb := ht.fst_lt ⟨i + 1, h1⟩
  have hc := ht.fst_lt ⟨i + 1 + 1, h2⟩
  have ht0 := (ht i h0.le).2
  have ht3 := (ht (i + 1 + 1 + 1) h2).2
  have e0 := rowLen_truncatedShape_succ t ⟨i, h0⟩
  have e1 := rowLen_truncatedShape_succ t ⟨i + 1, h1⟩
  have e2 := rowLen_truncatedShape_succ t ⟨i + 1 + 1, h2⟩
  have l3 := (truncatedShape t (i + 1 + 1 + 1)).rowLen_anti
  simp only [difference, content, snd_symm, sub_add_sub_cancel]
  generalize (t.1.symm ⟨i, h0⟩).1.1 = a at *
  generalize (t.1.symm ⟨i + 1, h1⟩).1.1 = b at *
  generalize (t.1.symm ⟨i + 1 + 1, h2⟩).1.1 = c at *
  simp only [e0, e1, e2] at *
  have l0 := (truncatedShape t i).rowLen_anti
  generalize (truncatedShape t i).rowLen = L at *
  have := l0 a c
  have := l0 c a
  have := l0 0 a a.zero_le
  have := l0 0 c c.zero_le
  have := l0 a (k - 1) (by omega)
  have := l0 c (k - 1) (by omega)
  have := l3 a c
  intro h
  have h' := Int.eq_zero_of_abs_lt_dvd h
  rw [abs_lt] at h'
  by_cases hca : c = a
  · subst hca
    split_ifs at h' <;> push_cast at h' <;> omega
  · by_cases hcb : c = b
    · subst hcb
      simp only [hca, Ne.symm hca, if_true, if_false] at *
      push_cast at h'
      split_ifs at ht3 <;> omega
    · simp only [hca, hcb, if_false] at h'
      push_cast at h'
      omega

/-- If the cells with the numbers `i` and `i + 1` are in the same row, then the second one has the
larger content, by `1`. -/
theorem difference_of_fst_eq (t : StandardTableau μ.cells n) {i : Fin (n - 1)}
    (h : (t.1.symm ⟨i, by omega⟩).1.1 = (t.1.symm ⟨i + 1, by omega⟩).1.1) :
    difference (fun x : μ.cells => content x) i t.1 = -1 := by
  have e := rowLen_truncatedShape_succ t ⟨i, by omega⟩ (t.1.symm ⟨i + 1, by omega⟩).1.1
  rw [if_pos h.symm] at e
  simp only [difference, content, snd_symm, e, h]
  omega

/-- If the cells with the numbers `i` and `i + 1` are in the same column, then the first one has the
larger content, by `1`. -/
theorem difference_of_snd_eq (t : StandardTableau μ.cells n) {i : Fin (n - 1)}
    (h : (t.1.symm ⟨i, by omega⟩).1.2 = (t.1.symm ⟨i + 1, by omega⟩).1.2) :
    difference (fun x : μ.cells => content x) i t.1 = 1 := by
  have h0 : i.val < n := by omega
  have h1 : i.val + 1 < n := by omega
  have hne : t.1.symm ⟨i, h0⟩ ≠ t.1.symm ⟨i + 1, h1⟩ := fun h => by
    simpa using congrArg Fin.val (t.1.symm.injective h)
  have hlt : (t.1.symm ⟨i, h0⟩).1.1 < (t.1.symm ⟨i + 1, h1⟩).1.1 := by
    refine lt_of_not_ge fun hle => ?_
    have := t.2.2 _ _ h.symm (lt_of_le_of_ne hle fun e => hne (Subtype.ext (Prod.ext e.symm h)))
    simp [Fin.lt_def] at this
  have e := rowLen_truncatedShape_succ t ⟨i, h0⟩
  have e1 := rowLen_truncatedShape_succ t ⟨i + 1, h1⟩
  have h2 := (truncatedShape t (i + 1 + 1)).rowLen_anti ((t.1.symm ⟨i, h0⟩).1.1 + 1) _ hlt
  have h3 := (truncatedShape t i).rowLen_anti _ ((t.1.symm ⟨i, h0⟩).1.1 + 1) (Nat.le_succ _)
  have hx := snd_symm t ⟨i, h0⟩
  have hy := snd_symm t ⟨i + 1, h1⟩
  simp only [difference, content]
  simp only at e e1 hx hy h
  rw [e, if_neg hlt.ne'] at hy
  simp only [e1, e, if_pos, if_neg hlt.ne', if_neg (Nat.succ_ne_self _)] at h2
  split_ifs at h2 <;> omega

/-- If the contents of the cells with the numbers `i` and `i + 1` do not differ by `1` or `-1`, then
the exchange of these numbers gives a standard tableau. -/
theorem isStandard_exchange (t : StandardTableau μ.cells n) {i : Fin (n - 1)}
    (h : difference (fun x : μ.cells => content x) i t.1 ≠ 1)
    (h' : difference (fun x : μ.cells => content x) i t.1 ≠ -1) :
    IsStandard (exchange i t.1) := by
  have h0 : i.val < n := by omega
  have h1 : i.val + 1 < n := by omega
  have key (c d : μ.cells) (hcd : t.1 c < t.1 d)
      (hi : c = t.1.symm ⟨i, h0⟩ → d ≠ t.1.symm ⟨i + 1, h1⟩) :
      exchange i t.1 c < exchange i t.1 d := by
    have hi' (hc : (t.1 c : ℕ) = i) : (t.1 d : ℕ) ≠ i + 1 := fun hd =>
      hi ((Equiv.eq_symm_apply _).2 (Fin.ext hc)) ((Equiv.eq_symm_apply _).2 (Fin.ext hd))
    rw [Fin.lt_def] at hcd ⊢
    rw [exchange_apply_val, exchange_apply_val]
    split_ifs <;> omega
  refine ⟨fun c d hr hc => key c d (t.2.1 c d hr hc) ?_,
    fun c d hr hc => key c d (t.2.2 c d hr hc) ?_⟩
  · rintro rfl rfl
    exact h' (difference_of_fst_eq t hr)
  · rintro rfl rfl
    exact h (difference_of_snd_eq t hr)

/-- The exchange of the numbers `i` and `i + 1` changes only the shape of the numbers `0, …, i`. -/
theorem truncatedShape_of_exchange {s t : StandardTableau μ.cells n} {i : Fin (n - 1)}
    (h : s.1 = exchange i t.1) {j : ℕ} (hj : j ≠ i + 1) :
    truncatedShape s j = truncatedShape t j := by
  refine YoungDiagram.ext (Finset.ext fun c => ?_)
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_truncatedShape, mem_truncatedShape]
  refine exists_congr fun hc => ?_
  rw [h, exchange_apply_val]
  split_ifs <;> omega

/-- If the exchange of the numbers `i` and `i + 1` does not give a `(k, r)`-admissible standard
tableau, then the contents of their cells differ by `1` or `-1` modulo `r`. -/
theorem IsAdmissible.dvd_of_exchange_notMem {t : StandardTableau μ.cells n}
    (ht : IsAdmissible k r t) {i : Fin (n - 1)}
    (h : exchange i t.1 ∉ Set.range fun u : AdmissibleTableau k r μ n => u.1.1) :
    (r : ℤ) ∣ difference (fun x : μ.cells => content x) i t.1 - 1 ∨
      (r : ℤ) ∣ difference (fun x : μ.cells => content x) i t.1 + 1 := by
  by_contra! hd
  have hs : IsStandard (exchange i t.1) :=
    isStandard_exchange t (fun e => hd.1 (by simp [e])) fun e => hd.2 (by simp [e])
  refine h ⟨⟨⟨_, hs⟩, fun j hj => ?_⟩, rfl⟩
  have h0 : i.val < n := by omega
  have h1 : i.val + 1 < n := by omega
  have hsame (j : ℕ) (hj : j ≠ i + 1) :
      truncatedShape ⟨exchange i t.1, hs⟩ j = truncatedShape t j :=
    truncatedShape_of_exchange rfl hj
  by_cases hji : j = i + 1
  · subst hji
    have e := rowLen_truncatedShape_succ t ⟨i, h0⟩
    have e1 := rowLen_truncatedShape_succ t ⟨i + 1, h1⟩
    have e' := rowLen_truncatedShape_succ ⟨exchange i t.1, hs⟩ ⟨i, h0⟩
    have hx : (exchange i t.1).symm ⟨i, h0⟩ = t.1.symm ⟨i + 1, h1⟩ := by simp [exchange]
    have hx0 := snd_symm t ⟨i, h0⟩
    have hx1 := snd_symm t ⟨i + 1, h1⟩
    have ht0 := (ht i h0.le).2
    have ht2 := (ht (i + 1 + 1) h1).2
    refine ⟨not_lt.1 fun hk => ?_, ?_⟩
    · rw [← YoungDiagram.mem_iff_lt_colLen, mem_truncatedShape] at hk
      obtain ⟨hc, hk⟩ := hk
      refine (ht n le_rfl).1.not_gt ?_
      rw [← YoungDiagram.mem_iff_lt_colLen, mem_truncatedShape]
      exact ⟨hc, (t.1 _).2⟩
    · simp only [difference, content] at hd
      simp only [hx, hsame i (by omega)] at e'
      simp only at e e1 hx0 hx1
      simp only [e, e1, e', hx0, hx1] at *
      generalize (t.1.symm ⟨i, h0⟩).1.1 = a at *
      generalize (t.1.symm ⟨i + 1, h1⟩).1.1 = b at *
      by_contra hn
      obtain rfl : 0 = b := by by_contra hb; rw [if_neg hb] at hn; omega
      obtain rfl : k - 1 = a := by by_contra ha; rw [if_neg ha] at ht2; split_ifs at * <;> omega
      have hk : ¬k - 1 = 0 := by intro hk; simp only [hk, if_true] at *; omega
      have hk' : 1 < k := by omega
      simp only [hk, Ne.symm hk, if_true, if_false] at *
      exact hd.1 ⟨-1, by omega⟩
  · rw [hsame j hji]
    exact ht j hj

/-- The shape of the numbers `0, …, j - 1` has `j` cells. -/
theorem card_truncatedShape (t : StandardTableau μ.cells n) {j : ℕ} (hj : j ≤ n) :
    (truncatedShape t j).card = j := by
  rw [YoungDiagram.card, truncatedShape, Finset.card_map]
  refine (Finset.card_nbij (t := Finset.range j) (fun c => (t.1 c : ℕ))
    (fun c hc => by simpa using hc) (fun c _ d _ h => t.1.injective (Fin.ext h))
    fun m hm => ?_).trans (Finset.card_range j)
  have hm : m < j := by simpa using hm
  exact ⟨t.1.symm ⟨m, hm.trans_le hj⟩, by simpa using hm, by simp⟩

/-- The shapes of a standard tableau grow. -/
theorem truncatedShape_mono (t : StandardTableau μ.cells n) : Monotone (truncatedShape t) :=
  fun i j hij c hc => by
    rw [← YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_truncatedShape] at hc ⊢
    exact ⟨hc.1, hc.2.trans_le hij⟩

/-- The last shape of a standard tableau is its own. -/
theorem truncatedShape_self (t : StandardTableau μ.cells n) : truncatedShape t n = μ := by
  refine YoungDiagram.ext (Finset.ext fun c => ?_)
  rw [YoungDiagram.mem_cells, mem_truncatedShape]
  exact ⟨fun h => h.1, fun h => ⟨h, (t.1 _).2⟩⟩

/-- A standard tableau is a way to build up its shape from the empty diagram, one cell at a time. -/
theorem exists_standardTableau (p : Fin (n + 1) → YoungDiagram) (hp : Monotone p)
    (hc : ∀ j, (p j).card = j) (hμ : p (Fin.last n) = μ) :
    ∃ t : StandardTableau μ.cells n, ∀ j : Fin (n + 1), truncatedShape t j = p j := by
  have h (j : Fin n) : ∃ x, x ∉ p j.castSucc ∧ ∀ c, c ∈ p j.succ ↔ c = x ∨ c ∈ p j.castSucc := by
    have h : (p j.castSucc).cells ⊆ (p j.succ).cells := hp j.castSucc_lt_succ.le
    have h' : (p j.castSucc).card + 1 = (p j.succ).card := by simp [hc]
    obtain ⟨x, hx, e⟩ := Finset.exists_eq_insert_iff.2 ⟨h, h'⟩
    exact ⟨x, hx, fun c => by
      rw [← YoungDiagram.mem_cells, ← e, Finset.mem_insert, YoungDiagram.mem_cells]⟩
  choose x hx hx' using h
  have hlt (i : Fin n) (j : Fin (n + 1)) : x i ∈ p j ↔ (i : ℕ) < j := by
    refine ⟨fun h => not_le.1 fun hji => hx i (hp (Fin.le_def.2 hji) h), fun h => ?_⟩
    exact hp (show i.succ ≤ j from Nat.succ_le_of_lt h) ((hx' i _).2 (Or.inl rfl))
  let f (j : Fin n) : μ.cells := ⟨x j, hμ ▸ (hlt j (Fin.last n)).2 j.2⟩
  have hf : f.Bijective := by
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨fun i j hij => ?_, ?_⟩
    · have hij : x i = x j := congrArg Subtype.val hij
      rcases lt_trichotomy i j with h | h | h
      · exact (hx j (hij ▸ (hlt i j.castSucc).2 h)).elim
      · exact h
      · exact (hx i (hij ▸ (hlt j i.castSucc).2 h)).elim
    · rw [Fintype.card_fin, Fintype.card_coe, ← hμ]
      exact (hc (Fin.last n)).symm
  let e := Equiv.ofBijective f hf
  have he (j : Fin (n + 1)) (c : μ.cells) : c.1 ∈ p j ↔ (e.symm c : ℕ) < j := by
    rw [← hlt, show x (e.symm c) = c.1 from congrArg Subtype.val (e.apply_symm_apply c)]
  have key (c d : μ.cells) (hcd : c.1 ≤ d.1) (hne : c ≠ d) : e.symm c < e.symm d := by
    refine lt_of_le_of_ne (Nat.lt_succ_iff.1 ((he (e.symm d).succ c).1 ?_))
      (e.symm.injective.ne hne)
    exact (p _).isLowerSet hcd ((he (e.symm d).succ d).2 (Nat.lt_succ_self _))
  refine ⟨⟨e.symm, fun c d h h' => key c d ⟨h.le, h'.le⟩ ?_,
    fun c d h h' => key c d ⟨h'.le, h.le⟩ ?_⟩, fun j => ?_⟩
  · rintro rfl
    exact h'.false
  · rintro rfl
    exact h'.false
  · refine YoungDiagram.ext (Finset.ext fun c => ?_)
    rw [YoungDiagram.mem_cells, mem_truncatedShape]
    refine ⟨fun ⟨h, h'⟩ => (he j ⟨c, h⟩).2 h', fun h => ?_⟩
    have hc : c ∈ μ.cells := hμ ▸ hp (Fin.le_last j) h
    exact ⟨hc, (he j ⟨c, hc⟩).1 h⟩

/-- A standard tableau is determined by its shapes. -/
theorem eq_of_truncatedShape_eq {t u : StandardTableau μ.cells n}
    (h : ∀ j ≤ n, truncatedShape t j = truncatedShape u j) : t = u := by
  have key (c : μ.cells) (j : ℕ) (hj : j ≤ n) : (t.1 c : ℕ) < j ↔ (u.1 c : ℕ) < j := by
    have h' := mem_truncatedShape t j c
    rw [h j hj, mem_truncatedShape] at h'
    simpa using h'.symm
  refine Subtype.ext (Equiv.ext fun c => Fin.ext (le_antisymm ?_ ?_))
  · exact Nat.lt_succ_iff.1 ((key c _ (u.1 c).2).2 (Nat.lt_succ_self _))
  · exact Nat.lt_succ_iff.1 ((key c _ (t.1 c).2).1 (Nat.lt_succ_self _))

end Published.Young
