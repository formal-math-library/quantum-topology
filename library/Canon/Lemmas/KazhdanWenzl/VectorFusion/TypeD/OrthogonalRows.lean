/-
The Young diagrams that label the representations of `O(2 n)` by dominant weights of `SO(2 n)`.
-/
import Canon.Lemmas.BoxRule.Rows
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Hooks

/-!
# Diagrams for `O(2 n)` from weights of `SO(2 n)`

An irreducible representation of `O(2 n)` is determined by the dominant weight `w` of one of its
constituents over `SO(2 n)`, with non-negative last coordinate, and, if this coordinate is zero, by
a sign.  Its diagram has the rows of `w`; for the negative sign the first column is reflected.

## Main definitions

* `TubaWenzl.IsStep`: two vectors differ by a unit vector.
* `TubaWenzl.orthDiagram`: the diagram of a weight with a sign.

## Main results

* `TubaWenzl.adjacent_orthDiagram`: the one-box rule for these diagrams.
* `TubaWenzl.orthDiagram_mem`, `TubaWenzl.exists_orthDiagram_eq`: the weights of level `M` give the
  labels of the orthogonal fusion category, the last one replaced by a hook.
-/

namespace TubaWenzl

open BWMAlgebra

/-- Two vectors differ by a unit vector. -/
def IsStep {ι R : Type*} [Add R] [One R] (x y : ι → R) : Prop :=
  ∃ i, (y i = x i + 1 ∨ x i = y i + 1) ∧ ∀ j, j ≠ i → y j = x j

/-- Diagrams with at most `N` rows are one box apart when their rows differ by a unit vector. -/
theorem adjacent_iff_isStep {N : ℕ} {μ ν : YoungDiagram} (hμ : μ.colLen 0 ≤ N)
    (hν : ν.colLen 0 ≤ N) :
    Adjacent μ ν ↔ IsStep (fun l : Fin N => μ.rowLen l) fun l => ν.rowLen l := by
  rw [adjacent_iff_exists_dotProduct hμ hν]
  simp only [IsStep]
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨i, u, rfl⟩ := dotProduct_self_eq_one_iff.1 hv
    refine ⟨i, ?_, fun j hj => ?_⟩
    · have := congrFun h i
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      rcases Int.units_eq_one_or u with rfl | rfl <;> push_cast at this <;> omega
    · simpa [hj] using congrFun h j
  · rintro ⟨i, hi, h⟩
    have hu : ∃ u : ℤˣ, (ν.rowLen i : ℤ) = μ.rowLen i + u := by
      rcases hi with hi | hi
      · exact ⟨1, by push_cast; omega⟩
      · exact ⟨-1, by push_cast; omega⟩
    obtain ⟨u, hu⟩ := hu
    refine ⟨Pi.single i u, dotProduct_self_eq_one_iff.2 ⟨i, u, rfl⟩, funext fun j => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · simp [hu]
    · simp [hj, h j hj]

variable {n : ℕ}

/-- The rows of the diagram: those of the weight, and, for the sign, a box in every row `i`, and in
every row `2 n - 1 - i`, for which the coordinate `w i` is zero. -/
def orthRows (w : Fin n → ℕ) (ε : Bool) (j : Fin (2 * n)) : ℕ :=
  if h : j.val < n then max (w ⟨j, h⟩) ε.toNat
  else if w ⟨2 * n - 1 - j, by omega⟩ = 0 then ε.toNat else 0

/-- The `i`-th row from above. -/
def upperRow (i : Fin n) : Fin (2 * n) := ⟨i, by omega⟩

/-- The `i`-th row from below. -/
def lowerRow (i : Fin n) : Fin (2 * n) := ⟨2 * n - 1 - i, by omega⟩

/-- The rows from above. -/
theorem orthRows_upperRow (w : Fin n → ℕ) (ε : Bool) (i : Fin n) :
    orthRows w ε (upperRow i) = max (w i) ε.toNat :=
  dif_pos i.isLt

/-- The rows from below. -/
theorem orthRows_lowerRow (w : Fin n → ℕ) (ε : Bool) (i : Fin n) :
    orthRows w ε (lowerRow i) = if w i = 0 then ε.toNat else 0 := by
  have h : (⟨2 * n - 1 - (2 * n - 1 - i), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
  rw [orthRows, dif_neg (by simp [lowerRow]; omega)]
  simp only [lowerRow, h]

/-- Every row is one from above or one from below. -/
theorem exists_row (j : Fin (2 * n)) : ∃ i : Fin n, j = upperRow i ∨ j = lowerRow i := by
  by_cases h : j.val < n
  · exact ⟨⟨j, h⟩, Or.inl rfl⟩
  · exact ⟨⟨2 * n - 1 - j, by omega⟩, Or.inr (Fin.ext (by simp [lowerRow]; omega))⟩

/-- The rows decrease when the coordinates do. -/
theorem antitone_orthRows {w : Fin n → ℕ} (hw : Antitone w) (ε : Bool) :
    Antitone (orthRows w ε) := fun j j' hj => by
  obtain ⟨i, rfl | rfl⟩ := exists_row j <;> obtain ⟨i', rfl | rfl⟩ := exists_row j' <;>
    simp only [orthRows_upperRow, orthRows_lowerRow] <;>
    simp only [upperRow, lowerRow, Fin.mk_le_mk] at hj
  · exact max_le_max (hw hj) le_rfl
  · split_ifs
    exacts [le_max_right _ _, Nat.zero_le _]
  · omega
  · have := @hw i' i (Fin.mk_le_mk.2 (by omega))
    split_ifs <;> omega

/-- The rows from above and from below are different ones. -/
theorem upperRow_ne_lowerRow (i i' : Fin n) : upperRow i ≠ lowerRow i' := fun h => by
  simp only [upperRow, lowerRow, Fin.mk.injEq] at h
  omega

/-- Different coordinates have different rows. -/
theorem upperRow_injective : Function.Injective (upperRow (n := n)) := fun _ _ h =>
  Fin.ext (Fin.mk.inj h)

/-- Different coordinates have different rows. -/
theorem lowerRow_injective : Function.Injective (lowerRow (n := n)) := fun _ _ h =>
  Fin.ext (by have := Fin.mk.inj h; omega)

/-- **Steps of the rows.**  The diagrams of two weights with signs differ by one box when the
weights differ by a unit vector and, if their last coordinates are zero, the signs agree. -/
theorem isStep_orthRows {w w' : Fin n → ℕ} (hw : Antitone w) (hw' : Antitone w') {l : Fin n}
    (hl : ∀ i, i ≤ l) {ε ε' : Bool} (hε : ε = true → w l = 0) (hε' : ε' = true → w' l = 0) :
    IsStep (orthRows w ε) (orthRows w' ε') ↔
      IsStep w w' ∧ (w l = 0 → w' l = 0 → ε = ε') := by
  have h1 := ε.toNat_le
  have h2 := ε'.toNat_le
  have h3 : ε.toNat = ε'.toNat → ε = ε' := fun h => by cases ε <;> cases ε' <;> simp_all
  have h3' : ε = ε' → ε.toNat = ε'.toNat := congrArg _
  have hu := orthRows_upperRow w ε
  have hu' := orthRows_upperRow w' ε'
  have hd := orthRows_lowerRow w ε
  have hd' := orthRows_lowerRow w' ε'
  generalize ε.toNat = e at *
  generalize ε'.toNat = e' at *
  constructor
  · rintro ⟨j, hj, h⟩
    have hup : ∀ k, upperRow k ≠ j → max (w' k) e' = max (w k) e := fun k hk => by
      rw [← hu, ← hu', h _ hk]
    have hlow : ∀ k, lowerRow k ≠ j → (if w' k = 0 then e' else 0) = if w k = 0 then e else 0 :=
      fun k hk => by rw [← hd, ← hd', h _ hk]
    obtain ⟨i, hi, hne⟩ : ∃ i, (w' i = w i + 1 ∨ w i = w' i + 1) ∧
        ∀ k, k ≠ i → upperRow k ≠ j ∧ lowerRow k ≠ j := by
      obtain ⟨i, rfl | rfl⟩ := exists_row j
      · refine ⟨i, ?_, fun k hk => ⟨upperRow_injective.ne hk, (upperRow_ne_lowerRow _ _).symm⟩⟩
        have := hlow i (upperRow_ne_lowerRow _ _).symm
        rw [hu, hu'] at hj
        grind
      · refine ⟨i, ?_, fun k hk => ⟨upperRow_ne_lowerRow _ _, lowerRow_injective.ne hk⟩⟩
        have := hup i (upperRow_ne_lowerRow _ _)
        rw [hd, hd'] at hj
        grind
    refine ⟨⟨i, hi, fun k hk => ?_⟩, fun hl1 hl2 => h3 ?_⟩
    · have h4 := hup k (hne k hk).1
      have h5 := hlow k (hne k hk).2
      split_ifs at h5 <;> omega
    · have h4 := hup l (hne l fun e => by rw [← e] at hi; omega).1
      omega
  · rintro ⟨⟨i, hi, h⟩, hc⟩
    have hup : ∀ k, k ≠ i → max (w' k) e' = max (w k) e ∧
        (if w' k = 0 then e' else 0) = if w k = 0 then e else 0 := fun k hk => by
      have h4 := hw (hl k)
      have h5 := hw' (hl k)
      have h6 := h k hk
      have h7 : w k = 0 → e = e' := fun h0 => h3' (hc (by omega) (by omega))
      grind
    obtain ⟨j, hj, hne⟩ : ∃ j, (orthRows w' ε' j = orthRows w ε j + 1 ∨
        orthRows w ε j = orthRows w' ε' j + 1) ∧
        ∀ k, k ≠ j → k = upperRow i ∨ k = lowerRow i → orthRows w' ε' k = orthRows w ε k := by
      by_cases hup : max (w' i) e' = max (w i) e
      · refine ⟨lowerRow i, ?_, fun k hk hk' => ?_⟩
        · rw [hd, hd']
          grind
        · rw [hk'.resolve_right hk, hu, hu', hup]
      · refine ⟨upperRow i, ?_, fun k hk hk' => ?_⟩
        · rw [hu, hu']
          grind
        · rw [hk'.resolve_left hk, hd, hd']
          grind
    refine ⟨j, hj, fun k hk => ?_⟩
    obtain ⟨m, hm⟩ := exists_row k
    by_cases hmi : m = i
    · rw [hne k hk (hmi ▸ hm)]
    · rcases hm with rfl | rfl
      · rw [hu, hu', (hup m hmi).1]
      · rw [hd, hd', (hup m hmi).2]

/-- The diagram of a dominant weight with a sign. -/
def orthDiagram (w : Fin n → ℕ) (hw : Antitone w) (ε : Bool) : YoungDiagram :=
  rowsDiagram (orthRows w ε) (antitone_orthRows hw ε)

variable {w w' : Fin n → ℕ} (hw : Antitone w) (hw' : Antitone w') {ε ε' : Bool} {l : Fin n}

/-- The rows of the diagram. -/
theorem rowLen_orthDiagram (j : Fin (2 * n)) : (orthDiagram w hw ε).rowLen j = orthRows w ε j :=
  rowLen_rowsDiagram _ j.isLt

/-- The diagram has at most `2 n` rows. -/
theorem colLen_orthDiagram_le : (orthDiagram w hw ε).colLen 0 ≤ 2 * n :=
  colLen_rowsDiagram_le _ 0

/-- The one-box rule for the diagrams of weights with signs. -/
theorem adjacent_orthDiagram (hl : ∀ i, i ≤ l) (hε : ε = true → w l = 0)
    (hε' : ε' = true → w' l = 0) :
    Adjacent (orthDiagram w hw ε) (orthDiagram w' hw' ε') ↔
      IsStep w w' ∧ (w l = 0 → w' l = 0 → ε = ε') := by
  refine (adjacent_iff_isStep (colLen_orthDiagram_le hw) (colLen_orthDiagram_le hw')).trans ?_
  rw [← isStep_orthRows hw hw' hl hε hε']
  exact iff_of_eq (congrArg₂ _ (funext fun j => rowLen_orthDiagram hw j)
    (funext fun j => rowLen_orthDiagram hw' j))

/-- Different weights with signs have different diagrams. -/
theorem orthDiagram_injective (hε : ε = true → w l = 0) (hε' : ε' = true → w' l = 0)
    (h : orthDiagram w hw ε = orthDiagram w' hw' ε') : w = w' ∧ ε = ε' := by
  have hr : orthRows w ε = orthRows w' ε' := funext fun j => by
    rw [← rowLen_orthDiagram hw, ← rowLen_orthDiagram hw', h]
  have h1 := ε.toNat_le
  have h2 := ε'.toNat_le
  have h3 : ε.toNat = ε'.toNat → ε = ε' := fun h => by cases ε <;> cases ε' <;> simp_all
  have hw : w = w' := funext fun i => by
    have hu := congrFun hr (upperRow i)
    have hd := congrFun hr (lowerRow i)
    rw [orthRows_upperRow, orthRows_upperRow] at hu
    rw [orthRows_lowerRow, orthRows_lowerRow] at hd
    grind
  refine ⟨hw, h3 ?_⟩
  have hu := congrFun hr (upperRow l)
  rw [orthRows_upperRow, orthRows_upperRow, hw] at hu
  cases ε <;> cases ε' <;> simp_all

open YoungDiagram

/-- The bound on the first two columns in terms of the rows. -/
theorem colLen_add_colLen_le_iff {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ 2 * n) :
    μ.colLen 0 + μ.colLen 1 ≤ 2 * n ↔
      ∀ i : Fin n, μ.rowLen (lowerRow i) = 0 ∨ μ.rowLen (upperRow i) ≤ 1 := by
  have h0 : ∀ i, i < μ.colLen 0 ↔ 0 < μ.rowLen i := fun i => by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
  have h1 : ∀ i, i < μ.colLen 1 ↔ 1 < μ.rowLen i := fun i => by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen]
  constructor
  · intro h i
    have h2 := h0 (lowerRow i)
    have h3 := h1 (upperRow i)
    simp only [lowerRow, upperRow] at h2 h3 ⊢
    omega
  · intro h
    by_contra hlt
    have hanti := μ.colLen_anti 0 1 zero_le_one
    have h2 := h0 (μ.colLen 0 - 1)
    have h3 := h1 (2 * n - μ.colLen 0)
    have h4 := h ⟨2 * n - μ.colLen 0, by omega⟩
    simp only [lowerRow, upperRow] at h4
    rw [show 2 * n - 1 - (2 * n - μ.colLen 0) = μ.colLen 0 - 1 by omega] at h4
    omega

variable {M : ℕ}

/-- The diagram of the weight `M ε₁` with the negative sign is a hook. -/
theorem orthDiagram_eq_hookShape (hn : 2 ≤ n) (hM : 1 ≤ M) (h0 : w ⟨0, by omega⟩ = M)
    (h : ∀ i : Fin n, i.val ≠ 0 → w i = 0) :
    orthDiagram w hw true = hookShape (M - 1) (2 * n - 2) := by
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_hookShape]
  by_cases hi : i < 2 * n
  · obtain ⟨k, hk⟩ := exists_row ⟨i, hi⟩
    have hr := rowLen_orthDiagram hw (ε := true) ⟨i, hi⟩
    rw [mem_iff_lt_rowLen, hr]
    have hk0 : w k = if k.val = 0 then M else 0 := by
      split_ifs with h1
      · rw [← h0, show k = ⟨0, by omega⟩ from Fin.ext h1]
      · exact h k h1
    rcases hk with hk | hk
    · rw [hk, orthRows_upperRow, hk0]
      have hk' : i = k := congrArg Fin.val hk
      simp only [Bool.toNat_true]
      split_ifs <;> omega
    · rw [hk, orthRows_lowerRow, hk0]
      have hk' : i = 2 * n - 1 - k := congrArg Fin.val hk
      simp only [Bool.toNat_true]
      split_ifs <;> omega
  · refine iff_of_false (fun h1 => hi ?_) (by omega)
    exact (mem_iff_lt_colLen.1 (up_left_mem _ le_rfl (Nat.zero_le j) h1)).trans_le
      (colLen_orthDiagram_le hw)

/-- The diagram of the weight `0` is empty for the positive sign. -/
theorem orthDiagram_zero_false (h : Antitone (0 : Fin n → ℕ)) : orthDiagram 0 h false = ⊥ := by
  have h0 : orthRows (0 : Fin n → ℕ) false = 0 := funext fun j => by
    obtain ⟨i, rfl | rfl⟩ := exists_row j
    · rw [orthRows_upperRow]; rfl
    · rw [orthRows_lowerRow]; rfl
  simp only [orthDiagram, h0]
  exact rowsDiagram_zero _

/-- The diagram of the weight `0` is a column for the negative sign. -/
theorem orthDiagram_zero_true (hn : 1 ≤ n) (h : Antitone (0 : Fin n → ℕ)) :
    orthDiagram 0 h true = hookShape 0 (2 * n - 1) := by
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_hookShape, orthDiagram, mem_rowsDiagram]
  have h0 : ∀ j, orthRows (0 : Fin n → ℕ) true j = 1 := fun j => by
    obtain ⟨i, rfl | rfl⟩ := exists_row j
    · rw [orthRows_upperRow]; rfl
    · rw [orthRows_lowerRow]; rfl
  simp only [h0]
  exact ⟨fun ⟨h1, h2⟩ => by omega, fun h1 => ⟨by omega, by omega⟩⟩

/-- The diagram of a weight of level `M` is a label of the orthogonal fusion category or, for the
weight `M ε₁` and the negative sign, a hook. -/
theorem orthDiagram_mem (hM : 2 ≤ M) (hn : 2 ≤ n) (hlev : w ⟨0, by omega⟩ + w ⟨1, by omega⟩ ≤ M) :
    orthDiagram w hw ε ∈ insert (hookShape (M - 1) (2 * n - 2)) (orthogonalLabels (2 * n) M) := by
  have he := ε.toNat_le
  by_cases h : ε = true ∧ w ⟨0, by omega⟩ = M
  · obtain ⟨rfl, h⟩ := h
    refine Or.inl (orthDiagram_eq_hookShape hw hn (by omega) h fun i hi => ?_)
    have := @hw ⟨1, by omega⟩ i (Fin.mk_le_mk.2 (by omega))
    omega
  · refine Or.inr ⟨(colLen_add_colLen_le_iff (colLen_orthDiagram_le hw)).2 fun i => ?_, ?_⟩
    · rw [rowLen_orthDiagram, rowLen_orthDiagram, orthRows_lowerRow, orthRows_upperRow]
      grind
    · have h0 := rowLen_orthDiagram hw (ε := ε) (upperRow ⟨0, by omega⟩)
      have h1 := rowLen_orthDiagram hw (ε := ε) (upperRow ⟨1, by omega⟩)
      rw [orthRows_upperRow] at h0 h1
      have := @hw ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.mk_le_mk.2 zero_le_one)
      simp only [upperRow] at h0 h1
      rw [h0, h1]
      cases ε
      · simp at *
        omega
      · simp at *
        omega

/-- Every such label is the diagram of a weight with a sign. -/
theorem exists_orthDiagram_eq (hM : 2 ≤ M) (hn : 2 ≤ n) (hl : l.val + 1 = n) {μ : YoungDiagram}
    (hμ : μ ∈ insert (hookShape (M - 1) (2 * n - 2)) (orthogonalLabels (2 * n) M)) :
    ∃ (w : Fin n → ℕ) (hw : Antitone w) (ε : Bool), (ε = true → w l = 0) ∧
      w ⟨0, by omega⟩ + w ⟨1, by omega⟩ ≤ M ∧ orthDiagram w hw ε = μ := by
  rcases hμ with rfl | hμ
  · refine ⟨fun i => if i.val = 0 then M else 0, fun i j hij => ?_, true, fun _ => ?_, ?_,
      orthDiagram_eq_hookShape _ hn (by omega) rfl fun i hi => if_neg hi⟩
    · have : i.val ≤ j.val := hij
      simp only
      split_ifs <;> omega
    · simp only
      split_ifs <;> omega
    · simp
  · have hcol : μ.colLen 0 ≤ 2 * n := by
      have := hμ.1
      omega
    have h := (colLen_add_colLen_le_iff hcol).1 hμ.1
    have hup : ∀ i : Fin n, μ.rowLen n ≤ μ.rowLen (upperRow i) := fun i =>
      μ.rowLen_anti _ _ i.isLt.le
    have hlow : ∀ i : Fin n, μ.rowLen (lowerRow i) ≤ μ.rowLen n := fun i =>
      μ.rowLen_anti _ _ (by simp only [lowerRow]; omega)
    have hw : Antitone fun i : Fin n => μ.rowLen (upperRow i) - μ.rowLen (lowerRow i) :=
      fun i j hij => tsub_le_tsub (μ.rowLen_anti _ _ hij)
        (μ.rowLen_anti _ _ (by have : i.val ≤ j.val := hij; simp only [lowerRow]; omega))
    have hrow : orthRows (fun i => μ.rowLen (upperRow i) - μ.rowLen (lowerRow i))
        (decide (0 < μ.rowLen n)) = fun j : Fin (2 * n) => μ.rowLen j := funext fun j => by
      have he : (decide (0 < μ.rowLen n)).toNat = if 0 < μ.rowLen n then 1 else 0 := by
        split_ifs with h <;> simp [h]
      obtain ⟨i, rfl | rfl⟩ := exists_row j
      · rw [orthRows_upperRow, he]
        have := h i
        have := hup i
        have := hlow i
        grind
      · rw [orthRows_lowerRow, he]
        have := h i
        have := hup i
        have := hlow i
        grind
    refine ⟨_, hw, decide (0 < μ.rowLen n), fun h0 => ?_, ?_, ?_⟩
    · have h0 := of_decide_eq_true h0
      have hln : μ.rowLen (lowerRow l) = μ.rowLen n := by
        simp only [lowerRow]
        congr 1
        omega
      have := h l
      have := hup l
      omega
    · refine le_trans (add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)) hμ.2
    · simp only [orthDiagram, hrow]
      exact rowsDiagram_rowLen μ hcol

end TubaWenzl
