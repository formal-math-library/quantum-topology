/-
Computable relation words for the generators over rational points.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Criterion
import Canon.Lemmas.LinkHomotopy.Decide.Rigidity
import Canon.Lemmas.LinkHomotopy.Decide.Standard
import Canon.Lemmas.LinkHomotopy.Decide.WordConfig

/-!
# Relation words

The conjugate of a chord generator by an earlier one is a word in the row of the first.  Only
five positions of the indices occur, so five words over three or four points, renamed, give
this word over any number of rational points, computably in the indices.

## Main definitions and results

* `LinkHomotopy.InRow`, `LinkHomotopy.conjWord`, `LinkHomotopy.conjWord_spec`.
* `LinkHomotopy.exists_hom_of_conjWord`: the finite criterion for homomorphisms.
* `LinkHomotopy.exists_validWord`: every class is the value of a word.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres)

noncomputable section

namespace LinkHomotopy

variable {n d : ℕ}

/-- The word of the inverse. -/
def invWord (w : List Letter) : List Letter :=
  w.reverse.map fun l => (l.1, l.2.1, !l.2.2)

/-- All letters are in the row of `m`. -/
def InRow (m : ℕ) (w : List Letter) : Prop :=
  ∀ l ∈ w, l.1 = m ∧ l.2.1 < m

/-- The letters with their indices renamed along a list. -/
def renameWord (g : List ℕ) (w : List Letter) : List Letter :=
  w.map fun l => (g.getD l.1 0, g.getD l.2.1 0, l.2.2)

section Value

variable {G H : Type*} [Group G] [Group H] (f : Fin n → Fin n → G)

/-- The value of a word and then another. -/
theorem wordValue_append (v w : List Letter) :
    wordValue f (v ++ w) = wordValue f v * wordValue f w := by
  simp [wordValue]

/-- The value of the word of the inverse. -/
theorem wordValue_invWord (w : List Letter) : wordValue f (invWord w) = (wordValue f w)⁻¹ := by
  have h : ∀ l : Letter, letterValue f (l.1, l.2.1, !l.2.2) = (letterValue f l)⁻¹ := fun l => by
    cases hl : l.2.2 <;> simp [letterValue, hl]
  induction w with
  | nil => simp [wordValue, invWord]
  | cons a w ih =>
    have e : invWord (a :: w) = invWord w ++ [(a.1, a.2.1, !a.2.2)] := by simp [invWord]
    rw [e, wordValue_append, ih]
    simp [wordValue, h, mul_inv_rev]

/-- A homomorphism carries values to values. -/
theorem map_wordValue (φ : G →* H) (w : List Letter) :
    φ (wordValue f w) = wordValue (fun j k => φ (f j k)) w := by
  rw [wordValue, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
  simp only [comp_apply, letterValue, readAt]
  split_ifs <;> simp

/-- Families that agree on the letters give the same value. -/
theorem wordValue_congr {f' : Fin n → Fin n → G} {w : List Letter}
    (h : ∀ j k : Fin n, (∃ r, ((j : ℕ), (k : ℕ), r) ∈ w) → f j k = f' j k) :
    wordValue f w = wordValue f' w := by
  refine congrArg List.prod (List.map_congr_left fun l hl => ?_)
  simp only [letterValue, readAt]
  split_ifs with h1 h2 <;> first | rfl | rw [h _ _ ⟨l.2.2, hl⟩]

end Value

/-- The inverse word is valid. -/
theorem ValidWord.invWord {w : List Letter} (h : ValidWord n w) :
    ValidWord n (LinkHomotopy.invWord w) := by
  intro l hl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
  exact h a (List.mem_reverse.1 ha)

/-- A word in a row is valid. -/
theorem InRow.validWord {m : Fin n} {w : List Letter} (h : InRow m w) : ValidWord n w :=
  fun l hl => by
    obtain ⟨h1, h2⟩ := h l hl
    exact ⟨h1 ▸ h2, h1 ▸ m.2⟩

/-- A word in a row is the value of a word in the free group on the row. -/
theorem InRow.exists_free {m : Fin n} {v : List Letter} (h : InRow m v) :
    ∃ w ∈ Subgroup.closure (FreeGroup.of '' Iio m),
      ∀ {G : Type} [Group G] (f : Fin n → Fin n → G), FreeGroup.lift (f m) w = wordValue f v := by
  refine ⟨wordValue (fun _ i => FreeGroup.of i) v, ?_, fun f => ?_⟩
  · refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := h l hl
    have hk : l.2.1 < n := h2.trans m.2
    have hmem : FreeGroup.of (⟨l.2.1, hk⟩ : Fin n) ∈ Subgroup.closure (FreeGroup.of '' Iio m) :=
      Subgroup.subset_closure ⟨_, h2, rfl⟩
    simp only [letterValue, readAt, h1, m.2, hk, and_self, dif_pos]
    split_ifs
    exacts [inv_mem hmem, hmem]
  · rw [map_wordValue]
    refine wordValue_congr _ fun j k ⟨r, hr⟩ => ?_
    rw [FreeGroup.lift_apply_of, Fin.ext (h _ hr).1]

/-- The value of a word in the free group on a row is the value of a word in the row. -/
theorem exists_rowWord {G : Type*} [Group G] (f : Fin n → Fin n → G) {m : Fin n}
    {w : FreeGroup (Fin n)} (hw : w ∈ Subgroup.closure (FreeGroup.of '' Iio m)) :
    ∃ v, InRow m v ∧ wordValue f v = FreeGroup.lift (f m) w := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[((m : ℕ), (i : ℕ), false)], fun l hl => by
      rw [List.mem_singleton.1 hl]; exact ⟨rfl, hi⟩, by
      simp [wordValue, letterValue, readAt_apply]⟩
  | one => exact ⟨[], fun l hl => (List.not_mem_nil hl).elim, by simp [wordValue]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, eu⟩ := hx
    obtain ⟨v, hv, ev⟩ := hy
    exact ⟨u ++ v, fun l hl => (List.mem_append.1 hl).elim (hu l) (hv l), by
      rw [wordValue_append, eu, ev, map_mul]⟩
  | inv x _ hx =>
    obtain ⟨u, hu, eu⟩ := hx
    refine ⟨invWord u, fun l hl => ?_, by rw [wordValue_invWord, eu, map_inv]⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
    exact hu a (List.mem_reverse.1 ha)

/-- **Every class is the value of a word.** -/
theorem exists_validWord {p : Fin n ↪ openDisc} (hp : OnCircle p) (x : ConfigClass p) :
    ∃ w, ValidWord n w ∧ wordValue (gen p) w = x := by
  have hx : x ∈ Subgroup.closure (gens p) := closure_gens_eq_top hp ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, k, hkj, rfl⟩ := hx
    exact ⟨[((j : ℕ), (k : ℕ), false)], fun l hl => by
      rw [List.mem_singleton.1 hl]; exact ⟨hkj, j.2⟩, by
      simp [wordValue, letterValue, readAt_apply]⟩
  | one => exact ⟨[], fun l hl => (List.not_mem_nil hl).elim, by simp [wordValue]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, eu⟩ := hx
    obtain ⟨v, hv, ev⟩ := hy
    exact ⟨u ++ v, fun l hl => (List.mem_append.1 hl).elim (hu l) (hv l), by
      rw [wordValue_append, eu, ev]⟩
  | inv x _ hx =>
    obtain ⟨u, hu, eu⟩ := hx
    exact ⟨invWord u, hu.invWord, by rw [wordValue_invWord, eu]⟩

/-- Relation words over few rational points exist. -/
theorem exists_baseConjWord (d : ℕ) (j k m l : Fin d) : ∃ v, k < j → j < m → l < m → InRow m v ∧
    gen (stdPoints d) j k * gen (stdPoints d) m l * (gen (stdPoints d) j k)⁻¹ =
      wordValue (gen (stdPoints d)) v := by
  by_cases h : k < j ∧ j < m ∧ l < m
  · obtain ⟨w, hw, e, -⟩ := (hasRelations_gen (onCircle_stdPoints d)).conj j k m l h.1 h.2.1 h.2.2
    obtain ⟨v, hv, ev⟩ := exists_rowWord (gen (stdPoints d)) hw
    exact ⟨v, fun _ _ _ => ⟨hv, e.trans ev.symm⟩⟩
  · exact ⟨[], fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩

/-- A relation word over few rational points. -/
def baseConjWord (d : ℕ) (j k m l : Fin d) : List Letter :=
  (exists_baseConjWord d j k m l).choose

/-- The word in the row of `m` for the conjugate of the generator of `m, l` by that of `j, k`. -/
def conjWord (j k m l : ℕ) : List Letter :=
  if l < k then renameWord [l, k, j, m] (baseConjWord 4 2 1 3 0)
  else if l = k then renameWord [k, j, m] (baseConjWord 3 1 0 2 0)
  else if l < j then renameWord [k, l, j, m] (baseConjWord 4 2 0 3 1)
  else if l = j then renameWord [k, j, m] (baseConjWord 3 1 0 2 1)
  else renameWord [k, j, l, m] (baseConjWord 4 1 0 3 2)

/-- Points in the same order are carried to each other. -/
theorem carriesGen_stdPoints {e : Fin d ↪ Fin n} (he : StrictMono e) :
    CarriesGen (stdPoints d) (e.trans (stdPoints n)) := by
  let t : I → Fin d → ℝ := fun u a => (1 - (u : ℝ)) * (a : ℕ) + (u : ℝ) * (e a : ℕ)
  have ht : ∀ u, Injective (t u) := fun u => by
    refine StrictMono.injective fun a b hab => ?_
    have h1 : ((a : ℕ) : ℝ) < (b : ℕ) := by exact_mod_cast hab
    have h2 : ((e a : ℕ) : ℝ) < (e b : ℕ) := by exact_mod_cast he hab
    simp only [t]
    rcases u.2.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_lt_mul_of_pos_left h2 h,
        mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 u.2.2)]
  let P : I → Fin d ↪ openDisc := fun u =>
    ⟨fun a => ⟨ratPoint (t u a), ratPoint_mem _⟩, fun a b h =>
      ht u (ratPoint_injective (congrArg Subtype.val h :))⟩
  have h0 : P 0 = stdPoints d :=
    Embedding.ext fun a => Subtype.ext (show ratPoint (t 0 a) = ratPoint (a : ℕ) by simp [t])
  have h1 : P 1 = e.trans (stdPoints n) := Embedding.ext fun a =>
    Subtype.ext (show ratPoint (t 1 a) = ratPoint (e a : ℕ) by simp [t])
  rw [← h0, ← h1]
  exact carriesGen_of_path (fun _ _ => norm_ratPoint _) fun a =>
    continuous_ratPoint.comp (by simp only [t]; fun_prop)

/-- A relation word over few points, renamed in order, is one over many. -/
theorem renameWord_baseConjWord (g : Fin d → Fin n) (hg : StrictMono g) {a b c i : Fin d}
    (hb : b < a) (ha : a < c) (hi : i < c) :
    InRow (g c) (renameWord (List.ofFn fun x => (g x : ℕ)) (baseConjWord d a b c i)) ∧
      gen (stdPoints n) (g a) (g b) * gen (stdPoints n) (g c) (g i) *
          (gen (stdPoints n) (g a) (g b))⁻¹ =
        wordValue (gen (stdPoints n))
          (renameWord (List.ofFn fun x => (g x : ℕ)) (baseConjWord d a b c i)) := by
  obtain ⟨hrow, hval⟩ := (exists_baseConjWord d a b c i).choose_spec hb ha hi
  have hget : ∀ x : Fin d, (List.ofFn fun x => (g x : ℕ)).getD (x : ℕ) 0 = g x := fun x => by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  constructor
  · intro l hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.1 hl
    obtain ⟨h1, h2⟩ := hrow l₀ hl₀
    refine ⟨by rw [h1, hget], ?_⟩
    show _ < (g c : ℕ)
    rw [show l₀.2.1 = ((⟨l₀.2.1, h2.trans c.2⟩ : Fin d) : ℕ) from rfl, hget]
    exact hg h2
  obtain ⟨s, hs⟩ := exists_embedHom (onCircle_stdPoints n) ⟨g, hg.injective⟩ hg
  obtain ⟨h, hh⟩ := carriesGen_stdPoints (e := ⟨g, hg.injective⟩) hg
  set φ := s.comp h
  have hφ : ∀ x y, x ≠ y → φ (gen (stdPoints d) x y) = gen (stdPoints n) (g x) (g y) :=
    fun x y hxy => by
      show s (h _) = _
      rw [hh x y hxy, hs x y hxy]
      rfl
  have := congrArg φ hval
  rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, hφ a b hb.ne', hφ c i hi.ne',
    map_wordValue] at this
  refine this.trans ?_
  rw [wordValue, wordValue, renameWord, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun l hl => ?_)
  obtain ⟨h1, h2⟩ := hrow l hl
  have e1 : l.1 = ((⟨l.1, h1 ▸ c.2⟩ : Fin d) : ℕ) := rfl
  have e2 : l.2.1 = ((⟨l.2.1, h2.trans c.2⟩ : Fin d) : ℕ) := rfl
  simp only [letterValue, comp_apply]
  rw [e1, e2, hget, hget, readAt_apply, readAt_apply,
    hφ _ _ (Fin.ne_of_val_ne (by simpa [h1] using h2.ne'))]

/-- **The relation words.** -/
theorem conjWord_spec {j k m l : Fin n} (hk : k < j) (hj : j < m) (hl : l < m) :
    InRow m (conjWord j k m l) ∧
      gen (stdPoints n) j k * gen (stdPoints n) m l * (gen (stdPoints n) j k)⁻¹ =
        wordValue (gen (stdPoints n)) (conjWord j k m l) := by
  unfold conjWord
  split_ifs with c1 c2 c3 c4
  · simpa using renameWord_baseConjWord ![l, k, j, m] (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp <;> omega) (a := 2) (b := 1) (c := 3) (i := 0)
      (by decide) (by decide) (by decide)
  · obtain rfl := Fin.ext c2
    simpa using renameWord_baseConjWord ![l, j, m] (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp <;> omega) (a := 1) (b := 0) (c := 2) (i := 0)
      (by decide) (by decide) (by decide)
  · simpa using renameWord_baseConjWord ![k, l, j, m] (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp <;> omega) (a := 2) (b := 0) (c := 3) (i := 1)
      (by decide) (by decide) (by decide)
  · obtain rfl := Fin.ext c4
    simpa using renameWord_baseConjWord ![k, l, m] (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp <;> omega) (a := 1) (b := 0) (c := 2) (i := 1)
      (by decide) (by decide) (by decide)
  · simpa using renameWord_baseConjWord ![k, j, l, m] (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp <;> omega) (a := 1) (b := 0) (c := 3) (i := 2)
      (by decide) (by decide) (by decide)

/-- **The finite criterion.**  A family whose rows commute with their conjugates and that
satisfies the relation words extends to a homomorphism. -/
theorem exists_hom_of_conjWord {Q : Type} [Group Q] {f : Fin n → Fin n → Q}
    (hcomm : ∀ m i, i < m → ∀ g ∈ Subgroup.closure (f m '' Iio m),
      Commute (f m i) (g * f m i * g⁻¹))
    (hconj : ∀ j k m l : Fin n, k < j → j < m → l < m →
      f j k * f m l * (f j k)⁻¹ = wordValue f (conjWord j k m l)) :
    ∃ φ : ConfigClass (stdPoints n) →* Q, ∀ j k, k < j → φ (gen (stdPoints n) j k) = f j k := by
  refine HasRelations.exists_hom (onCircle_stdPoints n) ⟨hcomm, fun j k m l hk hj hl => ?_⟩
  obtain ⟨hrow, e⟩ := conjWord_spec hk hj hl
  obtain ⟨w, hw, hlift⟩ := hrow.exists_free
  exact ⟨w, hw, by rw [hlift, e], by rw [hlift, hconj j k m l hk hj hl]⟩

end LinkHomotopy

end
