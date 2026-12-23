/-
The list of slices of a picture of seams.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.LevelColours
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Places
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Split
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.StringMarks

/-!
# The list of slices of a picture of seams

A picture of seams is a planar tangle: its crossings are discs with four marked points, its dots are
discs without marked points.  The strands of the tangle go up from the discs, so a crossing becomes
a turned disc with two maxima.  The colourings of the tangle are those of the levels of the picture.

## Main definitions

* `FoamCat.SpaceFoam.block`, `FoamCat.SpaceFoam.slices`: the slices of a layer and of a picture.

## Main results

* `FoamCat.SpaceFoam.runs_slices`: the slices fit on each other.
* `FoamCat.SpaceFoam.isLevelColouring`, `FoamCat.SpaceFoam.IsLevelColouring.exists_isFullColouring`:
  the colourings.
* `FoamCat.SpaceFoam.exists_level`: every strand is seen in a level of the picture.
-/

open ShadedPlanar FurtherNotions.PlanarIsotopy

noncomputable section

namespace FoamCat.SpaceFoam

variable {ι : Type} {X : ι → Colour} {E : List (Layer × ι × ℕ)} {x y : List ℕ}

/-- The slices of a layer with a name and a number.  A crossing of two strands is the disc `i`
between them, turned so that its marked point `r` is the first one; this one is joined to the strand
on the left, and the last one to the strand on the right. -/
def block : Layer × ι × ℕ → List (Slice ι)
  | ((u, .cup _, _), _, _) => [.min u.length]
  | ((u, .cap _, _), _, _) => [.max u.length]
  | ((u, .cross _ _, _), i, r) =>
    sh (u.length + 1) (turned r i) ++ [.max u.length, .max (u.length + 2)]
  | ((u, .dot _ _ _, _), i, _) => [.disc u.length i]

/-- The slices of a picture. -/
def slices (E : List (Layer × ι × ℕ)) : List (Slice ι) := E.flatMap block

/-- The number of slices below the layer number `k` of a picture. -/
def start (E : List (Layer × ι × ℕ)) (k : ℕ) : ℕ := (slices (E.take k)).length

/-- The disc of a layer. -/
def discOf : Layer × ι × ℕ → Option ι
  | ((_, .cross _ _, _), i, _) => some i
  | ((_, .dot _ _ _, _), i, _) => some i
  | _ => none

/-- The discs have the right numbers of marked points. -/
def IsNamed (X : ι → Colour) : Layer × ι × ℕ → Prop
  | ((_, .cross _ _, _), i, r) => (X i).2 = 2 ∧ r < 4
  | ((_, .dot _ _ _, _), i, _) => (X i).2 = 0
  | _ => True

theorem discs_block (l : Layer × ι × ℕ) : discs (block l) = (discOf l).toList := by
  obtain ⟨⟨u, g, v⟩, i, r⟩ := l
  cases g <;> simp [block, discOf, discs_append, discs_cons, Slice.name?] <;> rfl

/-- The discs of a picture. -/
theorem discs_slices (E : List (Layer × ι × ℕ)) : discs (slices E) = E.filterMap discOf := by
  induction E with
  | nil => rfl
  | cons l E ih =>
    rw [slices, List.flatMap_cons, discs_append, discs_block, List.filterMap_cons]
    rw [slices] at ih
    cases discOf l <;> simp [ih]

theorem runs_block {l : Layer × ι × ℕ} (hl : IsNamed X l) :
    Runs X (l.1.1 ++ l.1.2.1.dom ++ l.1.2.2).length (block l)
      (l.1.1 ++ l.1.2.1.cod ++ l.1.2.2).length := by
  obtain ⟨⟨u, g, v⟩, i, r⟩ := l
  cases g with
  | cup k => simp [block, Runs, Slice.pos, Slice.inp, Slice.out, Node.dom, Node.cod]; omega
  | cap k => simp [block, Runs, Slice.pos, Slice.inp, Slice.out, Node.dom, Node.cod]; omega
  | cross k l =>
    have hi : (X i).2 = 2 := hl.1
    refine ((runs_turned r i).insert (p := u.length + 1) ?_).append ?_
    · simp [Node.dom]
    · simp [Runs, Slice.pos, Slice.inp, Slice.out, Node.dom, Node.cod, hi]; omega
  | dot b a j =>
    have hi : (X i).2 = 0 := hl
    simp [block, Runs, Slice.pos, Slice.inp, Slice.out, Node.dom, Node.cod, hi]

/-- The slices of a picture fit on each other. -/
theorem runs_slices (hE : ∀ l ∈ E, IsNamed X l) (h : IsPath x (E.map Prod.fst) y) :
    Runs X x.length (slices E) y.length := by
  induction E generalizing x with
  | nil => exact congrArg List.length h
  | cons l E ih =>
    obtain ⟨rfl, h⟩ := h
    exact (runs_block (hE l List.mem_cons_self)).append
      (ih (fun l hl => hE l (List.mem_cons_of_mem _ hl)) h)

/-- The colours below and above a crossing. -/
theorem col_cross {ε : ℕ} (hε : ε ≤ 1) {K : Type} {d : ι → ℕ → K} {i : ι} {r p : ℕ}
    (hi : (X i).2 = 2) (hr : r < 4) {c c' : ℕ → K} :
    Col ε X d (sh (p + 1) (turned r i) ++ [.max p, .max (p + 2)]) c c' ↔
      (∀ t, t + ε ≤ p → c' t = c t) ∧ (∀ t, p + 2 ≤ t → c' t = c t) ∧
        d i (r % 4) = c (p + 1 - ε) ∧ d i ((r + 1) % 4) = c' p ∧ d i ((r + 2) % 4) = c' (p + 1) ∧
          d i ((r + 3) % 4) = c (p + 2 - ε) := by
  simp only [col_append, Col, col_turned (X := X) hε (i := i) (m := r) (by omega), hi, SliceCol,
    Slice.pos, Slice.inp, Slice.out, FurtherNotions.PlanarIsotopy.inner, exists_eq_right, Nat.add_zero]
  constructor
  · rintro ⟨c₁, ⟨h₁, h₂, h₃⟩, c₂, ⟨h₄, h₅, h₆⟩, h₇, h₈, h₉⟩
    refine ⟨fun t ht => (h₇ t (by omega)).trans ((h₄ t ht).trans (h₁ t (by omega))), fun t ht =>
      (h₈ t ht).trans ((h₅ (t + 2) (by omega)).trans (h₂ t (by omega))), ?_,
      (h₃ 1 (by omega)).symm.trans ((h₇ p (by omega)).trans (h₅ p le_rfl)).symm,
      (h₃ 2 (by omega)).symm.trans ((h₇ (p + 1) (by omega)).trans (h₅ (p + 1) (by omega))).symm, ?_⟩
    · refine (h₃ 0 (by omega)).symm.trans ?_
      obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
      · exact h₁ (p + 1) le_rfl
      · exact h₆.symm.trans (h₁ p le_rfl)
    · refine (h₃ 3 (by omega)).symm.trans ((h₅ (p + 2) (by omega)).symm.trans (h₉.trans ?_))
      obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
      · exact (h₅ (p + 4) (by omega)).trans (h₂ (p + 2) (by omega))
      · exact (h₅ (p + 3) (by omega)).trans (h₂ (p + 1) le_rfl)
  · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
    obtain ⟨c₁, g₁, g₂, g₃⟩ : ∃ c₁ : ℕ → K, (∀ t, t + ε ≤ p + 1 → c₁ t = c t) ∧
        (∀ t, p + 1 ≤ t → c₁ (t + 2 * 2) = c t) ∧
        ∀ k, k + ε ≤ 2 * 2 → c₁ (p + 1 + k) = d i ((r + k) % (2 * 2)) := by
      refine ⟨fun t => if t < p + 1 then c t else if t < p + 5 then
        d i ((r + (t - (p + 1))) % 4) else c (t - 4),
          fun t ht => ?_, fun t ht => ?_, fun k hk => ?_⟩
      · obtain h | h := Nat.lt_or_ge t (p + 1)
        · exact if_pos h
        · obtain ⟨rfl, rfl⟩ : t = p + 1 ∧ ε = 0 := by omega
          simpa using h₃
      · simp only
        rw [if_neg (by omega), if_neg (by omega)]
        rfl
      · simp only
        rw [if_neg (by omega)]
        obtain h | h := Nat.lt_or_ge k 4
        · rw [if_pos (by omega), Nat.add_sub_cancel_left]
        · obtain ⟨rfl, rfl⟩ : k = 4 ∧ ε = 0 := by omega
          simpa using h₃.symm
    refine ⟨c₁, ⟨g₁, g₂, g₃⟩, fun t => if t < p then c t else c₁ (t + 2), ⟨fun t ht => ?_,
      fun t ht => if_neg (by omega), ?_⟩, fun t ht => ?_, fun t ht => ?_, ?_⟩
    · obtain h | h := Nat.lt_or_ge t p
      · exact (if_pos h).trans (g₁ t (by omega)).symm
      · obtain ⟨rfl, rfl⟩ : t = p ∧ ε = 0 := by omega
        exact (if_neg (lt_irrefl _)).trans ((g₃ 1 (by omega)).trans (h₄.trans ((h₁ t le_rfl).trans
          (g₁ t (by omega)).symm)))
    · obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
      · exact (g₁ p (by omega)).trans ((h₁ p le_rfl).symm.trans (h₄.symm.trans
          (g₃ 1 (by omega)).symm))
      · exact (g₁ p (by omega)).trans (h₃.symm.trans (g₃ 0 (by omega)).symm)
    · simp only
      split_ifs with h
      · exact h₁ t (by omega)
      · obtain rfl | rfl | ⟨rfl, rfl⟩ : t = p ∨ t = p + 1 ∨ t = p + 2 ∧ ε = 0 := by omega
        · exact h₄.symm.trans (g₃ 1 (by omega)).symm
        · exact h₅.symm.trans (g₃ 2 (by omega)).symm
        · exact (h₂ _ le_rfl).trans (h₆.symm.trans (g₃ 3 (by omega)).symm)
    · exact (h₂ t ht).trans ((g₂ t (by omega)).symm.trans (if_neg (by omega)).symm)
    · simp only
      rw [if_neg (by omega), if_neg (by omega)]
      refine (g₃ 3 (by omega)).trans (h₆.trans ?_)
      obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
      · exact (g₂ (p + 2) (by omega)).symm
      · exact (g₂ (p + 1) (by omega)).symm

/-- The colours below and above a layer. -/
theorem col_block_iff {K : Type} {d e : ι → ℕ → K} {u v : List ℕ} {g : Node} {i : ι} {r : ℕ}
    (hl : IsNamed X ((u, g, v), i, r)) {c c' : ℕ → Prop → K} :
    Col 0 X d (block ((u, g, v), i, r)) (c · False) (c' · False) ∧
        Col 1 X e (block ((u, g, v), i, r)) (c · True) (c' · True) ↔
      (∀ t ≤ u.length, c' t False = c t False) ∧ (∀ t < u.length, c' t True = c t True) ∧
        (∀ t, u.length ≤ t → ∀ s, c' (t + g.cod.length) s = c (t + g.dom.length) s) ∧
          NodeRule (d i) (e i) r g (fun t => c (u.length + t)) fun t => c' (u.length + t) := by
  have hs {a b : Prop → K} : (∀ s, a s = b s) ↔ a False = b False ∧ a True = b True :=
    ⟨fun h => ⟨h _, h _⟩, fun h s => by by_cases hs : s <;> simp [hs, h]⟩
  cases g with
  | cup k =>
    simp only [block, col_singleton, SliceCol, hs]
    exact ⟨fun ⟨⟨h₁, h₂, _⟩, h₃, h₄, h₅⟩ => ⟨h₁, h₃, fun t ht => ⟨h₂ t ht, h₄ t ht⟩, h₅⟩,
      fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨h₁, fun t ht => (h₃ t ht).1,
        (h₁ _ le_rfl).trans (h₃ _ le_rfl).1.symm⟩, h₂, fun t ht => (h₃ t ht).2, h₄⟩⟩
  | cap k =>
    simp only [block, col_singleton, SliceCol, hs]
    exact ⟨fun ⟨⟨h₁, h₂, _⟩, h₃, h₄, h₅⟩ => ⟨h₁, h₃, fun t ht => ⟨h₂ t ht, h₄ t ht⟩, h₅⟩,
      fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨h₁, fun t ht => (h₃ t ht).1,
        (h₁ _ le_rfl).symm.trans (h₃ _ le_rfl).1⟩, h₂, fun t ht => (h₃ t ht).2, h₄⟩⟩
  | cross k l =>
    simp only [block, col_cross zero_le_one hl.1 hl.2, col_cross le_rfl hl.1 hl.2, hs]
    constructor
    · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h₇, h₈, h₉⟩
      exact ⟨h₁, h₇, fun t ht => ⟨h₂ _ (Nat.add_le_add_right ht 2),
        h₈ _ (Nat.add_le_add_right ht 2)⟩,
        ⟨h₃, h₄.trans (h₁ _ le_rfl), h₅, h₆⟩, h₉⟩
    · rintro ⟨h₁, h₂, h₃, ⟨h₄, h₅, h₆, h₇⟩, h₈⟩
      refine ⟨⟨h₁, fun t ht => ?_, h₄, h₅.trans (h₁ _ le_rfl).symm, h₆, h₇⟩, h₂, fun t ht => ?_, h₈⟩
      all_goals obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left _ _).trans ht)
      · exact (h₃ t (by omega)).1
      · exact (h₃ t (by omega)).2
  | dot b a j =>
    have hi : 2 * (X i).2 = 0 := by rw [show (X i).2 = 0 from hl]
    simp only [block, col_singleton, SliceCol, Slice.out, FurtherNotions.PlanarIsotopy.inner, hi, hs]
    exact ⟨fun ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, _⟩ => ⟨h₁, h₄, fun t ht => ⟨h₂ t ht, h₅ t ht⟩,
        (h₃ 0 le_rfl).symm.trans (h₁ _ le_rfl)⟩,
      fun ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨h₁, fun t ht => (h₃ t ht).1, fun k hk => by
        obtain rfl := Nat.le_zero.1 hk
        exact (h₁ _ le_rfl).trans h₄.symm⟩, h₂, fun t ht => (h₃ t ht).2, fun k hk => by omega⟩⟩

theorem slices_eq {k : ℕ} (hk : k < E.length) :
    slices E = slices (E.take k) ++ block E[k] ++ slices (E.drop (k + 1)) := by
  have h : E = E.take k ++ E[k] :: E.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  refine (congrArg slices h).trans ?_
  simp only [slices, List.flatMap_append, List.flatMap_cons, List.append_assoc]

theorem start_succ {k : ℕ} (hk : k < E.length) :
    start E (k + 1) = start E k + (block E[k]).length := by
  rw [start, List.take_succ_eq_append_getElem hk, start, slices, List.flatMap_append,
    List.length_append, List.flatMap_singleton]
  rfl

/-- The rows below and above a part of a list of slices. -/
theorem col_of_isFullColouring {K : Type} {d e : ι → ℕ → K} {F : ℕ → ℕ → Prop → K}
    {A s B : List (Slice ι)} (hF : IsFullColouring X (A ++ s ++ B) d e F) :
    Col 0 X d s (F A.length · False) (F (A.length + s.length) · False) ∧
      Col 1 X e s (F A.length · True) (F (A.length + s.length) · True) := by
  have hs {k : ℕ} (hk : k < s.length) : ∃ h, (A ++ s ++ B)[A.length + k]'h = s[k] :=
    ⟨by simp; omega, by simp [hk]⟩
  refine ⟨col_iff_exists.2 ⟨fun k t => F (A.length + k) t False, rfl, rfl, fun k hk => ?_⟩,
    col_iff_exists.2 ⟨fun k t => F (A.length + k) t True, rfl, rfl, fun k hk => ?_⟩⟩
  · obtain ⟨h, h'⟩ := hs hk
    exact gapRule_iff.1 (h' ▸ hF.gap _ h)
  · obtain ⟨h, h'⟩ := hs hk
    exact strandRule_iff.1 (h' ▸ hF.strand _ h)

/-- A colouring of the slices gives a colouring of the levels. -/
theorem isLevelColouring {K : Type} {d e : ι → ℕ → K} {F : ℕ → ℕ → Prop → K}
    (hE : ∀ l ∈ E, IsNamed X l) (hF : IsFullColouring X (slices E) d e F) :
    IsLevelColouring E d e fun k => F (start E k) := by
  have key k (hk : k < E.length) := (col_block_iff (hE _ (List.getElem_mem hk))).1
    (start_succ hk ▸ col_of_isFullColouring (slices_eq hk ▸ hF))
  exact ⟨fun k hk => (key k hk).1, fun k hk => (key k hk).2.1, fun k hk => (key k hk).2.2.1,
    fun k hk => (key k hk).2.2.2⟩

/-- The rows of the slices of a picture, when those between the layers are given. -/
theorem exists_rows {ε : ℕ} {K : Type} {d : ι → ℕ → K} {c : ℕ → ℕ → K}
    (h : ∀ k (hk : k < E.length), Col ε X d (block E[k]) (c k) (c (k + 1))) :
    ∃ F : ℕ → ℕ → K, (∀ j (hj : j < (slices E).length),
      SliceCol ε X d (slices E)[j] (F j) (F (j + 1))) ∧ ∀ k ≤ E.length, F (start E k) = c k := by
  induction E generalizing c with
  | nil => exact ⟨c, fun j hj => absurd hj (Nat.not_lt_zero j), fun k hk => by
      obtain rfl := Nat.le_zero.1 hk
      rfl⟩
  | cons l E ih =>
    obtain ⟨G, g₀, g₁, hG⟩ := col_iff_exists.1 (h 0 (Nat.zero_lt_succ _))
    obtain ⟨F, hF, hc⟩ := ih (c := fun k => c (k + 1)) fun k hk => h (k + 1) (Nat.succ_lt_succ hk)
    let H j := if j ≤ (block l).length then G j else F (j - (block l).length)
    have h₁ {j : ℕ} (hj : j ≤ (block l).length) : H j = G j := if_pos hj
    have h₂ (j : ℕ) : H ((block l).length + j) = F j := by
      cases j with
      | zero => exact (if_pos le_rfl).trans (g₁.trans (hc 0 (Nat.zero_le _)).symm)
      | succ j => exact (if_neg (by omega)).trans (congrArg F (Nat.add_sub_cancel_left _ _))
    refine ⟨H, fun j hj => ?_, fun k hk => ?_⟩
    · obtain h | h := Nat.lt_or_ge j (block l).length
      · rw [h₁ h.le, h₁ h]
        simpa [slices, h] using hG j h
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [h₂, Nat.add_assoc, h₂]
        have hj' : j < (slices E).length := by simpa [slices] using hj
        simpa [slices] using hF j hj'
    · cases k with
      | zero => exact (h₁ (Nat.zero_le _)).trans g₀
      | succ k =>
        have h₃ : start (l :: E) (k + 1) = (block l).length + start E k := by
          simp only [start, slices, List.take_succ_cons, List.flatMap_cons, List.length_append]
        exact h₃ ▸ (h₂ _).trans (hc k (Nat.le_of_succ_le_succ hk))

/-- Every colouring of the levels is given by a colouring of the slices. -/
theorem IsLevelColouring.exists_isFullColouring {K : Type} {d e : ι → ℕ → K}
    {Φ : ℕ → ℕ → Prop → K} (hE : ∀ l ∈ E, IsNamed X l) (hΦ : IsLevelColouring E d e Φ) :
    ∃ F, IsFullColouring X (slices E) d e F ∧ ∀ k ≤ E.length, F (start E k) = Φ k := by
  have key k (hk : k < E.length) := (col_block_iff (hE _ (List.getElem_mem hk))).2
    ⟨hΦ.gap k hk, hΦ.strand k hk, hΦ.right k hk, hΦ.node k hk⟩
  obtain ⟨G, h₁, h₂⟩ := exists_rows fun k hk => (key k hk).1
  obtain ⟨H, h₃, h₄⟩ := exists_rows fun k hk => (key k hk).2
  classical
  refine ⟨fun k t s => if s then H k t else G k t, ⟨fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ?_⟩
  · simpa using gapRule_iff.2 (h₁ k hk)
  · simpa using strandRule_iff.2 (h₃ k hk)
  · funext t s
    by_cases hs : s
    · simp [hs, h₄ k hk]
    · simp [hs, h₂ k hk]

/-! ### Strands on one string -/

/-- The places `q` and `q'` of a list of slices have the same colours and sides in every
colouring. -/
def IsSame (X : ι → Colour) (w : List (Slice ι)) (q q' : ℕ × ℕ) : Prop :=
  ∀ ⦃K : Type⦄ ⦃d e : ι → ℕ → K⦄ ⦃F : ℕ → ℕ → Prop → K⦄, IsFullColouring X w d e F →
    view F q = view F q'

namespace IsSame

variable {w A B : List (Slice ι)} {g : Slice ι} {q q' q'' : ℕ × ℕ} {p r t k : ℕ} {i : ι}

theorem refl (q : ℕ × ℕ) : IsSame X w q q := fun _ _ _ _ _ => rfl

theorem symm (h : IsSame X w q q') : IsSame X w q' q := fun _ _ _ _ hF => (h hF).symm

theorem trans (h : IsSame X w q q') (h' : IsSame X w q' q'') : IsSame X w q q'' := fun _ _ _ _ hF =>
  (h hF).trans (h' hF)

/-- A strand on the left of a slice. -/
theorem left (hk : w[k]? = some g) (ht : t < g.pos) :
    IsSame X w (k, t) (k + 1, t) := fun _ _ _ _ hF => by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  have h₁ := (hF.gap k h).1
  have h₂ := (hF.strand k h).1
  simp only [view, h₁ t ht.le, h₁ (t + 1) ht, h₂ t ht]

/-- A strand on the right of a slice. -/
theorem right (hk : w[k]? = some g) (ht : g.pos ≤ t) :
    IsSame X w (k, t + g.inp) (k + 1, t + g.out X) := fun _ _ _ _ hF => by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  have h₁ := (hF.gap k h).2.1
  have h₂ := (hF.strand k h).2.1
  simp only [view, Nat.add_right_comm t _ 1, h₁ t ht, h₁ (t + 1) (ht.trans t.le_succ), h₂ t ht]

/-- The strands at a minimum. -/
theorem min (hk : w[k]? = some (.min p)) :
    IsSame X w (k + 1, p) (k + 1, p + 1) := fun _ _ _ _ hF => by
  obtain ⟨hk, hp⟩ := List.getElem?_eq_some_iff.1 hk
  have h₁ := hF.gap k hk
  have h₂ := hF.strand k hk
  rw [hp] at h₁ h₂
  have h₃ := (h₁.2.1 p le_rfl).trans (h₁.1 p le_rfl).symm
  exact Prod.ext h₂.2.2 ((Set.pair_comm _ _).trans (congrArg (insert _ {·}) h₃.symm))

/-- The strands at a maximum. -/
theorem max (hk : w[k]? = some (.max p)) : IsSame X w (k, p) (k, p + 1) := fun _ _ _ _ hF => by
  obtain ⟨hk, hp⟩ := List.getElem?_eq_some_iff.1 hk
  have h₁ := hF.gap k hk
  have h₂ := hF.strand k hk
  rw [hp] at h₁ h₂
  have h₃ := (h₁.1 p le_rfl).symm.trans (h₁.2.1 p le_rfl)
  exact Prod.ext h₂.2.2 ((Set.pair_comm _ _).trans (congrArg (insert _ {·}) h₃))

/-- A strand on the left of a turned disc. -/
theorem turned_left (hr : r ≤ 2 * (X i).2) (ht : t < p) :
    IsSame X (A ++ sh p (turned r i) ++ B) (A.length, t)
      (A.length + (sh p (turned r i)).length, t) := fun _ _ _ _ hF => by
  obtain ⟨h₁, h₂⟩ := col_of_isFullColouring hF
  have h₃ := ((col_turned zero_le_one hr).1 h₁).1
  have h₄ := ((col_turned le_rfl hr).1 h₂).1
  simp only [view]
  rw [h₃ t ht.le, h₃ (t + 1) ht, h₄ t ht]

/-- A strand on the right of a turned disc. -/
theorem turned_right (hr : r ≤ 2 * (X i).2) (ht : p ≤ t) :
    IsSame X (A ++ sh p (turned r i) ++ B) (A.length, t)
      (A.length + (sh p (turned r i)).length, t + 2 * (X i).2) := fun _ _ _ _ hF => by
  obtain ⟨h₁, h₂⟩ := col_of_isFullColouring hF
  have h₃ := ((col_turned zero_le_one hr).1 h₁).2.1
  have h₄ := ((col_turned le_rfl hr).1 h₂).2.1
  simp only [view]
  rw [Nat.add_right_comm, h₃ t ht, h₃ (t + 1) (ht.trans t.le_succ), h₄ t ht]

/-- Every strand next to a turned disc is seen above it. -/
theorem exists_turned (hr : r ≤ 2 * (X i).2) {j : ℕ}
    (hj : j ≤ (sh p (turned r i)).length) (t : ℕ) :
    ∃ t', IsSame X (A ++ sh p (turned r i) ++ B) (A.length + j, t)
      (A.length + (sh p (turned r i)).length, t') := by
  induction r generalizing A B p j t with
  | zero =>
    have h : sh p (turned 0 i) = [.disc p i] := by simp [sh_turned, mins, maxes]
    rw [h] at hj ⊢
    obtain rfl | rfl : j = 0 ∨ j = 1 := by simp at hj; omega
    · have hk : (A ++ [Slice.disc p i] ++ B)[A.length]? = some (.disc p i) := by simp
      obtain h | h := Nat.lt_or_ge t p
      · exact ⟨t, left hk h⟩
      · exact ⟨_, right hk h⟩
    · exact ⟨t, refl _⟩
  | succ r ih =>
    have h : sh p (turned (r + 1) i) = .min p :: (sh (p + 1) (turned r i) ++ [.max p]) := by
      rw [sh_turned, sh_turned, mins_succ', Nat.add_comm r 1, maxes_add, maxes_one]
      simp [Nat.add_assoc]
    have ih {j : ℕ} := ih (A := A ++ [.min p]) (B := .max p :: B) (p := p + 1) (j := j) (by omega)
    have h₁ := turned_left (X := X) (A := A ++ [.min p]) (B := .max p :: B) (p := p + 1) (r := r)
      (i := i) (by omega) p.lt_succ_self
    have h₂ := turned_right (X := X) (A := A ++ [.min p]) (B := .max p :: B) (p := p + 1) (r := r)
      (i := i) (by omega) le_rfl
    rw [h] at hj ⊢
    generalize sh (p + 1) (turned r i) = s at *
    have hw : A ++ Slice.min p :: (s ++ [.max p]) ++ B =
        A ++ [.min p] ++ s ++ .max p :: B := by simp
    have h₃ : (A ++ [.min p] ++ s ++ .max p :: B)[A.length]? = some (Slice.min p) := by simp
    have h₄ : (A ++ [.min p] ++ s ++ .max p :: B)[(A ++ [Slice.min p]).length + s.length]? =
        some (.max p) := by
      rw [← List.length_append, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have h₅ : A.length + (Slice.min p :: (s ++ [Slice.max p])).length =
        (A ++ [Slice.min p]).length + s.length + 1 := by simp; omega
    rw [hw, h₅]
    generalize A ++ [.min p] ++ s ++ .max p :: B = w at *
    have h₆ : (A ++ [Slice.min p]).length = A.length + 1 := by simp
    rw [h₆] at h₁ h₂ h₄ ⊢
    simp only [h₆] at ih
    have top (t : ℕ) : ∃ t', IsSame X w (A.length + 1 + s.length, t)
        (A.length + 1 + s.length + 1, t') := by
      have h₇ : IsSame X w (A.length + 1 + s.length, p + 1 + 2 * (X i).2)
          (A.length + 1 + s.length + 1, p + 2 * (X i).2 - 1) := by
        convert right (X := X) (t := p + 2 * (X i).2 - 1) h₄ (by simp [Slice.pos]; omega) using 2
        · simp [Slice.inp]
          omega
        · rfl
      have h₈ := (h₁.symm.trans ((min h₃).trans h₂)).trans h₇
      obtain h | rfl | rfl | h : t < p ∨ t = p ∨ t = p + 1 ∨ p + 2 ≤ t := by omega
      · exact ⟨t, left h₄ h⟩
      · exact ⟨_, h₈⟩
      · exact ⟨_, (max h₄).symm.trans h₈⟩
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left _ _).trans h)
        exact ⟨_, right h₄ (by simp [Slice.pos]; omega)⟩
    have mid {j : ℕ} (hj : j ≤ s.length) (t : ℕ) : ∃ t', IsSame X w (A.length + 1 + j, t)
        (A.length + 1 + s.length + 1, t') := by
      obtain ⟨t₁, h⟩ := ih hj t
      obtain ⟨t₂, h'⟩ := top t₁
      exact ⟨t₂, h.trans h'⟩
    obtain rfl | ⟨j, rfl⟩ : j = 0 ∨ ∃ i, j = i + 1 := by cases j <;> simp
    · obtain h | h := Nat.lt_or_ge t p
      · exact (mid (Nat.zero_le _) t).imp fun _ => (left h₃ h).trans
      · exact (mid (Nat.zero_le _) (t + 2)).imp fun _ => (right h₃ h).trans
    · rw [Nat.add_comm j, ← Nat.add_assoc]
      obtain h | rfl : j ≤ s.length ∨ j = s.length + 1 := by simp at hj; omega
      · exact mid h t
      · exact ⟨t, refl _⟩

/-- Every strand next to a layer is seen below or above it. -/
theorem exists_block {l : Layer × ι × ℕ} (hl : IsNamed X l) {j : ℕ} (hj : j ≤ (block l).length)
    (t : ℕ) : ∃ t', IsSame X (A ++ block l ++ B) (A.length + j, t) (A.length, t') ∨
      IsSame X (A ++ block l ++ B) (A.length + j, t) (A.length + (block l).length, t') := by
  have one (h : (block l).length = 1) : ∃ t',
      IsSame X (A ++ block l ++ B) (A.length + j, t) (A.length, t') ∨
      IsSame X (A ++ block l ++ B) (A.length + j, t) (A.length + (block l).length, t') := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · exact ⟨t, .inl (refl _)⟩
    · exact ⟨t, .inr (h ▸ refl _)⟩
  obtain ⟨⟨u, g, v⟩, i, r⟩ := l
  cases g with
  | cup k => exact one rfl
  | cap k => exact one rfl
  | dot b a k => exact one rfl
  | cross k l =>
    clear one
    obtain ⟨hi, hr⟩ : (X i).2 = 2 ∧ r < 4 := hl
    simp only [block] at hj ⊢
    generalize u.length = p at *
    have h₁ {t : ℕ} := turned_left (X := X) (A := A) (B := .max p :: .max (p + 2) :: B)
      (p := p + 1) (r := r) (i := i) (t := t) (by omega)
    have h₂ {t : ℕ} := turned_right (X := X) (A := A) (B := .max p :: .max (p + 2) :: B)
      (p := p + 1) (r := r) (i := i) (t := t) (by omega)
    have h₃ {j : ℕ} := exists_turned (X := X) (A := A) (B := .max p :: .max (p + 2) :: B)
      (p := p + 1) (r := r) (i := i) (by omega) (j := j)
    generalize sh (p + 1) (turned r i) = s at *
    have hw : A ++ (s ++ [.max p, .max (p + 2)]) ++ B =
      A ++ s ++ .max p :: .max (p + 2) :: B := by simp
    have h₄ : (A ++ s ++ .max p :: .max (p + 2) :: B)[A.length + s.length]? = some (.max p) := by
      rw [← List.length_append, List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    have h₅ : (A ++ s ++ .max p :: .max (p + 2) :: B)[A.length + s.length + 1]? =
        some (.max (p + 2)) := by
      rw [← List.length_append, List.getElem?_append_right (Nat.le_add_right _ 1),
        Nat.add_sub_cancel_left]
      rfl
    rw [hw, List.length_append, ← Nat.add_assoc]
    generalize A ++ s ++ .max p :: .max (p + 2) :: B = w at *
    rw [hi] at h₂
    have h₆ {t : ℕ} (ht : p ≤ t) : IsSame X w (A.length + s.length, t + 2)
      (A.length + s.length + 1, t) := right h₄ ht
    have row (t : ℕ) : ∃ t', IsSame X w (A.length + s.length, t) (A.length, t') ∨
        IsSame X w (A.length + s.length, t) (A.length + s.length + 2, t') := by
      obtain h | rfl | rfl | h | rfl | rfl | h : t < p ∨ t = p ∨ t = p + 1 ∨
        (p + 2 ≤ t ∧ t < p + 4) ∨ t = p + 4 ∨ t = p + 5 ∨ p + 6 ≤ t := by omega
      · exact ⟨t, .inr ((left h₄ h).trans (left h₅ (Nat.lt_add_right 2 h)))⟩
      · exact ⟨t, .inl (h₁ t.lt_succ_self).symm⟩
      · exact ⟨p, .inl ((max h₄).symm.trans (h₁ p.lt_succ_self).symm)⟩
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left _ _).trans h.1)
        exact ⟨t, .inr ((h₆ (by omega)).trans (left h₅ (by simp [Slice.pos]; omega)))⟩
      · exact ⟨p + 1, .inl (((h₆ (by omega)).trans (max h₅)).trans
          ((h₆ (by omega)).symm.trans (h₂ le_rfl).symm))⟩
      · exact ⟨p + 1, .inl (h₂ le_rfl).symm⟩
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left 4 _).trans
          ((Nat.add_le_add_left (by omega) p).trans h))
        exact ⟨t, .inr ((h₆ (t := t + 2) (by omega)).trans (right h₅ (by simp [Slice.pos]; omega)))⟩
    obtain h | rfl | rfl : j ≤ s.length ∨ j = s.length + 1 ∨ j = s.length + 2 := by
      simp at hj; omega
    · obtain ⟨t', h⟩ := h₃ h t
      exact (row t').imp fun _ => .imp h.trans h.trans
    · obtain h | h := Nat.lt_or_ge t p
      · exact (row t).imp fun _ => .imp (left h₄ h).symm.trans (left h₄ h).symm.trans
      · exact (row (t + 2)).imp fun _ => .imp (h₆ h).symm.trans (h₆ h).symm.trans
    · exact ⟨t, .inr (refl _)⟩

/-- Places that have the same colours in every colouring are strands together. -/
theorem isPlace {b : ℕ} (hw : Runs X 0 w b) (h : IsSame X w q q') (hq' : q'.1 ≤ w.length)
    (hq : IsPlace X w q) : IsPlace X w q' := by
  have key (j : ℕ) : ∃ a, Runs X 0 (w.take j) a := by
    rw [← List.take_append_drop j w] at hw
    exact hw.of_append.imp fun _ => And.left
  choose a ha using key
  have next {k : ℕ} (hk : k < w.length) :
      w[k].pos + w[k].inp ≤ a k ∧ a (k + 1) = a k - w[k].inp + w[k].out X := by
    have h₁ := ha (k + 1)
    rw [List.take_succ_eq_append_getElem hk] at h₁
    obtain ⟨c, h₂, h₃, h₄⟩ := h₁.of_append
    obtain rfl := h₂.eq (ha k)
    exact ⟨h₃, h₄.symm⟩
  have hF : IsFullColouring X w (fun _ _ => True) (fun _ _ => True) fun k t s => s → t < a k := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · cases w[k] <;> simp [GapRule]
    · obtain ⟨h₁, h₂⟩ := next hk
      generalize w[k] = g at *
      refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
      · simp only [true_imp_iff, eq_iff_iff]
        omega
      · simp only [true_imp_iff, eq_iff_iff]
        omega
      · cases g <;> simp only [Slice.pos, Slice.inp, Slice.out] at h₁ h₂ <;>
          simp only [true_imp_iff, eq_iff_iff, true_iff] <;> omega
  obtain ⟨h₁, c, h₂, h₃⟩ := hq
  obtain rfl := h₂.eq (ha _)
  exact ⟨hq', _, ha _, (congrArg Prod.fst (h hF)).mp (fun _ => h₃) trivial⟩

end IsSame

/-- **Every strand is seen in a level of the picture**, with the regions on its sides. -/
theorem exists_level (hE : ∀ l ∈ E, IsNamed X l) (h : IsPath [] (E.map Prod.fst) y) {q : ℕ × ℕ}
    (hq : IsPlace X (slices E) q) : ∃ k ≤ E.length, ∃ t, IsPlace X (slices E) (start E k, t) ∧
      ∀ {K : Type} {d e : ι → ℕ → K} {F : ℕ → ℕ → Prop → K},
        IsFullColouring X (slices E) d e F → view F q = view F (start E k, t) := by
  have hw := runs_slices hE h
  have hs (k : ℕ) : start E k ≤ (slices E).length := by
    have h₁ : slices E = slices (E.take k) ++ slices (E.drop k) := by
      simp only [slices, ← List.flatMap_append, List.take_append_drop]
    rw [h₁, List.length_append]
    exact Nat.le_add_right _ _
  suffices key : ∀ n ≤ E.length, ∀ j ≤ start E n, ∀ t, ∃ k ≤ E.length, ∃ t',
      IsSame X (slices E) (j, t) (start E k, t') by
    obtain ⟨k, hk, t, ht⟩ := key E.length le_rfl q.1 (by simpa [start] using hq.1) q.2
    exact ⟨k, hk, t, ht.isPlace hw (hs k) hq, fun hF => ht hF⟩
  intro n
  induction n with
  | zero =>
    intro _ j hj t
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    exact ⟨0, Nat.zero_le _, t, .refl _⟩
  | succ n ih =>
    intro hn j hj t
    obtain h | h := Nat.le_total j (start E n)
    · exact ih (Nat.le_of_succ_le hn) j h t
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [start_succ hn, Nat.add_le_add_iff_left] at hj
      obtain ⟨t', h | h⟩ := IsSame.exists_block (A := slices (E.take n))
        (B := slices (E.drop (n + 1))) (hE _ (List.getElem_mem hn)) hj t
      · exact ⟨n, Nat.le_of_succ_le hn, t', slices_eq hn ▸ h⟩
      · exact ⟨n + 1, hn, t', by rw [start_succ hn, slices_eq hn]; exact h⟩

end FoamCat.SpaceFoam
