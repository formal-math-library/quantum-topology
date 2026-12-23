/-
The layers of drawn webs given by two rows of heights.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.Signature
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.StraightRows

/-!
# The layers of drawn webs

A layer of a planar web consists of a cup, a cap or a vertex between vertical strands. If these
strands are far enough from each other, then the layer is drawn by two rows of heights of bricks.

* `FoamCat.Sl2.spread`: the positions of the strands.
* `FoamCat.Sl2.exists_layer`: the layer is drawn by two rows of heights.
* `FoamCat.Sl2.IsClose`, `FoamCat.Sl2.isClose_layer`: the edges between them are labelled at most
  `2`.
-/

open Set Jordan Skein Skein.WebDrawing Skein.PlanarWebSignature Function

namespace FoamCat.Sl2

/-- The positions of the strands below or above a piece with `a` strands on its left, which has `n`
legs there: the legs are next to each other, and all other strands are far apart. -/
def spread (a n : ℕ) (k : ℤ) : ℤ :=
  if k < a then 5 * k else if k < a + n then 4 * a - 4 + k else 5 * (k - n)

/-- The positions increase. -/
theorem strictMono_spread (a : ℕ) {n : ℕ} (hn : n ≤ 3) : StrictMono (spread a n) :=
  strictMono_int_of_lt_succ fun k => by
    unfold spread
    split_ifs <;> omega

/-- The strands beside a piece with at most three legs keep their places. -/
theorem keepsSides_spread (a r : ℕ) {m n w : ℕ} (hm : m ≤ w + 1) (hn : n ≤ w + 1) (hw : w ≤ 2) :
    KeepsSides (spread a m) (spread a n) a m n r (5 * a - 4) (5 * a - 4 + w) where
  lower := strictMono_spread a (by omega)
  upper := strictMono_spread a (by omega)
  eq_left k hk := by
    unfold spread
    rw [if_pos (by omega), if_pos (by omega)]
  eq_right k hk := by
    unfold spread
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  lt_left := by
    unfold spread
    constructor <;> rw [if_pos (by omega)] <;> omega
  lt_right := by
    unfold spread
    constructor <;> rw [if_neg (by omega), if_neg (by omega)] <;> omega
  mem k hk hk' := by
    unfold spread
    rw [if_neg (by omega), if_pos (by omega)]
    omega

/-- The heights of a row that is crossed by the legs of a piece: those of the strands beside it and
those of the legs. -/
theorem level_spread {l p r : List ℤ} {i : ℤ} : level (spread l.length p.length) (l ++ p ++ r) i =
    level (spread l.length 0) (l ++ r) i + level (fun k => 5 * l.length - 4 + k) p i := by
  rw [List.append_assoc, level_append, level_append, level_append,
    level_congr (X' := spread l.length 0),
    level_congr (t := p) (X' := fun k => 5 * l.length - 4 + k),
    level_congr (t := r) (X' := fun k => spread l.length 0 (k + l.length))]
  · ring
  · intro k _
    unfold spread
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · intro k hk
    unfold spread
    rw [if_neg (by omega), if_pos (by omega)]
    ring
  · intro k hk
    unfold spread
    rw [if_pos (by omega), if_pos (by omega)]

/-- Where a piece has no legs the heights are constant. -/
theorem level_spread_zero {t : List ℤ} (ht : ∀ c ∈ t, c ≠ 0) {a : ℕ} {i : ℤ} (h₁ : 5 * a - 5 ≤ i)
    (h₂ : i < 5 * a) : level (spread a 0) t i = level (spread a 0) t (5 * a - 4) := by
  have key (i : ℤ) (h₁ : 5 * (a : ℤ) - 5 < i) (h₂ : i < 5 * a) :
      level (spread a 0) t (i - 1) = level (spread a 0) t i := by
    by_contra hne
    obtain ⟨k, -, hk⟩ := (level_ne_iff (strictMono_spread a (by omega)) ht).1 hne
    unfold spread at hk
    split_ifs at hk <;> omega
  have h₀ := key (5 * a - 4) (by omega) (by omega)
  have h₁' := key (5 * a - 3) (by omega) (by omega)
  have h₂' := key (5 * a - 2) (by omega) (by omega)
  have h₃' := key (5 * a - 1) (by omega) (by omega)
  rw [show 5 * (a : ℤ) - 4 - 1 = 5 * a - 5 by ring] at h₀
  rw [show 5 * (a : ℤ) - 3 - 1 = 5 * a - 4 by ring] at h₁'
  rw [show 5 * (a : ℤ) - 2 - 1 = 5 * a - 3 by ring] at h₂'
  rw [show 5 * (a : ℤ) - 1 - 1 = 5 * a - 2 by ring] at h₃'
  obtain rfl | rfl | rfl | rfl | rfl : i = 5 * a - 5 ∨ i = 5 * a - 4 ∨ i = 5 * a - 3 ∨
      i = 5 * a - 2 ∨ i = 5 * a - 1 := by omega
  exacts [h₀, rfl, h₁'.symm, h₂'.symm.trans h₁'.symm, h₃'.symm.trans (h₂'.symm.trans h₁'.symm)]

/-- The positions of the legs of a piece. -/
theorem spread_add {a n k : ℕ} (hk : k < n) : spread a n (a + k) = 5 * a - 4 + k := by
  rw [spread, if_neg (by omega), if_pos (by omega)]
  ring

variable {l r : List ℤ} {c : ℤ} {θ θ' : ℝ ≃o ℝ}

/-- The heights of a row with a cup or a cap. -/
theorem level_pair : level (spread l.length 2) (l ++ [c, -c] ++ r) =
    update (level (spread l.length 0) (l ++ r)) (5 * l.length - 4)
      (level (spread l.length 0) (l ++ r) (5 * l.length - 4) + c) := by
  funext i
  rw [show spread l.length 2 = spread l.length [c, -c].length from rfl, level_spread, level_cons,
    level_cons, level_nil]
  rcases eq_or_ne i (5 * l.length - 4) with rfl | h
  · simp
  · rw [update_of_ne h]
    split_ifs <;> omega

/-- The heights change from the row `T` to the next row `T'` in finitely many columns, and the edges
of `T` and those between the two rows are labelled at most `2`. -/
structure IsClose (T T' : ℤ → ℤ) : Prop where
  /-- The columns in which the heights change. -/
  finite : {i | T i ≠ T' i}.Finite
  /-- The labels. -/
  natAbs_le (i : ℤ) :
    (T i - T (i - 1)).natAbs ≤ 2 ∧ (T i - T' i).natAbs ≤ 2 ∧ (T i - T' (i - 1)).natAbs ≤ 2

/-- The height of one column changes. -/
theorem isClose_update {T : ℤ → ℤ} {A t : ℤ} (hT : ∀ i, (T i - T (i - 1)).natAbs ≤ 2)
    (h₀ : (T A - t).natAbs ≤ 2) (h₁ : (T (A + 1) - t).natAbs ≤ 2) : IsClose T (update T A t) := by
  refine ⟨(finite_singleton A).subset fun i hi => ?_, fun i => ⟨hT i, ?_, ?_⟩⟩
  · by_contra h
    exact hi (update_of_ne h t T).symm
  · rcases eq_or_ne i A with rfl | h
    · rwa [update_self]
    · simp [h]
  · rcases eq_or_ne (i - 1) A with rfl | h
    · rwa [update_self, ← sub_add_cancel i 1]
    · rw [update_of_ne h]
      exact hT i

/-- A cup is drawn by two rows of heights. -/
theorem exists_cup (hl : ∀ c ∈ l ++ r, c ≠ 0) (hc : c ≠ 0)
    (hθ : ∀ k : ℤ, θ (spread l.length 0 k) = k) (hθ' : ∀ k : ℤ, θ' (spread l.length 2 k) = k) :
    ∃ ψ, CarriesRows (level (spread l.length 0) (l ++ r))
      (level (spread l.length 2) (l ++ [c, -c] ++ r)) θ θ' (slab l.length 0 2 r.length) ∅ ψ := by
  have h := keepsSides_spread l.length r.length (m := 0) (n := 2) (w := 1) (by omega) (by omega)
    (by omega)
  have h₁ := hθ' (l.length + (0 : ℕ))
  have h₂ := hθ' (l.length + (1 : ℕ))
  rw [spread_add (by omega)] at h₁ h₂
  push_cast at h₁ h₂
  rw [add_zero, add_zero] at h₁
  rw [level_pair, slab_vertex _ _ two_pos]
  refine h.exists_arc hl (by simp) hθ hθ' (by simpa using hc) (.inl ⟨?_, rfl⟩) (.inl ⟨?_, rfl⟩)
    (isSideArc_cup l.length) ⟨gain_of_ge (by norm_num), gain_of_le le_rfl⟩ (.inl ⟨rfl, ?_⟩)
    (.inl ⟨rfl, ?_⟩)
  · exact level_spread_zero hl (by omega) (by omega)
  · exact level_spread_zero hl (by omega) (by omega)
  · push_cast
    rw [h₁]
  · push_cast
    rw [h₂]

/-- A cap is drawn by two rows of heights. -/
theorem exists_cap (hl : ∀ c ∈ l ++ r, c ≠ 0) (hc : c ≠ 0)
    (hθ : ∀ k : ℤ, θ (spread l.length 2 k) = k) (hθ' : ∀ k : ℤ, θ' (spread l.length 0 k) = k) :
    ∃ ψ, CarriesRows (level (spread l.length 2) (l ++ [c, -c] ++ r))
      (level (spread l.length 0) (l ++ r)) θ θ' (slab l.length 2 0 r.length) ∅ ψ := by
  have h := keepsSides_spread l.length r.length (m := 2) (n := 0) (w := 1) (by omega) (by omega)
    (by omega)
  have h₁ := hθ (l.length + (0 : ℕ))
  have h₂ := hθ (l.length + (1 : ℕ))
  rw [spread_add (by omega)] at h₁ h₂
  push_cast at h₁ h₂
  rw [add_zero, add_zero] at h₁
  have e : level (spread l.length 0) (l ++ r) =
      update (level (spread l.length 2) (l ++ [c, -c] ++ r)) (5 * l.length - 4)
        (level (spread l.length 0) (l ++ r) (5 * l.length - 4)) := by
    rw [level_pair, update_idem, update_eq_self]
  rw [e, slab_cap]
  refine h.exists_arc ?_ (by simp; omega) hθ hθ' ?_ (.inr ⟨?_, rfl⟩) (.inr ⟨?_, rfl⟩)
    (isSideArc_cap l.length) ⟨gain_of_ge (by norm_num), gain_of_le le_rfl⟩ (.inr ⟨rfl, ?_⟩)
    (.inr ⟨rfl, ?_⟩)
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    rintro x ((hx | rfl | rfl) | hx)
    exacts [hl x (.inl hx), hc, neg_ne_zero.2 hc, hl x (.inr hx)]
  · rw [level_pair, update_self]
    simpa using hc
  · rw [level_pair, update_of_ne (by omega)]
    exact level_spread_zero hl (by omega) (by omega)
  · rw [level_pair, update_of_ne (by omega)]
    exact level_spread_zero hl (by omega) (by omega)
  · push_cast
    rw [h₁]
  · push_cast
    rw [h₂]

/-- The heights of a row with a vertex. -/
theorem level_triple {c₀ c₁ c₂ : ℤ} (h : c₀ + c₁ + c₂ = 0) :
    level (spread l.length 3) (l ++ [c₀, c₁, c₂] ++ r) =
    update (update (level (spread l.length 0) (l ++ r)) (5 * l.length - 4)
      (level (spread l.length 0) (l ++ r) (5 * l.length - 4) + c₀)) (5 * l.length - 4 + 1)
      (level (spread l.length 0) (l ++ r) (5 * l.length - 4 + 1) + (c₀ + c₁)) := by
  funext i
  rw [show spread l.length 3 = spread l.length [c₀, c₁, c₂].length from rfl, level_spread,
    level_cons, level_cons, level_cons, level_nil]
  rcases eq_or_ne i (5 * l.length - 4 + 1) with rfl | h₁
  · rw [update_self]
    split_ifs <;> omega
  · rw [update_of_ne h₁]
    rcases eq_or_ne i (5 * l.length - 4) with rfl | h₂
    · rw [update_self]
      split_ifs <;> omega
    · rw [update_of_ne h₂]
      split_ifs <;> omega

/-- A vertex is drawn by two rows of heights. -/
theorem exists_vertexLayer (hl : ∀ c ∈ l ++ r, c ≠ 0) {c₀ c₁ c₂ : ℤ} (h : c₀ + c₁ + c₂ = 0)
    (h₀ : c₀ ≠ 0) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (hθ : ∀ k : ℤ, θ (spread l.length 0 k) = k) (hθ' : ∀ k : ℤ, θ' (spread l.length 3 k) = k) :
    ∃ ψ, CarriesRows (level (spread l.length 0) (l ++ r))
      (level (spread l.length 3) (l ++ [c₀, c₁, c₂] ++ r)) θ θ' (slab l.length 0 3 r.length)
      {⟨l.length + 1, -1⟩} ψ := by
  have h' := keepsSides_spread l.length r.length (m := 0) (n := 3) (w := 2) (by omega) (by omega)
    (by omega)
  have e {i : ℤ} (h₁ : 5 * l.length - 5 ≤ i) (h₂ : i < 5 * l.length) :
      level (spread l.length 0) (l ++ r) i = _ := level_spread_zero hl h₁ h₂
  rw [level_triple h]
  refine h'.exists_vertex hl (by simp) hθ hθ' (fun k hk => spread_add hk) (by simpa using h₀) ?_ ?_
    ⟨e (by omega) (by omega), e (by omega) (by omega), e (by omega) (by omega)⟩
  · rw [e (i := _ + 1) (by omega) (by omega)]
    simp
    omega
  · rw [e (i := _ + 1) (by omega) (by omega)]
    simpa using h₁

/-- The heights of two neighbouring columns change. -/
theorem isClose_update_update {T : ℤ → ℤ} {A t t' : ℤ} (hT : ∀ i, (T i - T (i - 1)).natAbs ≤ 2)
    (h₀ : (T A - t).natAbs ≤ 2) (h₁ : (T (A + 1) - t).natAbs ≤ 2) (h₂ : (T (A + 1) - t').natAbs ≤ 2)
    (h₃ : (T (A + 2) - t').natAbs ≤ 2) : IsClose T (update (update T A t) (A + 1) t') := by
  have h := isClose_update hT h₀ h₁
  refine ⟨(h.finite.insert (A + 1)).subset fun i hi => ?_, fun i => ⟨hT i, ?_, ?_⟩⟩
  · refine or_iff_not_imp_left.2 fun h' => ?_
    rwa [mem_ofPred_eq, update_of_ne h'] at hi
  · rcases eq_or_ne i (A + 1) with rfl | hi
    · rwa [update_self]
    · rw [update_of_ne hi]
      exact (h.natAbs_le i).2.1
  · rcases eq_or_ne (i - 1) (A + 1) with hi | hi
    · obtain rfl : i = A + 2 := by omega
      rwa [hi, update_self]
    · rw [update_of_ne hi]
      exact (h.natAbs_le i).2.2

/-- **Each layer is drawn by two rows of heights.** -/
theorem exists_layer (x : webSignature.Layer)
    (hθ : ∀ k : ℤ, θ (spread x.1.length x.2.1.dom.length k) = k)
    (hθ' : ∀ k : ℤ, θ' (spread x.1.length x.2.1.cod.length k) = k) :
    ∃ ψ, CarriesRows
      (level (spread x.1.length x.2.1.dom.length) (wordLabels (x.1 ++ x.2.1.dom ++ x.2.2)))
      (level (spread x.1.length x.2.1.cod.length) (wordLabels (x.1 ++ x.2.1.cod ++ x.2.2))) θ θ'
      (drawLayer x) {z | (∃ v, x.2.1 = .vertex v) ∧ z = piecePoint x} ψ := by
  obtain ⟨l, p, r⟩ := x
  have hlr : ∀ c ∈ wordLabels l ++ wordLabels r, c ≠ 0 := by
    rw [← wordLabels_append]
    exact wordLabels_ne_zero
  have hl := length_wordLabels l
  have hr := length_wordLabels r
  rw [drawLayer_eq]
  simp only [wordLabels_append]
  have hp (v) (h : p = .vertex v) : (⟨l.length + 1, -1⟩ : ℂ) = piecePoint (l, p, r) := by
    obtain ⟨c₀, c₁, c₂, h', -⟩ := exists_legs v
    apply Complex.ext <;> simp [piecePoint, h, Piece.dom, Piece.cod, h']
    norm_num
  generalize wordLabels l = l' at *
  generalize wordLabels r = r' at *
  dsimp only at hθ hθ' ⊢
  rw [← hl] at hθ hθ' ⊢
  rw [← hr]
  have e : l' ++ wordLabels [] ++ r' = l' ++ r' := by simp
  cases p with
  | cup c =>
    have := exists_cup hlr c.2.1 hθ hθ'
    rw [← e] at this
    rw [show {z | (∃ v, Piece.cup c = .vertex v) ∧ z = piecePoint (l, .cup c, r)} = ∅ by simp]
    exact this
  | cap c =>
    have := exists_cap hlr c.2.1 hθ hθ'
    rw [← e] at this
    rw [show {z | (∃ v, Piece.cap c = .vertex v) ∧ z = piecePoint (l, .cap c, r)} = ∅ by simp]
    exact this
  | vertex v =>
    obtain ⟨c₀, c₁, c₂, h, h'⟩ := exists_legs v
    rw [show {z | (∃ w, Piece.vertex v = .vertex w) ∧ z = piecePoint (l, .vertex v, r)} =
      {⟨l.length + 1, -1⟩} by simp [hp v rfl], ← hl]
    simp only [Piece.dom, Piece.cod, h] at hθ hθ' ⊢
    have := exists_vertexLayer hlr h' c₀.2.1 c₁.2.1 c₂.2.1 hθ hθ'
    rw [← e] at this
    exact this

/-- The edges between the two rows of a cup or a cap are labelled at most `2`. -/
theorem isClose_pair (hl : ∀ c ∈ l ++ r, c ≠ 0)
    (h₂ : ∀ c' ∈ l ++ [c, -c] ++ r, c'.natAbs ≤ 2) :
    IsClose (level (spread l.length 0) (l ++ r)) (level (spread l.length 2) (l ++ [c, -c] ++ r)) ∧
      IsClose (level (spread l.length 2) (l ++ [c, -c] ++ r))
        (level (spread l.length 0) (l ++ r)) := by
  have h₁ := level_spread_zero hl (a := l.length) (i := 5 * l.length - 4 + 1) (by omega) (by omega)
  have hc := h₂ c (by simp)
  constructor
  · rw [level_pair]
    refine isClose_update (natAbs_level_sub_le (strictMono_spread _ (by omega)) fun c' h => ?_)
      (by omega) (by omega)
    simp only [List.mem_append] at h h₂
    exact h₂ c' (h.imp_left .inl)
  · have h₃ := natAbs_level_sub_le (strictMono_spread l.length (n := 2) (by omega)) h₂
    rw [level_pair] at h₃ ⊢
    have := isClose_update (A := 5 * l.length - 4)
      (t := level (spread l.length 0) (l ++ r) (5 * l.length - 4)) h₃ (by
        rw [update_self]
        omega) (by
        rw [update_of_ne (by omega)]
        omega)
    rwa [update_idem, update_eq_self] at this

/-- The edges between the two rows of a vertex are labelled at most `2`. -/
theorem isClose_triple {c₀ c₁ c₂ : ℤ} (h : c₀ + c₁ + c₂ = 0) (hl : ∀ c ∈ l ++ r, c ≠ 0)
    (h₂ : ∀ c ∈ l ++ [c₀, c₁, c₂] ++ r, c.natAbs ≤ 2) :
    IsClose (level (spread l.length 0) (l ++ r))
      (level (spread l.length 3) (l ++ [c₀, c₁, c₂] ++ r)) := by
  have h₁ := level_spread_zero hl (a := l.length) (i := 5 * l.length - 4 + 1) (by omega) (by omega)
  have h₁' := level_spread_zero hl (a := l.length) (i := 5 * l.length - 4 + 2) (by omega) (by omega)
  have hc₀ := h₂ c₀ (by simp)
  have hc₂ := h₂ c₂ (by simp)
  rw [level_triple h]
  refine isClose_update_update (natAbs_level_sub_le (strictMono_spread _ (by omega)) fun c' h => ?_)
    (by omega) (by omega) (by omega) (by omega)
  simp only [List.mem_append] at h h₂
  exact h₂ c' (h.imp_left .inl)

/-- The edges between the two rows of a layer are labelled at most `2`. -/
theorem isClose_layer (x : webSignature.Layer) :
    IsClose (level (spread x.1.length x.2.1.dom.length) (wordLabels (x.1 ++ x.2.1.dom ++ x.2.2)))
      (level (spread x.1.length x.2.1.cod.length) (wordLabels (x.1 ++ x.2.1.cod ++ x.2.2))) := by
  obtain ⟨l, p, r⟩ := x
  have h₀ : ∀ c ∈ wordLabels l ++ wordLabels r, c ≠ 0 := by
    rw [← wordLabels_append]
    exact wordLabels_ne_zero
  have h₂ (s : List webSignature.Colour) :
      ∀ c ∈ wordLabels l ++ wordLabels s ++ wordLabels r, c.natAbs ≤ 2 := by
    rw [← wordLabels_append, ← wordLabels_append]
    exact natAbs_wordLabels_le
  have e : wordLabels l ++ wordLabels [] ++ wordLabels r = wordLabels l ++ wordLabels r := by simp
  simp only [wordLabels_append]
  rw [← length_wordLabels l]
  cases p with
  | cup c =>
    have h₃ : ∀ c' ∈ wordLabels l ++ [c.1, -c.1] ++ wordLabels r, c'.natAbs ≤ 2 := by
      exact h₂ [c, webSignature.dual c]
    have := (isClose_pair h₀ h₃).1
    rw [← e] at this
    exact this
  | cap c =>
    have h₃ : ∀ c' ∈ wordLabels l ++ [c.1, -c.1] ++ wordLabels r, c'.natAbs ≤ 2 := by
      exact h₂ [c, webSignature.dual c]
    have := (isClose_pair h₀ h₃).2
    rw [← e] at this
    exact this
  | vertex v =>
    obtain ⟨c₀, c₁, c₂, h, h'⟩ := exists_legs v
    simp only [Piece.dom, Piece.cod, h]
    have := isClose_triple h' h₀ (h₂ [c₀, c₁, c₂])
    rw [← e] at this
    exact this

end FoamCat.Sl2
