import Canon.Lemmas.Monoid.ComplementedCheck
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Order

/-!
# The complement of the band presentation and its cube condition

The band generators of the braid group on `n` strands are indexed by the chords of a circle
with `n` marked points: pairs `(t, s)` with `s < t`.  Two chords have a least common right
multiple in the monoid of positive band words, of length at most three.  This file records
it as a complement `Braid.Chord.compl` in the sense of `Complemented`, for the chords on any
linearly ordered set, and proves the cube condition for every triple of chords.  The condition
only depends on the relative order of the at most six end points, so it is reduced along order
embeddings to the chords on six points, where it is checked by evaluation.  The outcome is
the cancellation theorem `Braid.Chord.compl_cancel`.
-/

namespace Braid

/-- A chord on a linearly ordered set of points: a pair `(t, s)` with `s < t`. -/
abbrev Chord (α : Type*) [LT α] : Type _ :=
  {p : α × α // p.2 < p.1}

namespace Chord

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The chord joining two points, in either order; the chord `d` if the points coincide. -/
def join (d : Chord α) (x y : α) : Chord α :=
  if h : y < x then ⟨(x, y), h⟩ else if h' : x < y then ⟨(y, x), h'⟩ else d

/-- For a chord `a = (t, s)` and a third point `p`, the side of the triangle on `t`, `s`, `p`
that follows `a`: the sides of a triangle on `x > y > z` follow each other in the cyclic order
`(x, y)`, `(y, z)`, `(x, z)`, and the product of a side with the next one is the same for all
three sides. -/
def next (a : Chord α) (p : α) : Chord α :=
  if p < a.1.2 then join a a.1.2 p else if p < a.1.1 then join a a.1.1 p else join a p a.1.2

/-- The complement of the band presentation: `a :: compl a b` and `b :: compl b a` are the two
standard words for the least common right multiple of the band generators `a` and `b`.  It is
empty for `a = b`, the next side of the triangle if the chords share an end point, the two
sides `(t, r)`, `(s, q)`, respectively `(t, q)`, `(r, s)`, of the quadrilateral if the chords
`a = (t, s)` and `b = (r, q)` cross with `q < s < r < t`, respectively `s < q < t < r`, and
`b` if the chords are disjoint. -/
def compl (a b : Chord α) : List (Chord α) :=
  if a.1.1 = b.1.1 then (if a.1.2 = b.1.2 then [] else [next a b.1.2])
  else if a.1.1 = b.1.2 then [next a b.1.1]
  else if a.1.2 = b.1.1 then [next a b.1.2]
  else if a.1.2 = b.1.2 then [next a b.1.1]
  else if a.1.2 < b.1.1 ∧ b.1.1 < a.1.1 ∧ b.1.2 < a.1.2 then
    [join a a.1.1 b.1.1, join a a.1.2 b.1.2]
  else if a.1.2 < b.1.2 ∧ b.1.2 < a.1.1 ∧ a.1.1 < b.1.1 then
    [join a a.1.1 b.1.2, join a b.1.1 a.1.2]
  else [b]

/-- The image of a chord under an order embedding of the points. -/
def map (e : α ↪o β) (a : Chord α) : Chord β :=
  ⟨(e a.1.1, e a.1.2), e.lt_iff_lt.mpr a.2⟩

/-- The complement of a chord with itself is empty. -/
theorem compl_self (a : Chord α) : compl a a = [] := by
  simp [compl]

/-- The band complement is homogeneous. -/
theorem length_compl (a b : Chord α) : (compl a b).length = (compl b a).length := by
  have ha := a.2
  have hb := b.2
  unfold compl
  split_ifs <;> first | rfl | grind

/-- The larger end of the image of a chord under an order embedding. -/
@[simp]
theorem map_fst (e : α ↪o β) (a : Chord α) : (map e a).1.1 = e a.1.1 :=
  rfl

/-- The smaller end of the image of a chord under an order embedding. -/
@[simp]
theorem map_snd (e : α ↪o β) (a : Chord α) : (map e a).1.2 = e a.1.2 :=
  rfl

/-- Joining two points commutes with order embeddings. -/
theorem join_map (e : α ↪o β) (d : Chord α) (x y : α) :
    join (map e d) (e x) (e y) = map e (join d x y) := by
  unfold join
  simp only [e.lt_iff_lt]
  split_ifs <;> rfl

/-- The next side of a triangle commutes with order embeddings. -/
theorem next_map (e : α ↪o β) (a : Chord α) (p : α) :
    next (map e a) (e p) = map e (next a p) := by
  unfold next
  simp only [map_fst, map_snd, e.lt_iff_lt]
  split_ifs <;> exact join_map e a _ _

/-- The band complement commutes with order embeddings of the points. -/
theorem compl_map (e : α ↪o β) (a b : Chord α) :
    compl (map e a) (map e b) = (compl a b).map (map e) := by
  unfold compl
  simp only [map_fst, map_snd, e.lt_iff_lt, e.injective.eq_iff]
  split_ifs <;> simp [next_map, join_map]

section Evaluation

set_option linter.unusedSimpArgs false

/-- For `x < y < z`, the complement of the chord `(z, y)` in `(z, x)` is the chord `(y, x)`. -/
theorem compl_hi_left {x y z : α} (hxy : x < y) (hyz : y < z) :
    compl (⟨(z, y), hyz⟩ : Chord α) ⟨(z, x), hxy.trans hyz⟩ = [⟨(y, x), hxy⟩] := by
  have hxz := hxy.trans hyz
  simp [compl, next, join, hxy, hyz, hxz, hxy.not_gt, hyz.not_gt, hxz.not_gt, hxy.ne, hyz.ne,
    hxz.ne, hxy.ne', hyz.ne', hxz.ne']

/-- For `x < y < z`, the complement of the chord `(z, x)` in `(z, y)` is the chord `(z, y)`. -/
theorem compl_hi_right {x y z : α} (hxy : x < y) (hyz : y < z) :
    compl (⟨(z, x), hxy.trans hyz⟩ : Chord α) ⟨(z, y), hyz⟩ = [⟨(z, y), hyz⟩] := by
  have hxz := hxy.trans hyz
  simp [compl, next, join, hxy, hyz, hxz, hxy.not_gt, hyz.not_gt, hxz.not_gt, hxy.ne, hyz.ne,
    hxz.ne, hxy.ne', hyz.ne', hxz.ne']

/-- For `x < y < z`, the complement of the chord `(y, x)` in `(z, y)` is the chord `(z, x)`. -/
theorem compl_mid_left {x y z : α} (hxy : x < y) (hyz : y < z) :
    compl (⟨(y, x), hxy⟩ : Chord α) ⟨(z, y), hyz⟩ = [⟨(z, x), hxy.trans hyz⟩] := by
  have hxz := hxy.trans hyz
  simp [compl, next, join, hxy, hyz, hxz, hxy.not_gt, hyz.not_gt, hxz.not_gt, hxy.ne, hyz.ne,
    hxz.ne, hxy.ne', hyz.ne', hxz.ne']

/-- For `x < y < z`, the complement of the chord `(z, y)` in `(y, x)` is the chord `(y, x)`. -/
theorem compl_mid_right {x y z : α} (hxy : x < y) (hyz : y < z) :
    compl (⟨(z, y), hyz⟩ : Chord α) ⟨(y, x), hxy⟩ = [⟨(y, x), hxy⟩] := by
  have hxz := hxy.trans hyz
  simp [compl, next, join, hxy, hyz, hxz, hxy.not_gt, hyz.not_gt, hxz.not_gt, hxy.ne, hyz.ne,
    hxz.ne, hxy.ne', hyz.ne', hxz.ne']

/-- For `x < y < z`, the complement of the chord `(z, x)` in `(y, x)` is the chord `(z, y)`. -/
theorem compl_lo_left {x y z : α} (hxy : x < y) (hyz : y < z) :
    compl (⟨(z, x), hxy.trans hyz⟩ : Chord α) ⟨(y, x), hxy⟩ = [⟨(z, y), hyz⟩] := by
  have hxz := hxy.trans hyz
  simp [compl, next, join, hxy, hyz, hxz, hxy.not_gt, hyz.not_gt, hxz.not_gt, hxy.ne, hyz.ne,
    hxz.ne, hxy.ne', hyz.ne', hxz.ne']

/-- For `x < y < z`, the complement of the chord `(y, x)` in `(z, x)` is the chord `(z, x)`. -/
theorem compl_lo_right {x y z : α} (hxy : x < y) (hyz : y < z) :
    compl (⟨(y, x), hxy⟩ : Chord α) ⟨(z, x), hxy.trans hyz⟩ = [⟨(z, x), hxy.trans hyz⟩] := by
  have hxz := hxy.trans hyz
  simp [compl, next, join, hxy, hyz, hxz, hxy.not_gt, hyz.not_gt, hxz.not_gt, hxy.ne, hyz.ne,
    hxz.ne, hxy.ne', hyz.ne', hxz.ne']

/-- For `w < x < y < z`, the complement of the chord `(x, w)` in `(z, y)` is `(z, y)`. -/
theorem compl_apart_left {w x y z : α} (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    compl (⟨(x, w), hwx⟩ : Chord α) ⟨(z, y), hyz⟩ = [⟨(z, y), hyz⟩] := by
  have hwy := hwx.trans hxy
  have hxz := hxy.trans hyz
  have hwz := hwy.trans hyz
  simp [compl, next, join, hwx, hxy, hyz, hwy, hxz, hwz, hwx.not_gt, hxy.not_gt, hyz.not_gt,
    hwy.not_gt, hxz.not_gt, hwz.not_gt, hwx.ne, hxy.ne, hyz.ne, hwy.ne, hxz.ne, hwz.ne, hwx.ne',
    hxy.ne', hyz.ne', hwy.ne', hxz.ne', hwz.ne']

/-- For `w < x < y < z`, the complement of the chord `(z, y)` in `(x, w)` is `(x, w)`. -/
theorem compl_apart_right {w x y z : α} (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    compl (⟨(z, y), hyz⟩ : Chord α) ⟨(x, w), hwx⟩ = [⟨(x, w), hwx⟩] := by
  have hwy := hwx.trans hxy
  have hxz := hxy.trans hyz
  have hwz := hwy.trans hyz
  simp [compl, next, join, hwx, hxy, hyz, hwy, hxz, hwz, hwx.not_gt, hxy.not_gt, hyz.not_gt,
    hwy.not_gt, hxz.not_gt, hwz.not_gt, hwx.ne, hxy.ne, hyz.ne, hwy.ne, hxz.ne, hwz.ne, hwx.ne',
    hxy.ne', hyz.ne', hwy.ne', hxz.ne', hwz.ne']

/-- For `w < x < y < z`, the complement of the chord `(z, w)` in `(y, x)` is `(y, x)`. -/
theorem compl_nested_left {w x y z : α} (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    compl (⟨(z, w), (hwx.trans hxy).trans hyz⟩ : Chord α) ⟨(y, x), hxy⟩ = [⟨(y, x), hxy⟩] := by
  have hwy := hwx.trans hxy
  have hxz := hxy.trans hyz
  have hwz := hwy.trans hyz
  simp [compl, next, join, hwx, hxy, hyz, hwy, hxz, hwz, hwx.not_gt, hxy.not_gt, hyz.not_gt,
    hwy.not_gt, hxz.not_gt, hwz.not_gt, hwx.ne, hxy.ne, hyz.ne, hwy.ne, hxz.ne, hwz.ne, hwx.ne',
    hxy.ne', hyz.ne', hwy.ne', hxz.ne', hwz.ne']

/-- For `w < x < y < z`, the complement of the chord `(y, x)` in `(z, w)` is `(z, w)`. -/
theorem compl_nested_right {w x y z : α} (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    compl (⟨(y, x), hxy⟩ : Chord α) ⟨(z, w), (hwx.trans hxy).trans hyz⟩ = [⟨(z, w), (hwx.trans hxy).trans hyz⟩] := by
  have hwy := hwx.trans hxy
  have hxz := hxy.trans hyz
  have hwz := hwy.trans hyz
  simp [compl, next, join, hwx, hxy, hyz, hwy, hxz, hwz, hwx.not_gt, hxy.not_gt, hyz.not_gt,
    hwy.not_gt, hxz.not_gt, hwz.not_gt, hwx.ne, hxy.ne, hyz.ne, hwy.ne, hxz.ne, hwz.ne, hwx.ne',
    hxy.ne', hyz.ne', hwy.ne', hxz.ne', hwz.ne']

/-- For `w < x < y < z`, the complement of the chord `(z, x)` in the chord `(y, w)` that crosses
it is the word `(z, y)`, `(x, w)`. -/
theorem compl_cross_left {w x y z : α} (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    compl (⟨(z, x), hxy.trans hyz⟩ : Chord α) ⟨(y, w), hwx.trans hxy⟩ = [⟨(z, y), hyz⟩, ⟨(x, w), hwx⟩] := by
  have hwy := hwx.trans hxy
  have hxz := hxy.trans hyz
  have hwz := hwy.trans hyz
  simp [compl, next, join, hwx, hxy, hyz, hwy, hxz, hwz, hwx.not_gt, hxy.not_gt, hyz.not_gt,
    hwy.not_gt, hxz.not_gt, hwz.not_gt, hwx.ne, hxy.ne, hyz.ne, hwy.ne, hxz.ne, hwz.ne, hwx.ne',
    hxy.ne', hyz.ne', hwy.ne', hxz.ne', hwz.ne']

/-- For `w < x < y < z`, the complement of the chord `(y, w)` in the chord `(z, x)` that crosses
it is the word `(y, x)`, `(z, w)`. -/
theorem compl_cross_right {w x y z : α} (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    compl (⟨(y, w), hwx.trans hxy⟩ : Chord α) ⟨(z, x), hxy.trans hyz⟩ = [⟨(y, x), hxy⟩, ⟨(z, w), (hwx.trans hxy).trans hyz⟩] := by
  have hwy := hwx.trans hxy
  have hxz := hxy.trans hyz
  have hwz := hwy.trans hyz
  simp [compl, next, join, hwx, hxy, hyz, hwy, hxz, hwz, hwx.not_gt, hxy.not_gt, hyz.not_gt,
    hwy.not_gt, hxz.not_gt, hwz.not_gt, hwx.ne, hxy.ne, hyz.ne, hwy.ne, hxz.ne, hwz.ne, hwx.ne',
    hxy.ne', hyz.ne', hwy.ne', hxz.ne', hwz.ne']

end Evaluation

/-- Induction on the relative position of two chords, for a symmetric property: it is enough
to treat equal chords, the three pairs of sides of a triangle, and two chords on four points
that lie side by side, are nested, or cross. -/
theorem pair_induction {P : Chord α → Chord α → Prop} (hsymm : ∀ a b, P a b → P b a)
    (hself : ∀ a, P a a)
    (h₁ : ∀ x y z (hxy : x < y) (hyz : y < z), P ⟨(z, y), hyz⟩ ⟨(z, x), hxy.trans hyz⟩)
    (h₂ : ∀ x y z (hxy : x < y) (hyz : y < z), P ⟨(y, x), hxy⟩ ⟨(z, y), hyz⟩)
    (h₃ : ∀ x y z (hxy : x < y) (hyz : y < z), P ⟨(z, x), hxy.trans hyz⟩ ⟨(y, x), hxy⟩)
    (h₄ : ∀ w x y z (hwx : w < x) (_ : x < y) (hyz : y < z), P ⟨(x, w), hwx⟩ ⟨(z, y), hyz⟩)
    (h₅ : ∀ w x y z (hwx : w < x) (hxy : x < y) (hyz : y < z),
      P ⟨(z, w), (hwx.trans hxy).trans hyz⟩ ⟨(y, x), hxy⟩)
    (h₆ : ∀ w x y z (hwx : w < x) (hxy : x < y) (hyz : y < z),
      P ⟨(z, x), hxy.trans hyz⟩ ⟨(y, w), hwx.trans hxy⟩) :
    ∀ a b, P a b := by
  rintro ⟨⟨t, s⟩, hst⟩ ⟨⟨r, q⟩, hqr⟩
  dsimp only at hst hqr
  rcases lt_trichotomy t r with htr | rfl | htr
  · rcases lt_trichotomy t q with htq | rfl | htq
    · exact h₄ s t q r hst htq hqr
    · exact h₂ s t r hst hqr
    · rcases lt_trichotomy s q with hsq | rfl | hsq
      · exact hsymm _ _ (h₆ s q t r hsq htq htr)
      · exact hsymm _ _ (h₃ s t r hst htr)
      · exact hsymm _ _ (h₅ q s t r hsq hst htr)
  · rcases lt_trichotomy s q with hsq | rfl | hsq
    · exact hsymm _ _ (h₁ s q t hsq hqr)
    · exact hself _
    · exact h₁ q s t hsq hst
  · rcases lt_trichotomy r s with hrs | rfl | hrs
    · exact hsymm _ _ (h₄ q r s t hqr hrs hst)
    · exact hsymm _ _ (h₂ q r t hqr hst)
    · rcases lt_trichotomy q s with hqs | rfl | hqs
      · exact h₆ q s r t hqs hrs htr
      · exact h₃ q r t hqr htr
      · exact h₅ s q r t hqs hqr htr

/-- Every chord whose end points are values of an order embedding is the image of a chord. -/
theorem exists_map_eq (e : β ↪o α) (a : Chord α) (h₁ : a.1.1 ∈ Set.range e)
    (h₂ : a.1.2 ∈ Set.range e) : ∃ a₀ : Chord β, map e a₀ = a := by
  obtain ⟨i, hi⟩ := h₁
  obtain ⟨j, hj⟩ := h₂
  have hji : j < i := e.lt_iff_lt.mp (by rw [hi, hj]; exact a.2)
  exact ⟨⟨(i, j), hji⟩, Subtype.ext (Prod.ext hi hj)⟩

/-- The list of the chords on the natural numbers below `k`. -/
def below (k : ℕ) : List (Chord ℕ) :=
  (List.range k).flatMap fun t =>
    (List.range t).attach.map fun s => ⟨(t, s.1), List.mem_range.mp s.2⟩

/-- The chords in the list `below k` are those whose larger end is below `k`. -/
theorem mem_below {k : ℕ} {a : Chord ℕ} : a ∈ below k ↔ a.1.1 < k := by
  obtain ⟨⟨t, s⟩, h⟩ := a
  simp only [below, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_attach, true_and,
    Subtype.mk.injEq, Prod.mk.injEq, Subtype.exists]
  constructor
  · rintro ⟨t', ht', s', hs', rfl, rfl⟩
    exact ht'
  · intro ht
    exact ⟨t, ht, s, h, rfl, rfl⟩

/-- The Boolean test of the cube condition for all triples of chords on the natural numbers
below `k`, with recursion depth `n`. -/
def checkBelow (k n : ℕ) : Bool :=
  (below k).all fun a => (below k).all fun b => (below k).all fun c =>
    Complemented.cubeCheck compl n a b c

set_option maxRecDepth 100000 in
/-- The cube condition holds for the chords on six points: a finite evaluation. -/
theorem checkBelow_six : checkBelow 6 4 = true := by
  decide +kernel

/-- The Boolean test of the cube condition succeeds at the images of three chords on at most
six points under an order embedding. -/
theorem cubeCheck_compl_map {k : ℕ} (hk : k ≤ 6) (e : Fin k ↪o α) (a b c : Chord (Fin k)) :
    Complemented.cubeCheck compl 4 (map e a) (map e b) (map e c) = true := by
  rw [Complemented.cubeCheck_map (map e) (compl_map e),
    ← Complemented.cubeCheck_map (map (Fin.valOrderEmb k)) (compl_map _)]
  have hmem : ∀ x : Chord (Fin k), map (Fin.valOrderEmb k) x ∈ below 6 := by
    intro x
    rw [mem_below]
    exact lt_of_lt_of_le x.1.1.2 hk
  have h := checkBelow_six
  simp only [checkBelow, List.all_eq_true] at h
  exact h _ (hmem a) _ (hmem b) _ (hmem c)

/-- The Boolean test of the cube condition succeeds at every triple of chords. -/
theorem cubeCheck_compl (a b c : Chord α) : Complemented.cubeCheck compl 4 a b c = true := by
  classical
  -- the end points of the three chords, at most six
  obtain ⟨E, hE⟩ : ∃ E : Finset α, E = {a.1.1, a.1.2, b.1.1, b.1.2, c.1.1, c.1.2} := ⟨_, rfl⟩
  have hcard : E.card ≤ 6 := hE ▸ Finset.card_le_six
  have hr : ∀ x ∈ E, x ∈ Set.range (E.orderEmbOfFin rfl) := by
    intro x hx
    rw [Finset.range_orderEmbOfFin]
    exact hx
  obtain ⟨a₀, ha⟩ := exists_map_eq (E.orderEmbOfFin rfl) a (hr _ (by simp [hE]))
    (hr _ (by simp [hE]))
  obtain ⟨b₀, hb⟩ := exists_map_eq (E.orderEmbOfFin rfl) b (hr _ (by simp [hE]))
    (hr _ (by simp [hE]))
  obtain ⟨c₀, hc⟩ := exists_map_eq (E.orderEmbOfFin rfl) c (hr _ (by simp [hE]))
    (hr _ (by simp [hE]))
  have h := cubeCheck_compl_map hcard (E.orderEmbOfFin rfl) a₀ b₀ c₀
  rwa [ha, hb, hc] at h

/-- The cube condition of the band complement at every triple of chords. -/
theorem cube_compl (a b c : Chord α) : Complemented.Cube compl a b c :=
  Complemented.cube_of_cubeCheck (cubeCheck_compl a b c)

/-- **Cancellation for band words.**  If the positive words `a :: X` and `b :: Y` in band
generators are equivalent, then `X ≡ compl a b ++ Z` and `Y ≡ compl b a ++ Z` for some positive
word `Z`. -/
theorem compl_cancel {a b : Chord α} {X Y : List (Chord α)}
    (h : Complemented.Equiv compl (a :: X) (b :: Y)) :
    ∃ Z, Complemented.Equiv compl X (compl a b ++ Z) ∧
      Complemented.Equiv compl Y (compl b a ++ Z) :=
  Complemented.main compl_self length_compl (fun a b c _ _ _ => cube_compl a b c) h

end Chord

end Braid
