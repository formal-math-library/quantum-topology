/-
Lemmas only: pairings of the inner points of a square refined nine times.
-/
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Pairing the inner points of a refined square

A square refined nine times has the inner points `[1, 8] × [1, 8]`.  Some of them are spoken for:
the inner neighbours of single points on the four sides, at one of the places `3`, `4`, `5`, `6`
along each, and two points of each bump, the centre and one diagonal neighbour.  The others can be
paired by neighbours when, along a path through all inner points, the spoken-for points stand at
even and odd places in turn.  One of a few turned templates of bumps and a path does this for every
even choice of single points (`FloerLinks.Detection.exists_boardTemplate`).

## Main definitions and results

* `FloerLinks.Detection.HasMates`: a set of points paired by neighbours.
* `FloerLinks.Detection.hasMates_of_alternates`: pairing along a path.
* `FloerLinks.Detection.BoardTemplate`, `exists_boardTemplate`: the templates suffice.
-/

namespace FloerLinks.Detection

/-- A set is paired by a relation: a fixed-point-free involution moves each point to a related
one of the set. -/
def HasMates {α : Type*} (R : α → α → Prop) (s : Set α) : Prop :=
  ∃ m : α → α, ∀ p ∈ s, m p ∈ s ∧ m (m p) = p ∧ R p (m p) ∧ m p ≠ p

/-- Disjoint paired sets make a paired set. -/
theorem HasMates.union {α : Type*} {R : α → α → Prop} {s t : Set α} (hs : HasMates R s)
    (ht : HasMates R t) (hd : Disjoint s t) : HasMates R (s ∪ t) := by
  classical
  obtain ⟨m, hm⟩ := hs
  obtain ⟨m', hm'⟩ := ht
  refine ⟨fun p => if p ∈ s then m p else m' p, ?_⟩
  rintro p (hp | hp)
  · simp only [if_pos hp, if_pos (hm p hp).1]
    exact ⟨.inl (hm p hp).1, (hm p hp).2⟩
  · simp only [if_neg (hd.notMem_of_mem_right hp), if_neg (hd.notMem_of_mem_right (hm' p hp).1)]
    exact ⟨.inr (hm' p hp).1, (hm' p hp).2⟩

/-- The image of a paired set is paired. -/
theorem HasMates.imageOn {α β : Type*} {R : α → α → Prop} {R' : β → β → Prop} {s : Set α}
    (h : HasMates R s) {f : α → β} (hf : Set.InjOn f s)
    (hR : ∀ a ∈ s, ∀ b ∈ s, R a b → R' (f a) (f b)) : HasMates R' (f '' s) := by
  classical
  obtain ⟨m, hm⟩ := h
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, -⟩
  · exact ⟨id, by simp⟩
  have : Nonempty α := ⟨a₀⟩
  refine ⟨fun y => f (m (Function.invFunOn f s y)), ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hm a ha
  simp only [hf.leftInvOn_invFunOn ha, hf.leftInvOn_invFunOn h₁, h₂]
  exact ⟨⟨_, h₁, rfl⟩, trivial, hR a ha _ h₁ h₃, fun e => h₄ (hf h₁ ha e)⟩

/-- Two related points are paired. -/
theorem hasMates_pair {α : Type*} {R : α → α → Prop} {a b : α} (hne : a ≠ b) (hab : R a b)
    (hba : R b a) : HasMates R {a, b} := by
  classical
  refine ⟨fun p => if p = a then b else a, ?_⟩
  rintro p (rfl | rfl) <;> simp [hne, hne.symm, hab, hba]

/-- Points of a plane grid next to each other. -/
def IsGridStep (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨ (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1))

instance (p q : ℕ × ℕ) : Decidable (IsGridStep p q) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- A step can be read backwards. -/
theorem IsGridStep.symm {p q : ℕ × ℕ} (h : IsGridStep p q) : IsGridStep q p := by
  simp only [IsGridStep] at h ⊢
  omega

/-- The places of the listed points are distinct, even and odd in turn, and evenly many. -/
def Alternates {α : Type*} (idx : α → ℕ) (l : List α) : Prop :=
  l.length % 2 = 0 ∧ (∀ p ∈ l, idx p % 2 = (l.countP fun q => idx q < idx p) % 2) ∧
    (l.map idx).Nodup

instance {α : Type*} (idx : α → ℕ) (l : List α) : Decidable (Alternates idx l) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Going one place on counts the point standing there. -/
theorem countP_lt_succ {l : List ℕ} (hl : l.Nodup) (i : ℕ) :
    l.countP (fun q => q < i + 1) = l.countP (fun q => q < i) + if i ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    simp only [List.countP_cons, ih hl, decide_eq_true_eq, List.mem_cons]
    rcases lt_trichotomy a i with h | rfl | h
    · simp [h, h.ne', show a < i + 1 by omega]; omega
    · simp [ha]
    · simp [h.ne, show ¬a < i by omega, show ¬a < i + 1 by omega]

/-- **Pairing along a path.**  If the listed points stand at even and odd places in turn, the
others are paired with their neighbours on the path. -/
theorem hasMates_of_alternates {α : Type*} {R : α → α → Prop} {B : Set α} (N : ℕ) (hN : N % 2 = 0)
    (idx : α → ℕ) (pt : ℕ → α) (hidx : ∀ p ∈ B, idx p < N ∧ pt (idx p) = p)
    (hpt : ∀ i < N, pt i ∈ B ∧ idx (pt i) = i)
    (hstep : ∀ i, i + 1 < N → R (pt i) (pt (i + 1)) ∧ R (pt (i + 1)) (pt i)) {l : List α}
    (hl : ∀ p ∈ l, p ∈ B) (h : Alternates idx l) :
    HasMates R (B \ {p | p ∈ l}) := by
  obtain ⟨hlen, hpar, hnd⟩ := h
  set c : ℕ → ℕ := fun i => (l.map idx).countP fun q => q < i with hc
  have hsucc : ∀ i, c (i + 1) = c i + if i ∈ l.map idx then 1 else 0 := countP_lt_succ hnd
  have hmem : ∀ i, i ∈ l.map idx → i % 2 = c i % 2 := by
    intro i hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
    rw [hpar p hp, hc]
    simp only [List.countP_map, Function.comp_def]
  have hfree : ∀ p ∈ B, (p ∈ l ↔ idx p ∈ l.map idx) := fun p hp =>
    ⟨List.mem_map_of_mem, fun h => by
      obtain ⟨q, hq, he⟩ := List.mem_map.1 h
      rwa [← (hidx p hp).2, ← he, (hidx q (hl q hq)).2]⟩
  have htot : c N = (l.map idx).length := List.countP_eq_length.2 fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    simpa using (hidx p (hl p hp)).1
  refine ⟨fun p => if (idx p + c (idx p)) % 2 = 0 then pt (idx p + 1) else pt (idx p - 1), ?_⟩
  rintro p ⟨hp, hpl⟩
  obtain ⟨hiN, hpi⟩ := hidx p hp
  have hni : idx p ∉ l.map idx := fun h => hpl ((hfree p hp).2 h)
  have hs : c (idx p + 1) = c (idx p) := by simp [hsucc, hni]
  by_cases hev : (idx p + c (idx p)) % 2 = 0
  · have hlast : idx p + 1 < N := by
      by_contra hge
      have : idx p + 1 = N := by omega
      rw [this, htot, List.length_map] at hs
      omega
    have hn : idx p + 1 ∉ l.map idx := fun h => by have := hmem _ h; omega
    obtain ⟨hB, hi⟩ := hpt _ hlast
    simp only [if_pos hev]
    refine ⟨⟨hB, fun h => hn (hi ▸ (hfree _ hB).1 h)⟩, ?_, ?_, fun e => ?_⟩
    · simp [hi, hs, show (idx p + 1 + c (idx p)) % 2 ≠ 0 by omega, hpi]
    · simpa [hpi] using (hstep _ hlast).1
    · have := congrArg idx e
      omega
  · obtain ⟨i, hi⟩ : ∃ i, idx p = i + 1 := ⟨idx p - 1, by
      rcases Nat.eq_zero_or_pos (idx p) with h0 | h0
      · simp [hc, h0] at hev
      · omega⟩
    rw [hi] at hev hiN hni hpi
    have hn : i ∉ l.map idx := fun h => by
      have := hmem _ h
      have := hsucc i
      rw [if_pos h] at this
      omega
    have hprev : c (i + 1) = c i := by simp [hsucc, hn]
    obtain ⟨hB, hi'⟩ := hpt i (by omega)
    simp only [hi, if_neg hev, show i + 1 - 1 = i from rfl]
    refine ⟨⟨hB, fun h => hn (hi' ▸ (hfree _ hB).1 h)⟩, ?_, ?_, fun e => ?_⟩
    · simp [hi', show (i + c i) % 2 = 0 by omega, hpi]
    · simpa [hpi] using (hstep _ hiN).2
    · have := congrArg idx e
      omega

/-- The place of an inner point on a path that runs along the bottom row and back in columns. -/
def serpentineIndex (p : ℕ × ℕ) : ℕ :=
  if p.2 = 1 then p.1 - 1
  else 8 + (8 - p.1) * 7 + if (8 - p.1) % 2 = 0 then p.2 - 2 else 8 - p.2

/-- The point at a place of the path in columns. -/
def serpentinePoint (i : ℕ) : ℕ × ℕ :=
  if i < 8 then (i + 1, 1)
  else (8 - (i - 8) / 7, if (i - 8) / 7 % 2 = 0 then 2 + (i - 8) % 7 else 8 - (i - 8) % 7)

/-- The place of an inner point on the path that winds inwards. -/
def spiralIndex (p : ℕ × ℕ) : ℕ :=
  let L := min (min (p.1 - 1) (p.2 - 1)) (min (8 - p.1) (8 - p.2))
  let m := 7 - 2 * L
  64 - (m + 1) * (m + 1) +
    if p.2 = L + 1 then p.1 - (L + 1)
    else if p.1 = 8 - L then m + (p.2 - (L + 1))
    else if p.2 = 8 - L then 2 * m + (8 - L - p.1)
    else 3 * m + (8 - L - p.2)

/-- The point at a place of the path that winds inwards. -/
def spiralPoint (i : ℕ) : ℕ × ℕ :=
  let L := if i < 28 then 0 else if i < 48 then 1 else if i < 60 then 2 else 3
  let m := 7 - 2 * L
  let o := i - (64 - (m + 1) * (m + 1))
  if o < m then (L + 1 + o, L + 1)
  else if o < 2 * m then (8 - L, L + 1 + (o - m))
  else if o < 3 * m then (8 - L - (o - 2 * m), 8 - L)
  else (L + 1, 8 - L - (o - 3 * m))

/-- A symmetry of the square of side nine: whether the coordinates are exchanged, and which are
read backwards afterwards. -/
abbrev SquareSym := Bool × Bool × Bool

/-- The image of a point. -/
def SquareSym.apply (g : SquareSym) (p : ℕ × ℕ) : ℕ × ℕ :=
  let q := if g.1 then (p.2, p.1) else p
  (if g.2.1 then 9 - q.1 else q.1, if g.2.2 then 9 - q.2 else q.2)

/-- The point with the given image. -/
def SquareSym.unapply (g : SquareSym) (p : ℕ × ℕ) : ℕ × ℕ :=
  let q := (if g.2.1 then 9 - p.1 else p.1, if g.2.2 then 9 - p.2 else p.2)
  if g.1 then (q.2, q.1) else q

/-- A quarter turn of the square. -/
def turnPoint (p : ℕ × ℕ) : ℕ × ℕ := (9 - p.2, p.1)

/-- A path through the inner points with bumps, each given by its centre and one diagonal
neighbour, and pairs of neighbours set aside. -/
structure BoardTemplate where
  /-- Whether the path winds inwards. -/
  spiral : Bool
  /-- The symmetry applied to the path. -/
  sym : SquareSym
  /-- The bumps. -/
  bumps : List ((ℕ × ℕ) × (ℕ × ℕ))
  /-- The pairs set aside. -/
  dominoes : List ((ℕ × ℕ) × (ℕ × ℕ))

namespace BoardTemplate

variable (T : BoardTemplate)

/-- The place of a point on the path. -/
def index (p : ℕ × ℕ) : ℕ :=
  if T.spiral then spiralIndex (T.sym.unapply p) else serpentineIndex (T.sym.unapply p)

/-- The point at a place of the path. -/
def point (i : ℕ) : ℕ × ℕ :=
  T.sym.apply (if T.spiral then spiralPoint i else serpentinePoint i)

/-- The template turned a quarter. -/
def turn : BoardTemplate where
  spiral := T.spiral
  sym := (!T.sym.1, !T.sym.2.2, T.sym.2.1)
  bumps := T.bumps.map (Prod.map turnPoint turnPoint)
  dominoes := T.dominoes.map (Prod.map turnPoint turnPoint)

/-- The points of the bumps and of the pairs set aside. -/
def extra : List (ℕ × ℕ) :=
  (T.bumps ++ T.dominoes).flatMap fun b => [b.1, b.2]

/-- The bumps lie two steps inside, away from each other, and the pairs set aside are neighbours
inside. -/
def IsSound : Prop :=
  (∀ b ∈ T.bumps, 3 ≤ b.1.1 ∧ b.1.1 ≤ 6 ∧ 3 ≤ b.1.2 ∧ b.1.2 ≤ 6 ∧
      (b.2.1 + 1 = b.1.1 ∨ b.2.1 = b.1.1 + 1) ∧ (b.2.2 + 1 = b.1.2 ∨ b.2.2 = b.1.2 + 1)) ∧
    (∀ b ∈ T.dominoes, IsGridStep b.1 b.2 ∧
      1 ≤ b.1.1 ∧ b.1.1 ≤ 8 ∧ 1 ≤ b.1.2 ∧ b.1.2 ≤ 8 ∧
      1 ≤ b.2.1 ∧ b.2.1 ≤ 8 ∧ 1 ≤ b.2.2 ∧ b.2.2 ≤ 8) ∧
    T.bumps.Pairwise fun b b' => b.1.1 + 3 ≤ b'.1.1 ∨ b'.1.1 + 3 ≤ b.1.1 ∨
      b.1.2 + 3 ≤ b'.1.2 ∨ b'.1.2 + 3 ≤ b.1.2

instance : Decidable T.IsSound := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end BoardTemplate

/-- The inner neighbour of the point at place `x` of a side, the sides counted round from the
bottom one. -/
def sideInward : Fin 4 → ℕ → ℕ × ℕ
  | 0, x => (x, 1)
  | 1, x => (8, x)
  | 2, x => (9 - x, 8)
  | 3, x => (1, 9 - x)

/-- The places that single points take on a side: none, `3`, `4`, `5` or `6`. -/
def singlePoints (d : Fin 4 → Option (Fin 4)) : List (ℕ × ℕ) :=
  (List.finRange 4).flatMap fun i => ((d i).map fun v : Fin 4 => sideInward i (3 + v.1)).toList

/-- Templates up to quarter turns, found by computer search. -/
def baseTemplates : List BoardTemplate :=
  [⟨false, (false, false, false), [((3, 3), (2, 2))], [((3, 1), (3, 2))]⟩,
    ⟨true, (false, false, false), [], [((6, 7), (6, 8))]⟩,
    ⟨false, (false, false, false), [((3, 4), (2, 3))], [((1, 2), (2, 2))]⟩,
    ⟨false, (false, false, false), [], []⟩,
    ⟨false, (false, false, true), [], []⟩,
    ⟨false, (false, true, false), [((3, 6), (2, 7)), ((6, 5), (7, 4))],
      [((2, 1), (2, 2)), ((8, 7), (8, 8)), ((6, 1), (6, 2))]⟩]

/-- The templates. -/
def boardTemplates : List BoardTemplate :=
  baseTemplates.flatMap fun T => [T, T.turn, T.turn.turn, T.turn.turn.turn]

/-- **The templates suffice.**  For every even choice of single points one of them leaves the other
inner points paired along its path. -/
theorem exists_boardTemplate_aux : ∀ a b c e : Option (Fin 4),
    (singlePoints ![a, b, c, e]).length % 2 = 0 → ∃ T ∈ boardTemplates, T.IsSound ∧
      Alternates T.index (singlePoints ![a, b, c, e] ++ T.extra) := by
  decide +kernel

/-- For every even choice of single points a template fits. -/
theorem exists_boardTemplate (d : Fin 4 → Option (Fin 4))
    (h : (singlePoints d).length % 2 = 0) : ∃ T ∈ boardTemplates, T.IsSound ∧
      Alternates T.index (singlePoints d ++ T.extra) := by
  have e : d = ![d 0, d 1, d 2, d 3] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at h ⊢
  exact exists_boardTemplate_aux _ _ _ _ h

/-- The template of a path alone. -/
def bareTemplate (s : Bool) (g : SquareSym) : BoardTemplate := ⟨s, g, [], []⟩

/-- Every inner point is on both paths, in every position. -/
theorem point_index_aux : ∀ s : Bool, ∀ g : SquareSym, ∀ x < 9, ∀ y < 9, x = 0 ∨ y = 0 ∨
    (bareTemplate s g).index (x, y) < 64 ∧
      (bareTemplate s g).point ((bareTemplate s g).index (x, y)) = (x, y) := by
  decide +kernel

/-- The paths stay inside and pass every place once. -/
theorem index_point_aux : ∀ s : Bool, ∀ g : SquareSym, ∀ i < 64,
    1 ≤ ((bareTemplate s g).point i).1 ∧ ((bareTemplate s g).point i).1 ≤ 8 ∧
      1 ≤ ((bareTemplate s g).point i).2 ∧ ((bareTemplate s g).point i).2 ≤ 8 ∧
      (bareTemplate s g).index ((bareTemplate s g).point i) = i := by
  decide +kernel

/-- The paths go on by steps to neighbours. -/
theorem point_step_aux : ∀ s : Bool, ∀ g : SquareSym, ∀ i < 63,
    IsGridStep ((bareTemplate s g).point i) ((bareTemplate s g).point (i + 1)) := by
  decide +kernel

/-- The inner points. -/
def boardPoints : Set (ℕ × ℕ) := {p | 1 ≤ p.1 ∧ p.1 ≤ 8 ∧ 1 ≤ p.2 ∧ p.2 ≤ 8}

/-- A template pairs the inner points that are neither singles nor its own. -/
theorem BoardTemplate.hasMates (T : BoardTemplate) (hT : T.IsSound) {l : List (ℕ × ℕ)}
    (hl : ∀ p ∈ l, p ∈ boardPoints) (h : Alternates T.index (l ++ T.extra)) :
    HasMates IsGridStep (boardPoints \ {p | p ∈ l ++ T.extra}) := by
  obtain ⟨hb, hd, -⟩ := hT
  refine hasMates_of_alternates 64 rfl T.index T.point
    (fun p hp => (point_index_aux T.spiral T.sym p.1 (Nat.lt_succ_of_le hp.2.1) p.2
      (Nat.lt_succ_of_le hp.2.2.2)).resolve_left (Nat.one_le_iff_ne_zero.1 hp.1)
        |>.resolve_left (Nat.one_le_iff_ne_zero.1 hp.2.2.1))
    (fun i hi => ?_) (fun i hi => ?_) ?_ h
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := index_point_aux T.spiral T.sym i hi
    exact ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩
  · exact ⟨point_step_aux T.spiral T.sym i (by omega),
      (point_step_aux T.spiral T.sym i (by omega)).symm⟩
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · exact hl p hp
  obtain ⟨b, hmem, hp⟩ := List.mem_flatMap.1 hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases List.mem_append.1 hmem with hm | hm
  · have := hb b hm
    rcases hp with rfl | rfl <;> simp only [boardPoints, Set.mem_ofPred_eq] <;> omega
  · obtain ⟨-, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hd b hm
    rcases hp with rfl | rfl
    exacts [⟨h₁, h₂, h₃, h₄⟩, ⟨h₅, h₆, h₇, h₈⟩]

end FloerLinks.Detection
