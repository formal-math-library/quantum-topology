import Canon.Lemmas.GaussDiagram.Goussarov.Word
import Mathlib.Data.List.Shortlex

/-!
# Moving an arrow over a double point

The end of an arrow in front of the left end of a chord is moved past it, by sliding the other
strand of the crossing over or under the double point: two arrows are created.  A profile of the
intervals in front of the left ends of the chords goes down in the lexicographic order, and it is
unchanged when arrows are turned round.

## Main definitions

* `GaussWord.finger`: the word after the slide.
* `GaussWord.profile`: for each end of a chord, the numbers of right and left ends of arrows just
  before it, counted only before left ends of chords.
-/

namespace GaussWord

/-- The common sign of the new arrow met first on the sliding strand. -/
def fingerSign (x y : Pt) : ℤˣ := if x.kind = some true then y.sign else -y.sign

/-- The points that replace a point when the end `x` of an arrow slides past the double point
`y`, with the names `b₁`, `b₂` of the two new arrows. -/
def expand (b₁ b₂ : ℕ) (x y p : Pt) : List Pt :=
  if p.name = x.name then
    [⟨b₁, x.kind.map (!·), fingerSign x y⟩, p, ⟨b₂, x.kind.map (!·), -fingerSign x y⟩]
  else if p.name = y.name then
    if fingerSign x y = -x.sign then
      [⟨b₁, x.kind, fingerSign x y⟩, p, ⟨b₂, x.kind, -fingerSign x y⟩]
    else [⟨b₂, x.kind, -fingerSign x y⟩, p, ⟨b₁, x.kind, fingerSign x y⟩]
  else [p]

/-- The word after the end `x` of an arrow, just before the left end `y` of a chord in
`pre ++ x :: y :: post`, has been slid past the double point. -/
def finger (b₁ b₂ : ℕ) (q : List Pt × Pt × Pt × List Pt) : List Pt :=
  q.1.flatMap (expand b₁ b₂ q.2.1 q.2.2.1) ++
    q.2.2.1 :: q.2.1 :: q.2.2.2.flatMap (expand b₁ b₂ q.2.1 q.2.2.1)

variable {b₁ b₂ : ℕ} {x y : Pt}

/-- A point of another arrow or chord is kept as it is by the slide. -/
theorem expand_of_ne {p : Pt} (hx : p.name ≠ x.name) (hy : p.name ≠ y.name) :
    expand b₁ b₂ x y p = [p] := by
  simp [expand, hx, hy]

/-- The slide only adds ends of the two new arrows, heads or tails. -/
theorem mem_expand {p z : Pt} (h : z ∈ expand b₁ b₂ x y p) :
    z = p ∨ ((z.name = b₁ ∨ z.name = b₂) ∧ (z.kind = x.kind ∨ z.kind = x.kind.map (!·))) := by
  unfold expand at h
  split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
    aesop

/-- The slide keeps every point. -/
theorem self_mem_expand (p : Pt) : p ∈ expand b₁ b₂ x y p := by
  unfold expand
  split_ifs <;> simp

/-- The slide does not change the points of an old name. -/
theorem filter_expand {p : Pt} {a : ℕ} (h₁ : a ≠ b₁) (h₂ : a ≠ b₂) :
    (expand b₁ b₂ x y p).filter (fun z => z.name = a) = [p].filter fun z => z.name = a := by
  unfold expand
  split_ifs <;> simp [List.filter_cons, h₁.symm, h₂.symm]

/-- The slide of a stretch does not change the points of an old name. -/
theorem filter_flatMap_expand (l : List Pt) {a : ℕ} (h₁ : a ≠ b₁) (h₂ : a ≠ b₂) :
    (l.flatMap (expand b₁ b₂ x y)).filter (fun z => z.name = a) =
      l.filter fun z => z.name = a := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, List.filter_append, filter_expand h₁ h₂, ih, ← List.filter_append,
      List.singleton_append]

/-- Deleting other arrows commutes with the slide at one point. -/
theorem drop_expand {T : Finset ℕ} {p : Pt} (hx : x.name ∉ T) (hy : y.name ∉ T)
    (h₁ : b₁ ∉ T) (h₂ : b₂ ∉ T) :
    drop (expand b₁ b₂ x y p) T = if p.name ∈ T then [] else expand b₁ b₂ x y p := by
  unfold expand
  split_ifs <;> simp_all [drop]

/-- Deleting other arrows commutes with the slide of a stretch. -/
theorem drop_flatMap_expand (l : List Pt) {T : Finset ℕ} (hx : x.name ∉ T) (hy : y.name ∉ T)
    (h₁ : b₁ ∉ T) (h₂ : b₂ ∉ T) :
    drop (l.flatMap (expand b₁ b₂ x y)) T = (drop l T).flatMap (expand b₁ b₂ x y) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.flatMap_cons, drop_append, ih, drop_expand hx hy h₁ h₂]
    by_cases h : p.name ∈ T
    · simp [h, drop_cons_of_mem]
    · simp [h, drop_cons_of_not_mem]

/-- Deleting other arrows commutes with the slide. -/
theorem drop_finger {pre post : List Pt} {T : Finset ℕ} (hx : x.name ∉ T) (hy : y.name ∉ T)
    (h₁ : b₁ ∉ T) (h₂ : b₂ ∉ T) :
    drop (finger b₁ b₂ (pre, x, y, post)) T =
      finger b₁ b₂ (drop pre T, x, y, drop post T) := by
  simp only [finger, drop_append, drop_flatMap_expand _ hx hy h₁ h₂,
    drop_cons_of_not_mem _ _ hy, drop_cons_of_not_mem _ _ hx]

/-- Without the three arrows at the double point, the slide is invisible. -/
theorem drop_finger_all {pre post : List Pt} {T : Finset ℕ} (hx : x.name ∈ T)
    (h₁ : b₁ ∈ T) (h₂ : b₂ ∈ T) (hy : y.name ∉ T) :
    drop (finger b₁ b₂ (pre, x, y, post)) T = drop (pre ++ x :: y :: post) T := by
  have h : ∀ p, drop (expand b₁ b₂ x y p) T = drop [p] T := fun p => by
    unfold expand
    split_ifs <;> simp [drop, List.filter_cons, h₁, h₂]
  have hl : ∀ l : List Pt, drop (l.flatMap (expand b₁ b₂ x y)) T = drop l T := fun l => by
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.flatMap_cons, drop_append, ih, h, ← drop_append,
        List.singleton_append]
  simp only [finger, drop_append, hl, drop_cons_of_not_mem _ _ hy, drop_cons_of_mem _ _ hx]

/-- The slide keeps the names of the chords. -/
theorem chd_finger {pre post : List Pt} (hx : x.kind ≠ none) :
    chd (finger b₁ b₂ (pre, x, y, post)) = chd (pre ++ x :: y :: post) := by
  ext a
  simp only [mem_chd, finger, List.mem_append, List.mem_cons, List.mem_flatMap]
  constructor
  · rintro ⟨z, (⟨p, hp, hz⟩ | rfl | rfl | ⟨p, hp, hz⟩), hk, rfl⟩
    · rcases mem_expand hz with rfl | ⟨-, h⟩
      · exact ⟨z, .inl hp, hk, rfl⟩
      · simp_all
    · exact ⟨z, by simp, hk, rfl⟩
    · exact absurd hk hx
    · rcases mem_expand hz with rfl | ⟨-, h⟩
      · exact ⟨z, by simp [hp], hk, rfl⟩
      · simp_all
  · rintro ⟨z, (hz | rfl | rfl | hz), hk, rfl⟩
    · exact ⟨z, .inl ⟨z, hz, self_mem_expand z⟩, hk, rfl⟩
    · exact absurd hk hx
    · exact ⟨z, by simp, hk, rfl⟩
    · exact ⟨z, .inr (.inr (.inr ⟨z, hz, self_mem_expand z⟩)), hk, rfl⟩

/-- A list in which one point has each of two names gives the two images of these points. -/
theorem flatMap_perm_pair {α : Type*} (l : List Pt) (a c : ℕ) (hac : a ≠ c) (A C : α) :
    (l.flatMap fun p => if p.name = a then [A] else if p.name = c then [C] else []).Perm
      (List.replicate (l.filter fun p => p.name = a).length A ++
        List.replicate (l.filter fun p => p.name = c).length C) := by
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases ha : p.name = a
    · simp [ha, hac, List.replicate_succ, ih]
    · by_cases hc : p.name = c
      · simp only [List.flatMap_cons, hc, if_true, List.filter_cons,
          decide_true, List.length_cons, List.replicate_succ]
        simpa [hac.symm] using (ih.cons C).trans List.perm_middle.symm
      · simpa [ha, hc] using ih

/-- A rearrangement of a list of two entries is that list or the reversed one. -/
theorem eq_of_perm_pair {α : Type*} {l : List α} {A C : α} (h : l.Perm [A, C]) :
    l = [A, C] ∨ l = [C, A] := by
  have := h.length_eq
  match l, this with
  | [u, v], _ =>
    have hu : u ∈ [A, C] := h.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact .inl (by simpa using h)
    · exact .inr (by simpa using h.trans (List.Perm.swap u A []))

/-- The name of the end before the double point occurs at one other point, and so does the chord,
after it. -/
theorem filter_length_one {pre post : List Pt} (hw : IsValid (pre ++ x :: y :: post))
    (hx : x.kind ≠ none) (hy : y.kind = none) :
    ((pre ++ post).filter fun p => p.name = x.name).length = 1 ∧
      ((pre ++ post).filter fun p => p.name = y.name).length = 1 := by
  have hne : y.name ≠ x.name := fun e =>
    hx ((hw.kind_none_iff (x := y) (y := x) (by simp) (by simp) e).1 hy)
  constructor
  · obtain ⟨u, v, h, -⟩ := hw x (by simp)
    have := congrArg List.length h
    simp [hne] at this ⊢
    omega
  · obtain ⟨u, v, h, -⟩ := hw y (by simp)
    have := congrArg List.length h
    simp [hne.symm] at this ⊢
    omega

/-- The slide gives a valid word. -/
theorem IsValid.finger {pre post : List Pt} (hw : IsValid (pre ++ x :: y :: post))
    (hx : x.kind ≠ none) (hy : y.kind = none) (h₁ : b₁ ∉ names (pre ++ x :: y :: post))
    (h₂ : b₂ ∉ names (pre ++ x :: y :: post)) (hb : b₁ ≠ b₂) :
    IsValid (GaussWord.finger b₁ b₂ (pre, x, y, post)) := by
  have hne : y.name ≠ x.name := fun e =>
    hx ((hw.kind_none_iff (x := y) (y := x) (by simp) (by simp) e).1 hy)
  intro z hz
  by_cases hzb : z.name = b₁ ∨ z.name = b₂
  · have hxy : x.name ≠ z.name ∧ y.name ≠ z.name := by
      constructor <;> intro e <;> rcases hzb with h | h
      · exact h₁ (h ▸ e ▸ name_mem_names (by simp))
      · exact h₂ (h ▸ e ▸ name_mem_names (by simp))
      · exact h₁ (h ▸ e ▸ name_mem_names (by simp))
      · exact h₂ (h ▸ e ▸ name_mem_names (by simp))
    obtain ⟨A, C, hs, hk, hAC⟩ : ∃ A C : Pt, A.sign = C.sign ∧ A.kind = C.kind.map (!·) ∧
        ∀ p ∈ pre ++ post, (expand b₁ b₂ x y p).filter (fun q => q.name = z.name) =
          if p.name = x.name then [A] else if p.name = y.name then [C] else [] := by
      refine ⟨⟨z.name, x.kind.map (!·), if z.name = b₁ then fingerSign x y else -fingerSign x y⟩,
        ⟨z.name, x.kind, if z.name = b₁ then fingerSign x y else -fingerSign x y⟩, rfl, rfl,
        fun p hp => ?_⟩
      have hpz : p.name ≠ z.name := by
        intro e
        have hp' : p.name ∈ names (pre ++ x :: y :: post) := by
          simp only [names_append, Finset.mem_union] at hp ⊢
          rcases List.mem_append.1 hp with hp | hp
          · exact .inl (name_mem_names hp)
          · exact .inr (name_mem_names (by simp [hp]))
        rcases hzb with h | h
        · exact h₁ (h ▸ e ▸ hp')
        · exact h₂ (h ▸ e ▸ hp')
      unfold expand
      rcases hzb with h | h
      · split_ifs <;> simp_all [hb.symm]
      · split_ifs <;> simp_all [hb.symm]
    have key : ((pre ++ post).flatMap (expand b₁ b₂ x y)).filter (fun q => q.name = z.name) =
        (pre ++ post).flatMap fun p =>
          if p.name = x.name then [A] else if p.name = y.name then [C] else [] := by
      rw [List.filter_flatMap]
      exact List.flatMap_congr hAC
    have hfilter : (GaussWord.finger b₁ b₂ (pre, x, y, post)).filter
        (fun q => q.name = z.name) =
        ((pre ++ post).flatMap (expand b₁ b₂ x y)).filter (fun q => q.name = z.name) := by
      simp [GaussWord.finger, hxy.1, hxy.2]
    obtain ⟨l₁, l₂⟩ := filter_length_one hw hx hy
    have hperm := flatMap_perm_pair (pre ++ post) x.name y.name hne.symm A C
    rw [← key, ← hfilter, l₁, l₂] at hperm
    rcases eq_of_perm_pair hperm with h | h
    · exact ⟨A, C, h, hs, hk⟩
    · exact ⟨C, A, h, hs.symm, by cases hc : C.kind <;> simp [hk, hc]⟩
  · push Not at hzb
    have hfilter : (GaussWord.finger b₁ b₂ (pre, x, y, post)).filter
        (fun q => q.name = z.name) = (pre ++ x :: y :: post).filter fun q => q.name = z.name := by
      simp only [GaussWord.finger, List.filter_append, List.filter_cons,
        filter_flatMap_expand _ hzb.1 hzb.2]
      congr 1
      by_cases h : x.name = z.name <;> by_cases h' : y.name = z.name <;>
        simp [h, h']
      exact absurd (h'.trans h.symm) hne
    have hz' : z ∈ (pre ++ x :: y :: post).filter fun q => q.name = z.name :=
      hfilter ▸ List.mem_filter.2 ⟨hz, by simp⟩
    obtain ⟨u, v, huv, h⟩ := hw z (List.mem_filter.1 hz').1
    exact ⟨u, v, hfilter.trans huv, h⟩

/-- In a valid word without leftward arrows a head follows its tail and a tail comes first. -/
theorem AllRight.mem_names_iff {pre post : List Pt} (h : AllRight (pre ++ x :: post))
    (hw : IsValid (pre ++ x :: post)) (hx : x.kind ≠ none) :
    x.name ∈ names pre ↔ x.kind = some true := by
  refine ⟨fun hmem => ?_, h pre x post rfl⟩
  by_contra hk
  obtain ⟨p, hp, hpx⟩ := mem_names.1 hmem
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hp
  obtain ⟨u, v, huv, -, hkk⟩ := hw x (by simp)
  have hlen := congrArg List.length huv
  simp [hpx] at hlen
  simp [hpx] at huv
  have hA : A.filter (fun q => q.name = x.name) = [] := List.length_eq_zero_iff.1 (by omega)
  have hB : B.filter (fun q => q.name = x.name) = [] := List.length_eq_zero_iff.1 (by omega)
  rw [hA, hB] at huv
  simp at huv
  obtain ⟨rfl, rfl, -⟩ := huv
  have hA' : p.name ∉ names A := fun hm => by
    obtain ⟨q, hq, hqx⟩ := mem_names.1 hm
    have := List.filter_eq_nil_iff.1 hA q hq
    simp [hqx, hpx] at this
  rcases hxk : x.kind with _ | _ | _
  · exact hx hxk
  · exact hA' (h A p (B ++ x :: post) (by simp) (by simp [hkk, hxk]))
  · exact hk hxk

/-- The state of the scan of a word: the names met, the numbers of right and left ends of arrows
since the last end of a chord, and the record at the ends of chords met. -/
def step (s : Finset ℕ × (ℕ × ℕ) × List (ℕ × ℕ)) (p : Pt) :
    Finset ℕ × (ℕ × ℕ) × List (ℕ × ℕ) :=
  (insert p.name s.1,
    if p.kind = none then (0, 0)
    else if p.name ∈ s.1 then (s.2.1.1 + 1, s.2.1.2) else (s.2.1.1, s.2.1.2 + 1),
    if p.kind = none then s.2.2 ++ [if p.name ∈ s.1 then (0, 0) else s.2.1] else s.2.2)

/-- The scan of a word. -/
def scan (w : List Pt) : Finset ℕ × (ℕ × ℕ) × List (ℕ × ℕ) := w.foldl step (∅, (0, 0), [])

/-- For each end of a chord in order: zero at a right end, and at a left end the numbers of right
and left ends of arrows between it and the end of a chord before it. -/
def profile (w : List Pt) : List (ℕ × ℕ) := (scan w).2.2

/-- The scan of a word with one more point is one more step. -/
theorem scan_append_singleton (w : List Pt) (p : Pt) : scan (w ++ [p]) = step (scan w) p := by
  simp [scan]

/-- The scan records the names met. -/
theorem scan_names (w : List Pt) : (scan w).1 = names w := by
  induction w using List.reverseRecOn with
  | nil => simp [scan, names]
  | append_singleton l p ih =>
    rw [scan_append_singleton, names_append]
    ext a
    simp [step, ih, names]

/-- The record only grows, by one entry at each end of a chord. -/
theorem foldl_step_prefix (l : List Pt) : ∀ s, ∃ t : List (ℕ × ℕ),
    (l.foldl step s).2.2 = s.2.2 ++ t ∧ t.length = (l.filter fun p => p.kind.isNone).length := by
  induction l with
  | nil => exact fun s => ⟨[], by simp⟩
  | cons p l ih =>
    intro s
    obtain ⟨t, ht, hl⟩ := ih (step s p)
    by_cases h : p.kind = none
    · exact ⟨(if p.name ∈ s.1 then (0, 0) else s.2.1) :: t,
        by rw [List.foldl_cons, ht]; simp [step, h], by simp [h, hl]⟩
    · exact ⟨t, by rw [List.foldl_cons, ht]; simp [step, h], by simp [h, hl]⟩

/-- The scan uses only names and whether a point is the end of a chord. -/
theorem scan_map (f : Pt → Pt) (hn : ∀ p, (f p).name = p.name)
    (hk : ∀ p, (f p).kind = none ↔ p.kind = none) (w : List Pt) : scan (w.map f) = scan w := by
  have : ∀ s p, step s (f p) = step s p := fun s p => by simp [step, hn, hk]
  simp [scan, List.foldl_map, this]

/-- Turning an arrow round does not change the profile. -/
theorem profile_flip (a : ℕ) (w : List Pt) : profile (flip a w) = profile w := by
  rw [profile, profile, flip, scan_map _ (flipPt_name a) (flipPt_kind_none_iff a)]

/-- No ends of arrows stand just before a left end of a chord without prohibited pair. -/
theorem scan_snd_fst_zero_or {w : List Pt} (h : ¬ Pair w) {z : Pt} (hz : z.kind = none)
    (hn : z.name ∉ names w) (hp : ¬ Pair (w ++ [z])) : (scan w).2.1 = (0, 0) := by
  rcases List.eq_nil_or_concat w with rfl | ⟨u, p, rfl⟩
  · simp [scan]
  · rw [List.concat_eq_append] at *
    rw [scan_append_singleton]
    by_cases hpk : p.kind = none
    · simp [step, hpk]
    · refine absurd ⟨u, p, z, [], by simp, hpk, hz, ?_⟩ hp
      simp only [names_append, Finset.mem_union] at hn
      exact fun e => hn (.inl e)

/-- The comparison of the scans before the double point: when the slide and some deletions are
applied to a stretch without prohibited pairs, the record is the same and no right ends are
added. -/
theorem scan_expand_le {U : Finset ℕ} :
    ∀ pre : List Pt, ¬ Pair pre → y.name ∉ names pre →
      (∀ p ∈ pre, p.name = x.name → p.kind ≠ none) →
      (pre.filter fun p => p.name = x.name).length ≤ 1 →
      b₁ ∉ names pre → b₂ ∉ names pre → b₁ ≠ b₂ → b₁ ≠ x.name → b₂ ≠ x.name → x.kind ≠ none →
      U ⊆ {x.name, b₁, b₂} →
      (scan (drop (pre.flatMap (expand b₁ b₂ x y)) U)).2.2 = (scan pre).2.2 ∧
        (scan (drop (pre.flatMap (expand b₁ b₂ x y)) U)).2.1.1 ≤ (scan pre).2.1.1 ∧
        ((scan pre).2.1 = (0, 0) →
          (scan (drop (pre.flatMap (expand b₁ b₂ x y)) U)).2.1 = (0, 0)) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil => simp [scan, drop]
  | append_singleton l p ih =>
    intro hP hy hxk hone h₁ h₂ hb hbx₁ hbx₂ hxn hU
    simp only [names_append, Finset.mem_union, not_or] at hy h₁ h₂
    have hxk' : ∀ q ∈ l, q.name = x.name → q.kind ≠ none := fun q hq => hxk q (by simp [hq])
    have hone' : (l.filter fun q => q.name = x.name).length ≤ 1 := by
      simp [List.filter_cons] at hone; omega
    obtain ⟨e₁, e₂, e₃⟩ :=
      ih (fun h => hP (h.append_right _)) hy.1 hxk' hone' h₁.1 h₂.1 hb hbx₁ hbx₂ hxn hU
    rw [List.flatMap_append, List.flatMap_singleton, drop_append, scan_append_singleton]
    set l' := drop (l.flatMap (expand b₁ b₂ x y)) U with hl'
    have hnames : ∀ a, a ∈ names l' → a ∈ names l ∨ a = b₁ ∨ a = b₂ := by
      intro a ha
      rw [hl', names_drop, Finset.mem_sdiff] at ha
      obtain ⟨z, hz, rfl⟩ := mem_names.1 ha.1
      obtain ⟨r, hr, hz⟩ := List.mem_flatMap.1 hz
      rcases mem_expand hz with rfl | ⟨h, -⟩
      · exact .inl (name_mem_names hr)
      · exact .inr h
    by_cases hpx : p.name = x.name
    · have hunseen : x.name ∉ names l := fun h => by
        obtain ⟨r, hr, hrx⟩ := mem_names.1 h
        simp [hpx] at hone
        exact hone r hr hrx
      have hxl : x.name ∉ names l' := fun h => by
        rcases hnames _ h with h | h | h
        · exact hunseen h
        · exact hbx₁ h.symm
        · exact hbx₂ h.symm
      have hbl : ∀ b, b = b₁ ∨ b = b₂ → b ∉ names l' := by
        intro b hbb h
        rw [hl', names_drop, Finset.mem_sdiff] at h
        obtain ⟨z, hz, rfl⟩ := mem_names.1 h.1
        obtain ⟨r, hr, hz⟩ := List.mem_flatMap.1 hz
        have hrl := name_mem_names hr
        have : r.name ≠ x.name := fun e => hunseen (e ▸ hrl)
        rw [expand_of_ne this (fun e => hy.1 (e ▸ hrl)), List.mem_singleton] at hz
        subst hz
        rcases hbb with e | e
        · exact h₁.1 (e ▸ hrl)
        · exact h₂.1 (e ▸ hrl)
      have hk := hxk p (by simp) hpx
      have hzk : x.kind.map (!·) ≠ none := by simp [hxn]
      have hb1 := hbl b₁ (.inl rfl)
      have hb2 := hbl b₂ (.inr rfl)
      have hpl : p.name ∉ (scan l).1 := by rw [scan_names, hpx]; exact hunseen
      have hfold : ∀ L : List Pt, (∀ r ∈ L, r.kind ≠ none) →
          (∀ r ∈ L, r.name ∉ names l') → (L.map Pt.name).Nodup →
          (scan (l' ++ L)).2.2 = (scan l').2.2 ∧
            (scan (l' ++ L)).2.1.1 = (scan l').2.1.1 := by
        intro L
        induction L using List.reverseRecOn with
        | nil => simp
        | append_singleton L r ihL =>
          intro hkL hnL hnd
          rw [List.map_append, List.nodup_append] at hnd
          obtain ⟨a1, a2⟩ := ihL (fun q hq => hkL q (by simp [hq]))
            (fun q hq => hnL q (by simp [hq])) hnd.1
          have hr : r.name ∉ (scan (l' ++ L)).1 := by
            rw [scan_names, names_append, Finset.mem_union, not_or]
            refine ⟨hnL r (by simp), fun h => ?_⟩
            exact hnd.2.2 r.name (by simpa [names] using h) r.name (by simp) rfl
          rw [← List.append_assoc, scan_append_singleton]
          simp [step, hkL r (by simp), hr, a1, a2]
      have hL := hfold (drop (expand b₁ b₂ x y p) U)
        (fun r hr => by
          obtain ⟨hr, -⟩ := mem_drop.1 hr
          rcases mem_expand hr with rfl | ⟨-, h | h⟩
          · exact hk
          · exact h ▸ hxn
          · exact h ▸ hzk)
        (fun r hr => by
          obtain ⟨hr, -⟩ := mem_drop.1 hr
          rcases mem_expand hr with rfl | ⟨h | h, -⟩
          · exact hpx ▸ hxl
          · exact h ▸ hb1
          · exact h ▸ hb2)
        (by
          refine List.Nodup.sublist (List.filter_sublist.map _) ?_
          simp [expand, hpx, hbx₁, hbx₂.symm, hb])
      refine ⟨?_, ?_, ?_⟩
      · rw [hL.1, e₁]; simp [step, hk]
      · rw [hL.2]; simpa [step, hk, hpl] using e₂
      · simp [step, hk, hpl]
    · have hpy : p.name ≠ y.name := fun e => hy.2 (by simp [names, e])
      have hpU : p.name ∉ U := fun h => by
        have := hU h
        simp only [Finset.mem_insert, Finset.mem_singleton, hpx, false_or] at this
        rcases this with e | e
        · exact h₁.2 (by simp [names, e])
        · exact h₂.2 (by simp [names, e])
      rw [expand_of_ne hpx hpy, drop_cons_of_not_mem _ _ hpU, show drop [] U = [] from rfl,
        scan_append_singleton]
      have hseen : p.name ∈ (scan l').1 ↔ p.name ∈ (scan l).1 := by
        rw [scan_names, scan_names]
        constructor
        · intro h
          rcases hnames _ h with h | h | h
          · exact h
          · exact absurd (by simp [names, h]) h₁.2
          · exact absurd (by simp [names, h]) h₂.2
        · intro h
          obtain ⟨r, hr, hrp⟩ := mem_names.1 h
          refine mem_names.2 ⟨r, mem_drop.2 ⟨List.mem_flatMap.2 ⟨r, hr, self_mem_expand r⟩, ?_⟩,
            hrp⟩
          rw [hrp]; exact hpU
      by_cases hk : p.kind = none
      · refine ⟨?_, by simp [step, hk], by simp [step, hk]⟩
        by_cases hs : p.name ∈ (scan l).1
        · simp [step, hk, e₁, hs, hseen.2 hs]
        · have h0 := scan_snd_fst_zero_or (fun h => hP (h.append_right _)) hk
            (scan_names l ▸ hs) hP
          have hs' : p.name ∉ (scan l').1 := fun h => hs (hseen.1 h)
          simp [step, hk, e₁, hs, hs', h0, e₃ h0]
      · refine ⟨by simp [step, hk, e₁], ?_, ?_⟩
        · by_cases hs : p.name ∈ (scan l).1
          · simp [step, hk, hs, hseen.2 hs, e₂]
          · simp [step, hk, hs, mt hseen.1 hs, e₂]
        · by_cases hs : p.name ∈ (scan l).1 <;> simp [step, hk, hs]

/-- The slide and the deletion of arrows keep the ends of chords. -/
theorem isNone_filter_drop_expand {U : Finset ℕ} (hx : x.kind ≠ none) (l : List Pt)
    (hl : ∀ p ∈ l, p.kind = none → p.name ∉ U) :
    ((drop (l.flatMap (expand b₁ b₂ x y)) U).filter fun p => p.kind.isNone).length =
      (l.filter fun p => p.kind.isNone).length := by
  have hexp : ∀ p, (expand b₁ b₂ x y p).filter (fun q => q.kind.isNone) =
      [p].filter fun q => q.kind.isNone := fun p => by
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hx
    unfold expand
    split_ifs <;> simp [List.filter_cons, hc]
  rw [drop, List.filter_comm, List.filter_flatMap, List.flatMap_congr fun p _ => hexp p,
    ← List.filter_flatMap, List.flatMap_singleton', List.filter_eq_self.2]
  intro p hp
  obtain ⟨hp, hk⟩ := List.mem_filter.1 hp
  simpa using hl p hp (by simpa using hk)

/-- The order on profiles: by length, then lexicographic. -/
def ProfileLT : List (ℕ × ℕ) → List (ℕ × ℕ) → Prop :=
  List.Shortlex (Prod.Lex (· < ·) (· < ·))

/-- The order on profiles is well founded. -/
theorem profileLT_wf : WellFounded ProfileLT :=
  List.Shortlex.wf (WellFounded.prod_lex wellFounded_lt wellFounded_lt)

/-- **The slide decreases the profile**, also after deleting any of the three arrows at the
double point. -/
theorem profile_drop_finger {pre post : List Pt} (hw : IsValid (pre ++ x :: y :: post))
    (hR : AllRight (pre ++ x :: y :: post))
    (hq : FirstPair (pre ++ x :: y :: post) (pre, x, y, post))
    (h₁ : b₁ ∉ names (pre ++ x :: y :: post)) (h₂ : b₂ ∉ names (pre ++ x :: y :: post))
    (hb : b₁ ≠ b₂) {U : Finset ℕ} (hU : U ⊆ {x.name, b₁, b₂}) :
    ProfileLT (profile (drop (finger b₁ b₂ (pre, x, y, post)) U))
      (profile (pre ++ x :: y :: post)) := by
  obtain ⟨-, hx, hy, hyn, hP⟩ := hq
  dsimp only at hx hy hyn hP
  have hne : y.name ≠ x.name := fun e =>
    hx ((hw.kind_none_iff (x := y) (y := x) (by simp) (by simp) e).1 hy)
  simp only [names_append, Finset.mem_union, not_or] at h₁ h₂
  have hbx₁ : b₁ ≠ x.name := fun e => h₁.2 (e ▸ name_mem_names (by simp))
  have hbx₂ : b₂ ≠ x.name := fun e => h₂.2 (e ▸ name_mem_names (by simp))
  have hby₁ : b₁ ≠ y.name := fun e => h₁.2 (e ▸ name_mem_names (by simp))
  have hby₂ : b₂ ≠ y.name := fun e => h₂.2 (e ▸ name_mem_names (by simp))
  have hyU : y.name ∉ U := fun h => by
    simpa [hne, hby₁.symm, hby₂.symm] using hU h
  have hone := (filter_length_one hw hx hy).1
  rw [List.filter_append, List.length_append] at hone
  obtain ⟨e₁, e₂, -⟩ := scan_expand_le (b₁ := b₁) (b₂ := b₂) (x := x) (y := y) (U := U) pre
    (fun h => hP (h.append_right _)) hyn
    (fun p hp e h => hx ((hw.kind_none_iff (x := p) (y := x) (by simp [hp]) (by simp) e).1 h))
    (by omega) h₁.1 h₂.1 hb hbx₁ hbx₂ hx hU
  set pre' := drop (pre.flatMap (expand b₁ b₂ x y)) U with hpre'
  have hside := hR.mem_names_iff hw hx
  have hyn' : y.name ∉ (scan pre').1 := by
    rw [scan_names, hpre', names_drop, Finset.mem_sdiff]
    rintro ⟨h, -⟩
    obtain ⟨z, hz, hzy⟩ := mem_names.1 h
    obtain ⟨r, hr, hz⟩ := List.mem_flatMap.1 hz
    rcases mem_expand hz with rfl | ⟨h | h, -⟩
    · exact hyn (hzy ▸ name_mem_names hr)
    · exact hby₁ (h.symm.trans hzy)
    · exact hby₂ (h.symm.trans hzy)
  have hnew : Prod.Lex (· < ·) (· < ·) (scan pre').2.1 (scan (pre ++ [x])).2.1 := by
    rw [scan_append_singleton]
    by_cases hh : x.kind = some true
    · simp only [step, hx, if_false, scan_names, hside.2 hh, if_true]
      exact Prod.lex_iff.2 (.inl (by omega))
    · have hxn : x.name ∉ names pre := fun h => hh (hside.1 h)
      have hflat : pre.flatMap (expand b₁ b₂ x y) = pre := by
        conv_rhs => rw [← List.flatMap_pure_eq_map id pre |>.trans (List.map_id pre)]
        exact List.flatMap_congr fun p hp => expand_of_ne
          (fun e => hxn (e ▸ name_mem_names hp)) (fun e => hyn (e ▸ name_mem_names hp))
      have hUpre : drop pre U = pre := List.filter_eq_self.2 fun p hp => by
        have hp' := name_mem_names hp
        simp only [decide_eq_true_eq]
        intro h
        have := hU h
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with e | e | e
        · exact hxn (e ▸ hp')
        · exact h₁.1 (e ▸ hp')
        · exact h₂.1 (e ▸ hp')
      rw [hpre', hflat, hUpre]
      simp only [step, hx, if_false, scan_names, hxn]
      exact Prod.lex_iff.2 (.inr ⟨rfl, by omega⟩)
  have hxy : y.name ∉ (scan (pre ++ [x])).1 := by
    rw [scan_names, names_append, Finset.mem_union]
    simp only [mem_names, List.mem_singleton, exists_eq_left, hne.symm, or_false]
    exact fun h => hyn (mem_names.2 h)
  have hold : pre ++ x :: y :: post = (pre ++ [x]) ++ y :: post := by simp
  obtain ⟨t, ht, htl⟩ := foldl_step_prefix post (step (scan (pre ++ [x])) y)
  obtain ⟨t', ht', htl'⟩ := foldl_step_prefix
    (drop (x :: post.flatMap (expand b₁ b₂ x y)) U) (step (scan pre') y)
  have ho : profile (pre ++ x :: y :: post) = (scan pre).2.2 ++ (scan (pre ++ [x])).2.1 :: t := by
    rw [hold, profile, scan, List.foldl_append, List.foldl_cons]
    rw [show (List.foldl step (∅, (0, 0), []) (pre ++ [x])) = scan (pre ++ [x]) from rfl, ht]
    rw [show (step (scan (pre ++ [x])) y).2.2 = (scan (pre ++ [x])).2.2 ++
      [(scan (pre ++ [x])).2.1] by simp [step, hy, hxy]]
    simp [scan_append_singleton, step, hx]
  have hn : profile (drop (finger b₁ b₂ (pre, x, y, post)) U) =
      (scan pre').2.2 ++ (scan pre').2.1 :: t' := by
    rw [finger, drop_append, drop_cons_of_not_mem _ _ hyU, profile, scan, List.foldl_append,
      List.foldl_cons]
    rw [show (List.foldl step (∅, (0, 0), []) pre') = scan pre' from rfl, ht']
    rw [show (step (scan pre') y).2.2 = (scan pre').2.2 ++ [(scan pre').2.1] by
      simp [step, hy, hyn']]
    simp
  have hlen : t'.length = t.length := by
    rw [htl, htl']
    have hU' : ∀ p ∈ post, p.kind = none → p.name ∉ U := fun p hp hk hpU => by
      have := hU hpU
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with e | e | e
      · exact hx ((hw.kind_none_iff (x := p) (y := x) (by simp [hp]) (by simp) e).1 hk)
      · exact h₁.2 (e ▸ name_mem_names (by simp [hp]))
      · exact h₂.2 (e ▸ name_mem_names (by simp [hp]))
    rw [← isNone_filter_drop_expand hx post hU']
    by_cases hxU : x.name ∈ U
    · rw [drop_cons_of_mem _ _ hxU]
    · rw [drop_cons_of_not_mem _ _ hxU, List.filter_cons_of_neg (by simpa using hx)]
  rw [ho, hn, e₁]
  exact List.Shortlex.append_left
    (List.Shortlex.of_lex (by simp [hlen]) (List.Lex.rel hnew)) _

end GaussWord
