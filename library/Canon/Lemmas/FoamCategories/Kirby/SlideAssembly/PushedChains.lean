/-
The chains that the segments of a diagram have in its doubling.
-/
import Canon.Lemmas.FoamCategories.Kirby.SegmentEnds
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BlockLanes

/-!
# Chains in a doubled diagram

When every strand of a diagram is replaced by one or two parallels, with further layers at one
level, each segment has a chain for each of its parallels.  These chains share no segment and,
with the further layers, take up the whole doubled diagram.

## Main definitions

* `FoamCat.blockBottom`: the level below the block of a layer.
* `FoamCat.lanePoint`: the point of a parallel, below or above the further layers.
* `FoamCat.IsPushedLanes`: the chains of a doubled diagram, for parallels counted along segments.

## Main results

* `FoamCat.exists_isPushedLanes`: the chains exist.
* `FoamCat.endStrand`: the strand at the ends of a segment.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ} (D : TangleStrand r → List (TangleStrand r))

/-- The level below the block of the layer `j`. -/
def blockBottom (ls : List (TangleLayer r)) (j : ℕ) : ℕ :=
  ((ls.take j).flatMap (laneBlock D)).length

/-- The point of the lane `a` at the point `P`, as the layer `k` meets it when `δ` further layers
stand at the level `j₀`. -/
def lanePoint (u : List Bool) (ls : List (TangleLayer r)) (j₀ δ k : ℕ) (P : ℕ × ℕ) (a : ℕ) :
    ℕ × ℕ :=
  (blockBottom D ls P.1 + (if k < j₀ then 0 else δ), lanePlace D (levelWord u ls P.1) P.2 a)

/-- The lists `path s a` are, in the diagram `ls'`, the chains of the parallels `a` of the
segments `s`, counted along the segments: they share no segment, the chains of a layer lie in its
block, and every segment outside the further layers is in one of them. -/
structure IsPushedLanes (u : List Bool) (ls ls' : List (TangleLayer r)) (j₀ δ : ℕ)
    (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) : Prop where
  /-- Each list is the chain of its parallel. -/
  joins : ∀ s σ, segmentAt ls s = some σ → ∀ a z, a < (D σ.strand).length →
    (D σ.strand)[laneIndex (D σ.strand).length σ.strand.2 a]? = some z →
    Joins ls' z.1 (z.2 == σ.strand.2) (path s a)
      (lanePoint D u ls j₀ δ s.1 σ.tail a) (lanePoint D u ls j₀ δ s.1 σ.head a)
  /-- No chain repeats a segment. -/
  nodup : ∀ s σ a, segmentAt ls s = some σ → a < (D σ.strand).length → (path s a).Nodup
  /-- Two chains share no segment. -/
  unique : ∀ s σ a s' σ' a', segmentAt ls s = some σ → a < (D σ.strand).length →
    segmentAt ls s' = some σ' → a' < (D σ'.strand).length →
    ∀ t ∈ path s a, t ∈ path s' a' → s = s' ∧ a = a'
  /-- The chains of a layer lie in its block. -/
  level : ∀ s σ a, segmentAt ls s = some σ → a < (D σ.strand).length → ∀ t ∈ path s a,
    blockBottom D ls s.1 + (if s.1 < j₀ then 0 else δ) ≤ t.1 ∧
      t.1 < blockBottom D ls (s.1 + 1) + (if s.1 < j₀ then 0 else δ)
  /-- Every segment outside the further layers is in a chain. -/
  cover : ∀ t, (segmentAt ls' t).isSome →
    (blockBottom D ls j₀ ≤ t.1 ∧ t.1 < blockBottom D ls j₀ + δ) ∨
      ∃ s σ a, segmentAt ls s = some σ ∧ a < (D σ.strand).length ∧ t ∈ path s a

variable {D}

theorem blockBottom_succ {ls : List (TangleLayer r)} {j : ℕ} {l : TangleLayer r}
    (h : ls[j]? = some l) :
    blockBottom D ls (j + 1) = blockBottom D ls j + (laneBlock D l).length := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h
  simp only [blockBottom, List.take_succ_eq_append_getElem hj, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]

theorem blockBottom_mono (ls : List (TangleLayer r)) {i j : ℕ} (h : i ≤ j) :
    blockBottom D ls i ≤ blockBottom D ls j := by
  rw [blockBottom, blockBottom, ← Nat.add_sub_of_le h, List.take_add, List.flatMap_append,
    List.length_append]
  exact Nat.le_add_right _ _

theorem getElem?_flatMap_laneBlock {ls : List (TangleLayer r)} {j k : ℕ} {l : TangleLayer r}
    (h : ls[j]? = some l) (hk : k < (laneBlock D l).length) :
    (ls.flatMap (laneBlock D))[blockBottom D ls j + k]? = (laneBlock D l)[k]? := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h
  conv_lhs => rw [← List.take_append_drop j ls, List.drop_eq_getElem_cons hj,
    List.flatMap_append, List.flatMap_cons]
  rw [blockBottom, List.take_append_of_le_length (by simp [hj.le]), List.take_take, min_self,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

/-- The layer whose block holds a level. -/
theorem exists_block {ls : List (TangleLayer r)} : ∀ {x : ℕ},
    x < (ls.flatMap (laneBlock D)).length →
    ∃ j l, ls[j]? = some l ∧ blockBottom D ls j ≤ x ∧
      x < blockBottom D ls j + (laneBlock D l).length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    intro x hx
    by_cases h : x < (laneBlock D l).length
    · exact ⟨0, l, rfl, by simp [blockBottom], by simpa [blockBottom] using h⟩
    · simp only [List.flatMap_cons, List.length_append] at hx
      obtain ⟨j, l', hl, h1, h2⟩ := @ih (x - (laneBlock D l).length) (by omega)
      have e : blockBottom D (l :: ls) (j + 1) = (laneBlock D l).length + blockBottom D ls j := by
        simp [blockBottom]
      exact ⟨j + 1, l', by simpa using hl, by omega, by omega⟩

/-- Lists that make up a list without repetition, taken from different places, share nothing. -/
theorem eq_of_mem_flatMap_range {α : Type} {N : ℕ} {f : ℕ → List α}
    (h : ((List.range N).flatMap f).Nodup) {m m' : ℕ} (hm : m < N) (hm' : m' < N) {x : α}
    (hx : x ∈ f m) (hx' : x ∈ f m') : m = m' := by
  have hp := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 h).2
  rcases Nat.lt_trichotomy m m' with hlt | he | hlt
  · exact (hp m m' (by simpa using hm) (by simpa using hm') hlt (by simpa using hx)
      (by simpa using hx')).elim
  · exact he
  · exact (hp m' m (by simpa using hm') (by simpa using hm) hlt (by simpa using hx')
      (by simpa using hx)).elim

/-- **The strand at an end of a segment**, in the word of its level, runs up if the segment
enters there from below or leaves there upwards. -/
theorem endStrand {l : TangleLayer r} {j t : ℕ} {σ : Segment r}
    (h : (layerSegments l j)[t]? = some σ) :
    ((σ.tail.1 = j ∧ (l.dom TangleStrand.reverse PEmpty.elim)[σ.tail.2]? =
        some (σ.strand.1, true)) ∨
      (σ.tail.1 = j + 1 ∧ (l.cod TangleStrand.reverse PEmpty.elim)[σ.tail.2]? =
        some (σ.strand.1, false))) ∧
    ((σ.head.1 = j ∧ (l.dom TangleStrand.reverse PEmpty.elim)[σ.head.2]? =
        some (σ.strand.1, false)) ∨
      (σ.head.1 = j + 1 ∧ (l.cod TangleStrand.reverse PEmpty.elim)[σ.head.2]? =
        some (σ.strand.1, true))) := by
  obtain ⟨pw, g, qw⟩ := l
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals simp only [layerSegments] at h
  all_goals
    rcases getElem?_three h with ⟨h₁, h₂⟩ | ⟨h₁, h₁', h₂⟩ | ⟨h₁, h₁', h₂⟩
    · obtain ⟨⟨c, d⟩, hz, rfl⟩ : ∃ z, pw[t]? = some z ∧
          Segment.ofUpward z (j, t) (j + 1, t) = σ := by
        simpa [List.getElem?_mapIdx] using h₂
      obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 hz
      cases d <;> simp [Segment.ofUpward, Layer.dom, Layer.cod, List.getElem?_append, hi, e]
    · simp only [List.length_mapIdx, List.length_cons, List.length_nil] at h₁ h₁' h₂
      rcases (show t = pw.length ∨ t = pw.length + 1 by omega) with rfl | rfl
      all_goals simp at h₂
      all_goals try subst h₂
      all_goals
        rcases x with ⟨c, d⟩
        try rcases y with ⟨c', d'⟩
        cases d <;> try cases d'
      all_goals simp [Segment.ofUpward, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
        List.getElem?_append, TangleStrand.reverse]
    · simp only [List.length_mapIdx, List.length_cons, List.length_nil, List.getElem?_mapIdx,
        Option.map_eq_some_iff] at h₁ h₁' h₂
      obtain ⟨⟨c, d⟩, hz, rfl⟩ := h₂
      obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.1 hz
      cases d <;> simp [Segment.ofUpward, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
        List.getElem?_append, Nat.add_assoc, List.getElem?_cons]
      all_goals simpa [Nat.add_assoc] using hz

/-- The layers of a block, with further layers at one level. -/
theorem getElem?_pushedLayers {ls ls' mid : List (TangleLayer r)} {j₀ j k : ℕ} {l : TangleLayer r}
    (e : ls' = (ls.take j₀).flatMap (laneBlock D) ++ mid ++ (ls.drop j₀).flatMap (laneBlock D))
    (hl : ls[j]? = some l) (hk : k < (laneBlock D l).length) :
    ls'[blockBottom D ls j + (if j < j₀ then 0 else mid.length) + k]? = (laneBlock D l)[k]? := by
  have hsplit : ls.flatMap (laneBlock D) =
      (ls.take j₀).flatMap (laneBlock D) ++ (ls.drop j₀).flatMap (laneBlock D) := by
    rw [← List.flatMap_append, List.take_append_drop]
  have h := getElem?_flatMap_laneBlock hl hk
  rw [hsplit] at h
  have h1 := blockBottom_succ (D := D) hl
  simp only [e]
  split_ifs with hj
  · have h2 := blockBottom_mono (D := D) ls (show j + 1 ≤ j₀ by omega)
    have hlt : blockBottom D ls j + k < ((ls.take j₀).flatMap (laneBlock D)).length := by
      rw [← blockBottom]; omega
    rw [List.getElem?_append_left hlt] at h
    rw [Nat.add_zero, List.append_assoc, List.getElem?_append_left hlt]
    exact h
  · have h2 : blockBottom D ls j₀ ≤ blockBottom D ls j := blockBottom_mono ls (by omega)
    rw [List.getElem?_append_right (by rw [← blockBottom]; omega)] at h
    rw [List.getElem?_append_right (by rw [List.length_append, ← blockBottom]; omega)]
    rw [List.length_append]
    convert h using 2
    rw [← blockBottom]
    omega

/-- **The chains of a doubled diagram** with further layers at one level. -/
theorem exists_isPushedLanes (hD : IsDoubling D) {u v : List Bool}
    {ls ls' mid : List (TangleLayer r)}
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b)))
    {j₀ : ℕ}
    (e : ls' = (ls.take j₀).flatMap (laneBlock D) ++ mid ++ (ls.drop j₀).flatMap (laneBlock D)) :
    ∃ path, IsPushedLanes D u ls ls' j₀ mid.length path := by
  classical
  let sh : ℕ → ℕ := fun j => blockBottom D ls j + (if j < j₀ then 0 else mid.length)
  have hsplit : ls.flatMap (laneBlock D) =
      (ls.take j₀).flatMap (laneBlock D) ++ (ls.drop j₀).flatMap (laneBlock D) := by
    rw [← List.flatMap_append, List.take_append_drop]
  have hblock : ∀ j l, ls[j]? = some l → ∀ k < (laneBlock D l).length,
      ls'[sh j + k]? = (laneBlock D l)[k]? := fun j l hl k hk => getElem?_pushedLayers e hl hk
  have hlanes : ∀ j, ∃ path, ∀ l, ls[j]? = some l →
      IsLaneCover D ls' l j (sh j) (sh j + (laneBlock D l).length) path := by
    intro j
    cases hl : ls[j]? with
    | none => exact ⟨fun _ _ => [], fun _ h => nomatch h⟩
    | some l =>
      obtain ⟨-, p, h⟩ := exists_isLaneCover hD l j (sh j) (hblock j l hl)
      exact ⟨p, fun _ h' => Option.some_injective _ h' ▸ h⟩
  choose p hpath using hlanes
  let wd : ℕ × ℕ → TangleStrand r :=
    fun s => ((segmentAt ls s).map Segment.strand).getD (none, true)
  let path : ℕ × ℕ → ℕ → List (ℕ × ℕ) := fun s a =>
    if (wd s).2 then p s.1 s.2 (laneIndex (D (wd s)).length (wd s).2 a)
    else (p s.1 s.2 (laneIndex (D (wd s)).length (wd s).2 a)).reverse
  have hmem : ∀ s σ a, segmentAt ls s = some σ → ∀ t, t ∈ path s a ↔
      t ∈ p s.1 s.2 (laneIndex (D σ.strand).length σ.strand.2 a) := by
    intro s σ a hs t
    simp only [path, wd, hs, Option.map_some, Option.getD_some]
    split <;> simp
  have hlen : ∀ (l : TangleLayer r) (j t : ℕ) σ, (layerSegments l j)[t]? = some σ →
      ((layerSegments l 0)[t]?).elim [] (fun ρ : Segment r => D ρ.strand) = D σ.strand := by
    intro l j t σ h
    have e' := congrArg (fun L => (L[t]?).elim [] D)
      ((map_strand_layerSegments l 0).trans (map_strand_layerSegments l j).symm)
    simp only [List.getElem?_map, h, Option.map_some, Option.elim_some] at e'
    rw [← e']
    cases (layerSegments l 0)[t]? <;> rfl
  have hall : ∀ s σ a, segmentAt ls s = some σ → a < (D σ.strand).length → ∀ t ∈ path s a,
      ∃ l, ls[s.1]? = some l ∧ t ∈ allLanes D l (p s.1) := by
    intro s σ a hs ha t ht
    obtain ⟨l, hl, hσ⟩ := segmentAt_eq_some.1 hs
    refine ⟨l, hl, List.mem_flatMap.2 ⟨s.2, List.mem_range.2 ?_, List.mem_flatMap.2
      ⟨_, List.mem_range.2 ?_, (hmem s σ a hs t).1 ht⟩⟩⟩
    · rw [length_layerSegments l 0 s.1]
      exact (List.getElem?_eq_some_iff.1 hσ).1
    · rw [hlen l s.1 s.2 σ hσ]
      exact laneIndex_lt _ ha
  have hlevel : ∀ s σ a, segmentAt ls s = some σ → a < (D σ.strand).length → ∀ t ∈ path s a,
      sh s.1 ≤ t.1 ∧ t.1 < blockBottom D ls (s.1 + 1) + (if s.1 < j₀ then 0 else mid.length) := by
    intro s σ a hs ha t ht
    obtain ⟨l, hl, hin⟩ := hall s σ a hs ha t ht
    obtain ⟨h1, h2, -⟩ := ((hpath _ l hl).mem_iff t).1 hin
    rw [blockBottom_succ hl]
    exact ⟨h1, by simp only [sh] at h2; omega⟩
  refine ⟨path, fun s σ hs a z ha hz => ?_, fun s σ a hs ha => ?_,
    fun s σ a s' σ' a' hs ha hs' ha' t ht ht' => ?_, hlevel, fun t ht => ?_⟩
  · obtain ⟨l, hl, hσ⟩ := segmentAt_eq_some.1 hs
    obtain ⟨A, B, eσ, hj⟩ := (hpath _ l hl).joins _ _ hσ _ z hz
    rw [laneIndex_laneIndex _ ha] at hj
    have hlev := ((levelWord_eq hp).1 s.1 l hl)
    have hlev' : levelWord u ls (s.1 + 1) = l.cod TangleStrand.reverse PEmpty.elim := by
      simp [levelWord, hl]
    have hend : ∀ P, P = σ.tail ∨ P = σ.head →
        laneEnd D l s.1 (sh s.1) (sh s.1 + (laneBlock D l).length) P a =
          lanePoint D u ls j₀ mid.length s.1 P a := by
      intro P hP
      have hd : P.1 = s.1 ∨ P.1 = s.1 + 1 := by
        obtain ⟨hT, hH⟩ := endStrand hσ
        rcases hP with rfl | rfl <;> omega
      rcases hd with h | h
      · simp [laneEnd, lanePoint, sh, h, hlev]
      · simp only [laneEnd, lanePoint, sh, h, hlev', blockBottom_succ hl,
          show ¬ s.1 + 1 = s.1 by omega, if_false]
        ext1 <;> simp only
        omega
    rw [← hend _ (.inl rfl), ← hend _ (.inr rfl)]
    simp only [path, wd, hs, Option.map_some, Option.getD_some]
    generalize hx : σ.strand = x at *
    cases hd : x.2
    · have : σ.tail = B ∧ σ.head = A := by
        rw [eσ]; simp [Segment.ofUpward, hd]
      simpa [this, hd] using hj.reverse
    · have : σ.tail = A ∧ σ.head = B := by
        rw [eσ]; simp [Segment.ofUpward, hd]
      simpa [this, hd] using hj
  · obtain ⟨l, hl, hσ⟩ := segmentAt_eq_some.1 hs
    have h := List.nodup_flatMap.1 (hpath _ l hl).nodup
    have h' := List.nodup_flatMap.1 (h.1 s.2 (List.mem_range.2 (by
      rw [length_layerSegments l 0 s.1]; exact (List.getElem?_eq_some_iff.1 hσ).1)))
    have h'' := h'.1 _ (List.mem_range.2 (lt_of_lt_of_eq (laneIndex_lt σ.strand.2 ha)
      (congrArg List.length (hlen l s.1 s.2 σ hσ)).symm))
    simp only [path, wd, hs, Option.map_some, Option.getD_some]
    split
    exacts [h'', List.nodup_reverse.2 h'']
  · obtain ⟨h1, h2⟩ := hlevel s σ a hs ha t ht
    obtain ⟨h1', h2'⟩ := hlevel s' σ' a' hs' ha' t ht'
    simp only [sh] at h1 h1'
    have e1 : s.1 = s'.1 := by
      rcases Nat.lt_trichotomy s.1 s'.1 with h | h | h
      · have := blockBottom_mono (D := D) ls (show s.1 + 1 ≤ s'.1 by omega)
        split_ifs at h1' h2 <;> omega
      · exact h
      · have := blockBottom_mono (D := D) ls (show s'.1 + 1 ≤ s.1 by omega)
        split_ifs at h1 h2' <;> omega
    obtain ⟨k, n⟩ := s
    obtain ⟨k', n'⟩ := s'
    obtain rfl : k = k' := e1
    obtain ⟨l, hl, hσ⟩ := segmentAt_eq_some.1 hs
    obtain ⟨l', hl', hσ'⟩ := segmentAt_eq_some.1 hs'
    obtain rfl : l = l' := Option.some_injective _ (hl.symm.trans hl')
    have hn := List.nodup_flatMap.1 (hpath _ l hl).nodup
    have m : n ∈ List.range (layerSegments l 0).length := List.mem_range.2 (by
      rw [length_layerSegments l 0 k]; exact (List.getElem?_eq_some_iff.1 hσ).1)
    have m' : n' ∈ List.range (layerSegments l 0).length := List.mem_range.2 (by
      rw [length_layerSegments l 0 k]; exact (List.getElem?_eq_some_iff.1 hσ').1)
    have i := List.mem_range.2 (lt_of_lt_of_eq (laneIndex_lt σ.strand.2 ha)
      (congrArg List.length (hlen l k n σ hσ)).symm)
    have i' := List.mem_range.2 (lt_of_lt_of_eq (laneIndex_lt σ'.strand.2 ha')
      (congrArg List.length (hlen l k n' σ' hσ')).symm)
    have g := (hmem _ σ a hs t).1 ht
    have g' := (hmem _ σ' a' hs' t).1 ht'
    have hnn : n = n' := eq_of_mem_flatMap_range (hpath _ l hl).nodup (List.mem_range.1 m)
      (List.mem_range.1 m') (List.mem_flatMap.2 ⟨_, i, g⟩) (List.mem_flatMap.2 ⟨_, i', g'⟩)
    subst hnn
    obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
    refine ⟨rfl, ?_⟩
    have : laneIndex (D σ.strand).length σ.strand.2 a =
        laneIndex (D σ.strand).length σ.strand.2 a' :=
      eq_of_mem_flatMap_range (hn.1 n m) (List.mem_range.1 i) (List.mem_range.1 i') g g'
    rw [← laneIndex_laneIndex σ.strand.2 ha, this, laneIndex_laneIndex _ ha']
  · obtain ⟨x, n⟩ := t
    have hx : x < ls'.length := by
      by_contra h
      simp [segmentAt, List.getElem?_eq_none (Nat.le_of_not_lt h)] at ht
    have hB : blockBottom D ls j₀ = ((ls.take j₀).flatMap (laneBlock D)).length := rfl
    by_cases hm : blockBottom D ls j₀ ≤ x ∧ x < blockBottom D ls j₀ + mid.length
    · exact .inl hm
    obtain ⟨j, l, hl, h1, h2⟩ : ∃ j l, ls[j]? = some l ∧ sh j ≤ x ∧
        x < sh j + (laneBlock D l).length := by
      rw [e, List.length_append, List.length_append] at hx
      by_cases hlo : x < blockBottom D ls j₀
      · obtain ⟨j, l, hl, h1, h2⟩ := exists_block (D := D) (ls := ls) (x := x) (by
          rw [hsplit, List.length_append]; omega)
        have hj : j < j₀ := by
          by_contra h
          have := blockBottom_mono (D := D) ls (Nat.le_of_not_lt h)
          omega
        exact ⟨j, l, hl, by simp [sh, hj, h1], by simp [sh, hj]; omega⟩
      · obtain ⟨j, l, hl, h1, h2⟩ := exists_block (D := D) (ls := ls) (x := x - mid.length) (by
          rw [hsplit, List.length_append]; omega)
        have hj : ¬ j < j₀ := by
          intro h
          have := blockBottom_mono (D := D) ls (show j + 1 ≤ j₀ from h)
          rw [blockBottom_succ hl] at this
          omega
        exact ⟨j, l, hl, by simp [sh, hj]; omega, by simp [sh, hj]; omega⟩
    obtain ⟨k, hk, hin⟩ : ∃ k, k ∈ List.range (layerSegments l 0).length ∧ (x, n) ∈
        (List.range (((layerSegments l 0)[k]?).elim []
          fun ρ : Segment r => D ρ.strand).length).flatMap (p j k) := by
      simpa [allLanes] using ((hpath j l hl).mem_iff (x, n)).2 ⟨h1, h2, ht⟩
    obtain ⟨a, ha, hin⟩ := List.mem_flatMap.1 hin
    obtain ⟨σ, hσ⟩ : ∃ σ, (layerSegments l j)[k]? = some σ :=
      ⟨_, List.getElem?_eq_getElem (by
        rw [length_layerSegments l j 0]; exact List.mem_range.1 hk)⟩
    rw [hlen l j k σ hσ, List.mem_range] at ha
    have hs : segmentAt ls (j, k) = some σ := by simp [segmentAt, hl, hσ]
    refine .inr ⟨(j, k), σ, laneIndex _ σ.strand.2 a, hs, laneIndex_lt _ ha,
      (hmem _ σ _ hs _).2 ?_⟩
    rwa [laneIndex_laneIndex _ ha]

end FoamCat
