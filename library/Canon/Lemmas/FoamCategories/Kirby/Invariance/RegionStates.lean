/-
The states of movies of annuli at the region of a move.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkedRegion
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionMaps
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionWindows

/-!
# States of annuli at a region

The states of the movies of annuli along corresponding ways, and the cables themselves, have
multiplicities named by lifts of the region and agree outside it, so they have region maps.

## Main results

* `FoamCat.TangleMarking.exists_regionMap_turnbackTower`: region maps of states.
* `FoamCat.TangleMarking.exists_regionMap_prefix`, `FoamCat.TangleMarking.exists_regionMap_cable`:
  the states along corresponding ways and the cables.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r r' : ℕ} {u v : List Bool}

/-- Segments with a parallel pair more belong to components with room for the place `a`. -/
abbrev CarriesPairs (ls : List (TangleLayer r)) (m : Fin r → ℕ) (a : ℕ) (J : List (ℕ × ℕ)) :
    Prop :=
  ∀ s ∈ J, ∀ σ, segmentAt ls s = some σ → ∃ c, σ.strand.1 = some c ∧ a ≤ m c

variable {ls : List (TangleLayer r)} {m : Fin r → ℕ} {a : ℕ} {J : List (ℕ × ℕ)}

/-- Segments of one component carry pairs where it has room. -/
theorem carriesPairs_of_name {i : Fin r} (ha : a ≤ m i)
    (h : ∀ s ∈ J, ∀ σ, segmentAt ls s = some σ → σ.strand.1 = some i) : CarriesPairs ls m a J :=
  fun s hs σ hσ => ⟨i, h s hs σ hσ, ha⟩

/-- The multiplicity of a segment with pairs grown along `J`. -/
theorem grownMultiplicity_eq {s : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt ls s = some σ) :
    grownMultiplicity ls m J s = cableBase m σ.strand.1 + if s ∈ J then 2 else 0 := by
  simp [grownMultiplicity, segmentBase, hσ]

/-! ### Levels -/

/-- A segment at a slot above or below a layer, with the strand of the point. -/
theorem exists_segment_of_slots {l : TangleLayer r} {j k : ℕ} (hl : ls[j]? = some l) :
    (∀ X : List (TangleStrand r), X = l.dom TangleStrand.reverse PEmpty.elim →
      ∀ x, X[k]? = some x → ∃ t σ, (bottomSlots l)[k]? = some t ∧ segmentAt ls (j, t) = some σ ∧
        σ.strand.1 = x.1 ∧ (σ.tail = (j, k) ∨ σ.head = (j, k))) ∧
    (∀ X : List (TangleStrand r), X = l.cod TangleStrand.reverse PEmpty.elim →
      ∀ x, X[k]? = some x → ∃ t σ, (topSlots l)[k]? = some t ∧ segmentAt ls (j, t) = some σ ∧
        σ.strand.1 = x.1 ∧ (σ.tail = (j + 1, k) ∨ σ.head = (j + 1, k))) := by
  constructor <;> intro X hX x hx <;> subst hX
  · have h := congrArg (fun L => L[k]?) (map_bottomSlots l j)
    simp only [List.getElem?_map, hx, Option.map_some] at h
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨σ, hσ, eσ⟩ := Option.map_eq_some_iff.1 e
    exact ⟨t, σ, ht, segmentAt_eq_some.2 ⟨l, hl, hσ⟩, eσ,
      ((isEnd_layerSegments hσ).1 (j, k)).2 (Or.inl ⟨rfl, ht⟩)⟩
  · have h := congrArg (fun L => L[k]?) (map_topSlots l j)
    simp only [List.getElem?_map, hx, Option.map_some] at h
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨σ, hσ, eσ⟩ := Option.map_eq_some_iff.1 e
    exact ⟨t, σ, ht, segmentAt_eq_some.2 ⟨l, hl, hσ⟩, eσ,
      ((isEnd_layerSegments hσ).1 (j + 1, k)).2 (Or.inr ⟨rfl, ht⟩)⟩

/-- Two segments with a shared end follow one another. -/
theorem follows_of_sharedEnd {P Q : List (TangleStrand r)}
    (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P ls Q) {s t : ℕ × ℕ}
    {σ τ : Segment r} (hne : s ≠ t) (hs : segmentAt ls s = some σ) (ht : segmentAt ls t = some τ)
    {X : ℕ × ℕ} (hX : σ.tail = X ∨ σ.head = X) (hX' : τ.tail = X ∨ τ.head = X) :
    Follows ls s t ∨ Follows ls t s := by
  by_cases e : σ.head = τ.tail
  · exact Or.inl ⟨σ, τ, hs, ht, e⟩
  by_cases e' : τ.head = σ.tail
  · exact Or.inr ⟨τ, σ, ht, hs, e'⟩
  refine absurd (eq_of_sharedEnd hL hs ht ?_) hne
  rcases hX with h | h <;> rcases hX' with h' | h'
  exacts [Or.inl (h.trans h'.symm), absurd (h'.trans h.symm) e', absurd (h.trans h'.symm) e,
    Or.inr (h.trans h'.symm)]

variable (hpath : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
    (u.map fun b => (none, b)) ls (v.map fun b => (none, b)))
  (hJ : CarriesPairs ls m a J)

include hpath

/-- As many multiplicities below and above a level as points. -/
theorem length_levelMultiplicities {μ : ℕ × ℕ → ℕ} {base : Option (Fin r) → ℕ} {j : ℕ}
    (hj : j ≤ ls.length) :
    (belowMultiplicities u ls base μ j).length = (levelWord u ls j).length ∧
      (aboveMultiplicities u ls base μ j).length = (levelWord u ls j).length := by
  constructor
  · cases j with
    | zero => simp [belowMultiplicities]
    | succ j =>
      have hl := List.getElem?_eq_getElem (show j < ls.length by omega)
      simpa [belowMultiplicities, levelWord, hl] using congrArg List.length (map_topSlots ls[j] j)
  · cases hl : ls[j]? with
    | none => simp [aboveMultiplicities, hl]
    | some l =>
      simpa [aboveMultiplicities, hl, (levelWord_eq hpath).1 j l hl] using
        congrArg List.length (map_bottomSlots l j)

include hJ

/-- **The multiplicities at a point**: below and above it those of two segments of one component
that follow one another, or of one arc at the ends of the diagram. -/
theorem exists_level_point {j k A D : ℕ} (hj : j ≤ ls.length)
    (hA : (belowMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) j)[k]? = some A)
    (hD : (aboveMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) j)[k]? = some D) :
    A = D ∨ ∃ s t : ℕ × ℕ, ∃ σ τ : Segment r, s.1 + 1 = j ∧ t.1 = j ∧
      segmentAt ls s = some σ ∧ segmentAt ls t = some τ ∧ σ.strand.1 = τ.strand.1 ∧
      (Follows ls s t ∨ Follows ls t s) ∧ A = grownMultiplicity ls m J s ∧
      D = grownMultiplicity ls m J t := by
  obtain ⟨x, hx⟩ : ∃ x, (levelWord u ls j)[k]? = some x := by
    have := (List.getElem?_eq_some_iff.1 hA).1
    rw [(length_levelMultiplicities hpath hj).1] at this
    exact ⟨_, List.getElem?_eq_getElem this⟩
  have arc : ∀ {e : List Bool}, (e.map fun b => ((none, b) : TangleStrand r))[k]? = some x →
      x.1 = none := fun h => by
    rw [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    rfl
  have plain : ∀ {s : ℕ × ℕ} {σ : Segment r}, segmentAt ls s = some σ → σ.strand.1 = x.1 →
      x.1 = none → grownMultiplicity ls m J s = cableBase m x.1 := fun {s σ} hs e h => by
    have : s ∉ J := fun hm => by
      obtain ⟨c, hc, -⟩ := hJ s hm σ hs
      rw [e, h] at hc
      cases hc
    simp [grownMultiplicity_eq hs, e, this]
  have hbelow : (j = 0 ∧ A = cableBase m x.1 ∧ x.1 = none) ∨ ∃ s σ, s.1 + 1 = j ∧
      segmentAt ls s = some σ ∧ σ.strand.1 = x.1 ∧ (σ.tail = (j, k) ∨ σ.head = (j, k)) ∧
      A = grownMultiplicity ls m J s := by
    cases j with
    | zero =>
      simp only [belowMultiplicities, List.getElem?_map, hx, Option.map_some, Option.some.injEq]
        at hA
      exact Or.inl ⟨rfl, hA.symm, arc hx⟩
    | succ j =>
      have hl := List.getElem?_eq_getElem (show j < ls.length by omega)
      obtain ⟨t, σ, ht, hσ, e, hX⟩ := (exists_segment_of_slots (k := k) hl).2 _ rfl x
        (by simpa [levelWord, hl] using hx)
      simp only [belowMultiplicities, hl, Option.elim_some, List.getElem?_map, ht, Option.map_some,
        Option.some.injEq] at hA
      exact Or.inr ⟨(j, t), σ, rfl, hσ, e, hX, hA.symm⟩
  have habove : (D = cableBase m x.1 ∧ x.1 = none ∧ j = ls.length) ∨ ∃ t τ, t.1 = j ∧
      segmentAt ls t = some τ ∧ τ.strand.1 = x.1 ∧ (τ.tail = (j, k) ∨ τ.head = (j, k)) ∧
      D = grownMultiplicity ls m J t := by
    cases hl : ls[j]? with
    | none =>
      simp only [aboveMultiplicities, hl, Option.elim_none, List.getElem?_map, hx, Option.map_some,
        Option.some.injEq] at hD
      obtain rfl : j = ls.length := le_antisymm hj (List.getElem?_eq_none_iff.1 hl)
      rw [(levelWord_eq hpath).2] at hx
      exact Or.inl ⟨hD.symm, arc hx, rfl⟩
    | some l =>
      obtain ⟨t, τ, ht, hτ, e, hX⟩ := (exists_segment_of_slots (k := k) hl).1 _ rfl x
        (by rw [← (levelWord_eq hpath).1 j l hl]; exact hx)
      simp only [aboveMultiplicities, hl, Option.elim_some, List.getElem?_map, ht, Option.map_some,
        Option.some.injEq] at hD
      exact Or.inr ⟨(j, t), τ, rfl, hτ, e, hX, hD.symm⟩
  rcases hbelow with ⟨-, hA', hn⟩ | ⟨s, σ, hs, hσ, e, hX, hA'⟩ <;>
    rcases habove with ⟨hD', hn', -⟩ | ⟨t, τ, ht, hτ, e', hX', hD'⟩
  · exact Or.inl (hA'.trans hD'.symm)
  · exact Or.inl (by rw [hA', hD', plain hτ e' hn])
  · exact Or.inl (by rw [hA', hD', plain hσ e hn'])
  · exact Or.inr ⟨s, t, σ, τ, hs, ht, hσ, hτ, e.trans e'.symm,
      follows_of_sharedEnd hpath (by rintro rfl; omega) hσ hτ hX hX', hA', hD'⟩

/-- **Every junction is a row.** -/
theorem isRow_grownMultiplicity {j : ℕ} (hj : j ≤ ls.length) :
    IsTurnRow a (levelWord u ls j)
      (belowMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) j)
      (aboveMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) j) := by
  obtain ⟨hl, hl'⟩ := length_levelMultiplicities (μ := grownMultiplicity ls m J)
    (base := cableBase m) hpath hj
  have key : ∀ {w : List (TangleStrand r)} {A D : List ℕ}, A.length = w.length →
      D.length = w.length →
      (∀ (k x y : ℕ), A[k]? = some x → D[k]? = some y → IsTurnback a x y) → IsTurnRow a w A D := by
    intro w
    induction w with
    | nil =>
      intro A D h h' _
      obtain rfl := List.length_eq_zero_iff.1 h
      obtain rfl := List.length_eq_zero_iff.1 h'
      trivial
    | cons z w ih =>
      intro A D h h' hk
      obtain ⟨x, A, rfl⟩ := List.exists_cons_of_length_pos (l := A) (by simp at h; omega)
      obtain ⟨y, D, rfl⟩ := List.exists_cons_of_length_pos (l := D) (by simp at h'; omega)
      exact ⟨hk 0 x y rfl rfl, ih (by simpa using h) (by simpa using h')
        fun k x' y' e e' => hk (k + 1) x' y' (by simpa using e) (by simpa using e')⟩
  refine key hl hl' fun k A D hA hD => ?_
  rcases exists_level_point hpath hJ hj hA hD with e | ⟨s, t, σ, τ, -, -, hσ, hτ, e, -, rfl, rfl⟩
  · exact Or.inl e.symm
  rw [grownMultiplicity_eq hσ, grownMultiplicity_eq hτ, e]
  by_cases h₁ : s ∈ J <;> by_cases h₂ : t ∈ J <;>
    simp only [h₁, h₂, if_true, if_false, Nat.add_zero]
  · exact Or.inl rfl
  · obtain ⟨c, hc, hca⟩ := hJ s h₁ σ hσ
    rw [← e, hc]
    exact Or.inr (Or.inr ⟨rfl, hca⟩)
  · obtain ⟨c, hc, hca⟩ := hJ t h₂ τ hτ
    rw [hc]
    exact Or.inr (Or.inl ⟨rfl, hca⟩)
  · exact Or.inl rfl

/-- The lowest junction is straight. -/
theorem aboveMultiplicities_zero :
    aboveMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) 0 =
      belowMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) 0 := by
  obtain ⟨hl, hl'⟩ := length_levelMultiplicities (μ := grownMultiplicity ls m J)
    (base := cableBase m) (j := 0) hpath (Nat.zero_le _)
  refine List.ext_getElem (hl'.trans hl.symm) fun k h₁ h₂ => ?_
  rcases exists_level_point hpath hJ (Nat.zero_le _) (List.getElem?_eq_getElem h₂)
    (List.getElem?_eq_getElem h₁) with e | ⟨s, t, σ, τ, hs, -⟩
  · exact e.symm
  · omega

/-- **Multiplicities just outside are at least those inside** where the pairs inside go on. -/
theorem forall₂_widened {j : ℕ} (hj : j ≤ ls.length) :
    ((∀ s t : ℕ × ℕ, t.1 = j → s.1 + 1 = j → (Follows ls s t ∨ Follows ls t s) → t ∈ J → s ∈ J) →
      List.Forall₂ (fun y n => n = y ∨ n = y + 2 ∧ a ≤ y)
        (aboveMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) j)
        (belowMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) j)) ∧
    ((∀ s t : ℕ × ℕ, t.1 = j → s.1 + 1 = j → (Follows ls s t ∨ Follows ls t s) → s ∈ J → t ∈ J) →
      List.Forall₂ (fun y n => n = y ∨ n = y + 2 ∧ a ≤ y)
        (belowMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) j)
        (aboveMultiplicities u ls (cableBase m) (grownMultiplicity ls m J) j)) := by
  obtain ⟨hl, hl'⟩ := length_levelMultiplicities (μ := grownMultiplicity ls m J)
    (base := cableBase m) hpath hj
  constructor <;> intro hc
  · refine List.forall₂_iff_get.2 ⟨hl'.trans hl.symm, fun k h₁ h₂ => ?_⟩
    rcases exists_level_point hpath hJ hj (List.getElem?_eq_getElem h₂)
      (List.getElem?_eq_getElem h₁) with e | ⟨s, t, σ, τ, hs, ht, hσ, hτ, e, hf, eA, eD⟩
    · exact Or.inl e
    simp only [List.get_eq_getElem]
    rw [eA, eD, grownMultiplicity_eq hσ, grownMultiplicity_eq hτ, e]
    by_cases h₂' : t ∈ J
    · simp [h₂', hc s t ht hs hf h₂']
    by_cases h₁' : s ∈ J
    · obtain ⟨c, hc', hca⟩ := hJ s h₁' σ hσ
      rw [← e, hc']
      simp [h₁', h₂', cableBase, hca]
    · simp [h₁', h₂']
  · refine List.forall₂_iff_get.2 ⟨hl.trans hl'.symm, fun k h₁ h₂ => ?_⟩
    rcases exists_level_point hpath hJ hj (List.getElem?_eq_getElem h₁)
      (List.getElem?_eq_getElem h₂) with e | ⟨s, t, σ, τ, hs, ht, hσ, hτ, e, hf, eA, eD⟩
    · exact Or.inl e.symm
    simp only [List.get_eq_getElem]
    rw [eA, eD, grownMultiplicity_eq hσ, grownMultiplicity_eq hτ, e]
    by_cases h₁' : s ∈ J
    · simp [h₁', hc s t ht hs hf h₁']
    by_cases h₂' : t ∈ J
    · obtain ⟨c, hc', hca⟩ := hJ t h₂' τ hτ
      rw [hc']
      simp [h₁', h₂', cableBase, hca]
    · simp [h₁', h₂']

omit hpath hJ

/-- Two parallels more keep the parities. -/
theorem odd_add_ite (x : ℕ) (p : Prop) [Decidable p] : Odd (x + if p then 2 else 0) ↔ Odd x := by
  split <;> simp [Nat.odd_add]

/-- The multiplicities inside a region by the names of a lift. -/
theorem grownMultiplicity_region {B C : List (TangleLayer r)} {L : List (TangleLayer r')}
    {ρ : Option (Fin r') → Option (Fin r)} {g : Option (Fin r') → Prop} [DecidablePred g]
    (hin : ∀ s σ, segmentAt L s = some σ → (g σ.strand.1 ↔ (B.length + s.1, s.2) ∈ J))
    (j s : ℕ) (σ : Segment r') (hσ : segmentAt L (j, s) = some σ) :
    grownMultiplicity (B ++ L.map (renameLayer ρ) ++ C) m J (B.length + j, s) =
      cableBase m (ρ σ.strand.1) + if g σ.strand.1 then 2 else 0 := by
  have hj : j < L.length := by
    obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hσ
    exact (List.getElem?_eq_some_iff.1 hl).1
  have e : segmentAt (B ++ L.map (renameLayer ρ) ++ C) (B.length + j, s) =
      some ((σ.rename ρ).up B.length) := by
    rw [segmentAt_shift B _ C (by simpa using hj), segmentAt_rename, hσ]
    rfl
  have hi := hin (j, s) σ hσ
  rw [grownMultiplicity_eq e]
  simp only [Segment.up, Segment.rename, Segment.strand, renameStrand] at hi ⊢
  simp only [hi]

/-- The parts that correspond have the moved segments outside. -/
theorem mem_moveLevel_flatten {b d d' : ℕ} {qs : List (List (ℕ × ℕ) × List (ℕ × ℕ))}
    (h : ∀ z ∈ qs, Corresponds b d d' z.1 z.2) {s : ℕ × ℕ} (hs : s.1 < b ∨ b + d ≤ s.1) :
    moveLevel b d d' s ∈ (qs.map Prod.snd).flatten ↔ s ∈ (qs.map Prod.fst).flatten := by
  simp only [List.mem_flatten, List.mem_map]
  constructor <;> rintro ⟨_, ⟨z, hz, rfl⟩, hm⟩ <;> refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩ <;>
    rcases h z hz with ⟨t, ht, ex, ey⟩ | ⟨-, -, hx, hy⟩
  · rw [ey, List.mem_singleton] at hm
    have := congrArg (moveLevel b d' d) hm
    rw [moveLevel_moveLevel hs, moveLevel_moveLevel ht] at this
    rw [ex, this]
    exact List.mem_singleton_self _
  · have := moveLevel_outside (d' := d') hs
    have := hy _ hm
    omega
  · rw [ex, List.mem_singleton] at hm
    rw [ey, hm]
    exact List.mem_singleton_self _
  · have := hx _ hm
    omega

/-- The pairs of the first parts are in the whole. -/
theorem mem_flatten_of_mem_take {α β : Type*} {f : α → List β} {ps : List α} {n : ℕ} {s : β}
    (h : s ∈ ((ps.take n).map f).flatten) : s ∈ (ps.map f).flatten := by
  simp only [List.mem_flatten, List.mem_map] at h ⊢
  obtain ⟨_, ⟨z, hz, rfl⟩, hs⟩ := h
  exact ⟨_, ⟨z, List.mem_of_mem_take hz, rfl⟩, hs⟩

/-- The first parts are the beginning of the whole. -/
theorem flatten_map_take {α β : Type*} (f : α → List β) (ps : List α) (n : ℕ) :
    ((ps.take n).map f).flatten =
      (ps.map f).flatten.take ((ps.take n).map f).flatten.length := by
  conv_rhs => rw [← List.take_append_drop n ps, List.map_append, List.flatten_append,
    List.take_append_drop]
  rw [List.take_left]

namespace TangleMarking

variable {T T' : FramedTangle r u v} {B R R' C : List (TangleLayer r)}

/-- The shifts of the junctions at the inner levels of a region without marks vanish. -/
theorem levelShift_eq_zero (M : TangleMarking T) (f : Fin r → ℤ) {j : ℕ}
    (h : ∀ c, (M.point c).1 ≠ j) : M.levelShift f j = 0 :=
  Finset.sum_eq_zero fun c _ => if_neg (h c)

/-- The shifts move with the points. -/
theorem levelShift_moved (M : TangleMarking T) (M' : TangleMarking T') (f : Fin r → ℤ) {j j' : ℕ}
    (h : ∀ c, (M.point c).1 = j ↔ (M'.point c).1 = j') :
    M.levelShift f j = M'.levelShift f j' := by
  simp only [levelShift, h]

section Maps

variable {k : Type} [Field k] {M : TangleMarking T} {M' : TangleMarking T'}
  {P Q : List (TangleStrand r')}
  {L L' : List (TangleLayer r')} {ρ : Option (Fin r') → Option (Fin r)}
  {g : Option (Fin r') → Prop} [DecidablePred g]

/-- **Region maps of cable towers with pairs**: the marks outside and moved, the pairs named by
a lift inside and moved outside. -/
theorem exists_regionMap_grown (hR : IsMoveRegion P L L' Q) (hne : R ≠ []) (hne' : R' ≠ [])
    (eL : L.map (renameLayer ρ) = R) (eL' : L'.map (renameLayer ρ) = R')
    (eT : T.layers = B ++ R ++ C) (eT' : T'.layers = B ++ R' ++ C)
    (hpt : ∀ c, 0 < (M.point c).1 ∧
      ((M.point c).1 ≤ B.length ∨ B.length + R.length ≤ (M.point c).1) ∧
      M'.point c = movePoint B.length R.length R'.length (M.point c))
    (p : Fin r → ℤ) {J J' : List (ℕ × ℕ)} (hJ : CarriesPairs T.layers m a J)
    (hin : ∀ s σ, segmentAt L s = some σ → (g σ.strand.1 ↔ (B.length + s.1, s.2) ∈ J))
    (hin' : ∀ s σ, segmentAt L' s = some σ → (g σ.strand.1 ↔ (B.length + s.1, s.2) ∈ J'))
    (hout : ∀ s : ℕ × ℕ, (s.1 < B.length ∨ B.length + R.length ≤ s.1) →
      (moveLevel B.length R.length R'.length s ∈ J' ↔ s ∈ J))
    {S S' : List TowerStage}
    (eS : S = levelTower u T.layers (cableBase m) (grownMultiplicity T.layers m J) a
      (M.levelShift p))
    (eS' : S' = levelTower u T'.layers (cableBase m) (grownMultiplicity T'.layers m J') a
      (M'.levelShift p))
    {b : ℕ} (hS : towerAfter u.length S = b) (hS' : towerAfter u.length S' = b) :
    ∃ E : towerArrow k u.length _ hS ≅ towerArrow k u.length _ hS',
      IsRegionMap (2 * B.length) (2 * R.length - 1) (2 * R'.length - 1) E.hom := by
  have hpath := T.isPath
  subst eL eL'
  simp only [List.length_map] at hpt hout ⊢
  have hd := List.length_pos_iff.2 (fun e : L = [] => hne (by simp [e]))
  have hd' := List.length_pos_iff.2 (fun e : L' = [] => hne' (by simp [e]))
  rw [eT] at hJ hpath
  have hout' : ∀ s : ℕ × ℕ, (s.1 < B.length ∨ B.length + L.length ≤ s.1) →
      grownMultiplicity T.layers m J s =
        grownMultiplicity T'.layers m J' (moveLevel B.length L.length L'.length s) := by
    intro s hs
    have e := segmentAt_moveLevel (R' := L'.map (renameLayer ρ)) (C := C) hne
      (s := s) (B := B) (by simpa using hs)
    simp only [List.length_map, ← eT, ← eT'] at e
    simp only [grownMultiplicity, segmentBase, e, hout s hs]
    cases segmentAt T.layers s <;> rfl
  rw [eT, eT'] at hout'
  have hmv : ∀ c j, ((M.point c).1 = j ↔ (M'.point c).1 =
      if j ≤ B.length then j else j - L.length + L'.length) ∨
        (B.length < j ∧ j < B.length + L.length) := by
    intro c j
    by_cases hj : B.length < j ∧ j < B.length + L.length
    · exact Or.inr hj
    obtain ⟨-, h₂, h₃⟩ := hpt c
    refine Or.inl ?_
    simp only [h₃, movePoint]
    split_ifs <;> omega
  obtain ⟨h, s, h', s', pre, mid, mid', post, mm, cc, hpre, hmid, hmid', l₁, l₂, l₃, e₁, e₂, hi⟩ :=
    exists_regionCut (u := u) (k := k) (B := B) (C := C) (a := a)
      (μ := grownMultiplicity (B ++ L.map (renameLayer ρ) ++ C) m J)
      (μ' := grownMultiplicity (B ++ L'.map (renameLayer ρ) ++ C) m J')
      (q := M.levelShift p) (q' := M'.levelShift p) (base := cableBase m)
      (w := fun c => cableBase m (ρ c) + if g c then 2 else 0) hR
      (List.ne_nil_of_length_pos hd) (List.ne_nil_of_length_pos hd') rfl
      (fun c => odd_add_ite _ _)
      (fun j hj => isRow_grownMultiplicity hpath hJ hj)
      (aboveMultiplicities_zero hpath hJ)
      (fun j t σ hσ => grownMultiplicity_region hin j t σ hσ)
      (fun j t σ hσ => grownMultiplicity_region hin' j t σ hσ)
      (fun j hj t => by
        rw [hout' (j, t) (Or.inl hj), moveLevel, if_pos hj])
      (fun j t => by
        rw [hout' _ (Or.inr (Nat.le_add_right _ _)), moveLevel, if_neg (by simp only; omega)]
        congr 2
        simp only
        omega)
      (M.levelShift_eq_zero p fun c => by have := (hpt c).1; omega)
      (fun j hj => M.levelShift_moved M' p fun c => by
        rcases hmv c j with h | h
        · rwa [if_pos hj] at h
        · omega)
      (fun j hj hj' => M.levelShift_eq_zero p fun c => by
        obtain ⟨-, h₂, -⟩ := hpt c
        omega)
      (fun j hj hj' => M'.levelShift_eq_zero p fun c => by
        obtain ⟨-, h₂, h₃⟩ := hpt c
        simp only [h₃, movePoint]
        split_ifs <;> omega)
      (fun j => M.levelShift_moved M' p fun c => by
        rcases hmv c (B.length + L.length + j) with h | h
        · rw [h, if_neg (by omega)]
          omega
        · omega)
  rw [← eT, ← eS] at e₁
  rw [← eT', ← eS'] at e₂
  obtain ⟨E, hE⟩ := exists_isRegionMap hpre hmid hmid' hi e₁ e₂ hS hS'
  rw [l₁, l₂, l₃] at hE
  exact ⟨E, hE⟩

/-- **Region maps of the states of annuli.** -/
theorem exists_regionMap_turnbackTower (hR : IsMoveRegion P L L' Q) (hne : R ≠ []) (hne' : R' ≠ [])
    (eL : L.map (renameLayer ρ) = R) (eL' : L'.map (renameLayer ρ) = R')
    (eT : T.layers = B ++ R ++ C) (eT' : T'.layers = B ++ R' ++ C)
    (hpt : ∀ c, 0 < (M.point c).1 ∧
      ((M.point c).1 ≤ B.length ∨ B.length + R.length ≤ (M.point c).1) ∧
      M'.point c = movePoint B.length R.length R'.length (M.point c))
    (t : Fin r → ℤ) (i : Fin r) (δ : ℤ) {J J' : List (ℕ × ℕ)}
    (hJ : CarriesPairs T.layers m a J)
    (hin : ∀ s σ, segmentAt L s = some σ → (g σ.strand.1 ↔ (B.length + s.1, s.2) ∈ J))
    (hin' : ∀ s σ, segmentAt L' s = some σ → (g σ.strand.1 ↔ (B.length + s.1, s.2) ∈ J'))
    (hout : ∀ s : ℕ × ℕ, (s.1 < B.length ∨ B.length + R.length ≤ s.1) →
      (moveLevel B.length R.length R'.length s ∈ J' ↔ s ∈ J))
    {b : ℕ} (hS : towerAfter u.length (M.turnbackTower t m i J a δ) = b)
    (hS' : towerAfter u.length (M'.turnbackTower t m i J' a δ) = b) :
    ∃ E : towerArrow k u.length _ hS ≅ towerArrow k u.length _ hS',
      IsRegionMap (2 * B.length) (2 * R.length - 1) (2 * R'.length - 1) E.hom :=
  exists_regionMap_grown hR hne hne' eL eL' eT eT' hpt _ hJ hin hin' hout
    (M.turnbackTower_eq ..) (M'.turnbackTower_eq ..) hS hS'

/-- **Region maps along corresponding ways.** -/
theorem exists_regionMap_prefix (hne : R ≠ []) (hne' : R' ≠ [])
    (eT : T.layers = B ++ R ++ C) (eT' : T'.layers = B ++ R' ++ C)
    (hpt : ∀ c, 0 < (M.point c).1 ∧
      ((M.point c).1 ≤ B.length ∨ B.length + R.length ≤ (M.point c).1) ∧
      M'.point c = movePoint B.length R.length R'.length (M.point c))
    (t : Fin r → ℤ) {i : Fin r} (δ : ℤ) (ha : a ≤ m i)
    {ps : List (List (ℕ × ℕ) × List (ℕ × ℕ))} (hps : M.path i = (ps.map Prod.fst).flatten)
    (hcorr : ∀ z ∈ ps, Corresponds B.length R.length R'.length z.1 z.2) (n : ℕ)
    {P₁ Q₁ : List (TangleStrand (r + 1))} {L L' : List (TangleLayer (r + 1))}
    (hR : IsMoveRegion P₁ L L' Q₁) (eL : L.map (renameLayer (mergeName i)) = R)
    (eL' : L'.map (renameLayer (mergeName i)) = R')
    (hin : ∀ s σ, segmentAt L s = some σ → (σ.strand.1 = some (Fin.last r) ↔
      (B.length + s.1, s.2) ∈ ((ps.take n).map Prod.fst).flatten))
    (hin' : ∀ s σ, segmentAt L' s = some σ → (σ.strand.1 = some (Fin.last r) ↔
      (B.length + s.1, s.2) ∈ ((ps.take n).map Prod.snd).flatten))
    {b : ℕ}
    (hS : towerAfter u.length
      (M.turnbackTower t m i ((ps.take n).map Prod.fst).flatten a δ) = b)
    (hS' : towerAfter u.length
      (M'.turnbackTower t m i ((ps.take n).map Prod.snd).flatten a δ) = b) :
    ∃ E : towerArrow k u.length _ hS ≅ towerArrow k u.length _ hS',
      IsRegionMap (2 * B.length) (2 * R.length - 1) (2 * R'.length - 1) E.hom := by
  refine exists_regionMap_turnbackTower (g := (· = some (Fin.last r))) hR hne hne' eL eL' eT eT'
    hpt t i δ (carriesPairs_of_name ha fun s hs σ hσ => ?_) hin hin'
    (fun s hs => mem_moveLevel_flatten (fun z hz => hcorr z (List.mem_of_mem_take hz)) hs) hS hS'
  obtain ⟨σ', hσ', hi⟩ := (M.isCircuit i).1.2.2.1 s (hps ▸ mem_flatten_of_mem_take hs)
  obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
  exact hi

/-- **Region maps of the cables.** -/
theorem exists_regionMap_cable {P Q : List (TangleStrand r)} (hR : IsMoveRegion P R R' Q)
    (hne : R ≠ []) (hne' : R' ≠ [])
    (eT : T.layers = B ++ R ++ C) (eT' : T'.layers = B ++ R' ++ C)
    (hpt : ∀ c, 0 < (M.point c).1 ∧
      ((M.point c).1 ≤ B.length ∨ B.length + R.length ≤ (M.point c).1) ∧
      M'.point c = movePoint B.length R.length R'.length (M.point c))
    (t : Fin r → ℤ) (m : Fin r → ℕ) :
    ∃ e : towerArrow k u.length (M.colourTower t m) (M.towerAfter_colourTower t m) ≅
        towerArrow k u.length (M'.colourTower t m) (M'.towerAfter_colourTower t m),
      IsRegionMap (2 * B.length) (2 * R.length - 1) (2 * R'.length - 1) e.hom := by
  have hid : ∀ N : List (TangleLayer r), N.map (renameLayer id) = N := fun N => by
    rw [show renameLayer (id : _ → Option (Fin r)) = id from funext renameLayer_id, List.map_id]
  exact exists_regionMap_grown (k := k) (g := fun _ => False) hR hne hne'
    (hid R) (hid R') eT eT' hpt (fun j => -t j)
    (m := m) (a := 0) (J := []) (J' := []) (fun _ h => absurd h List.not_mem_nil)
    (fun _ _ _ => iff_of_false id List.not_mem_nil) (fun _ _ _ => iff_of_false id List.not_mem_nil)
    (fun _ _ => iff_of_false List.not_mem_nil List.not_mem_nil) (M.colourTower_eq t m)
    (M'.colourTower_eq t m) (M.towerAfter_colourTower t m) (M'.towerAfter_colourTower t m)

end Maps

end TangleMarking

end FoamCat

end
