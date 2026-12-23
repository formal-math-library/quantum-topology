/-
Segments of regions of layers, moved and recoloured.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.LiftedRegion
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LaneRuns
import Canon.Lemmas.FoamCategories.Kirby.Windows.Through

/-!
# Segments of regions

In layers between any two words at most one segment begins and at most one ends at a point, so
each segment has at most one successor and one predecessor, of the same component.  A diagram
may be recoloured segment by segment, as long as successors keep their colour.

## Main definitions

* `FoamCat.recolourRegion`: layers with a new component for each segment.

## Main results

* `FoamCat.follows_right_unique`, `FoamCat.follows_left_unique`: successors and predecessors.
* `FoamCat.segmentAt_shift`: segments of layers inside a diagram.
* `FoamCat.exists_isPath_recolour`: a recoloured diagram is a diagram.
-/

open Diagram.Layered

namespace FoamCat

variable {r r' : ℕ} {L : List (TangleLayer r)} {P Q : List (TangleStrand r)}

/-- The word at the level `j` of layers that start from `P`. -/
def regionWord (P : List (TangleStrand r)) (L : List (TangleLayer r)) :
    ℕ → List (TangleStrand r)
  | 0 => P
  | j + 1 => (L[j]?).elim [] (Layer.cod TangleStrand.reverse PEmpty.elim)

/-- The word at a level is the lower word of the layer above it, and the last is the top. -/
theorem regionWord_eq : ∀ {L : List (TangleLayer r)} {P : List (TangleStrand r)},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q →
      (∀ j l, L[j]? = some l → regionWord P L j = l.dom TangleStrand.reverse PEmpty.elim) ∧
        regionWord P L L.length = Q
  | [], _, h => ⟨by simp, h⟩
  | l₀ :: L, P, ⟨e, h⟩ => by
    obtain ⟨h₁, h₂⟩ := regionWord_eq h
    have key : ∀ j, regionWord P (l₀ :: L) (j + 1) =
        regionWord (l₀.cod TangleStrand.reverse PEmpty.elim) L j := fun j => by
      cases j <;> simp [regionWord]
    refine ⟨fun j l hl => ?_, (key _).trans h₂⟩
    cases j with
    | zero => simpa [regionWord, ← Option.some_inj.1 hl] using e
    | succ j => exact (key j).trans (h₁ j l (by simpa using hl))

/-- **The strand at an end of a segment**, upwards if the segment runs upwards through it. -/
theorem regionWord_of_end (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    {s : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt L s = some σ) {X : ℕ × ℕ}
    (hX : σ.tail = X ∨ σ.head = X) :
    (regionWord P L X.1)[X.2]? = some (σ.strand.1,
      if X.1 = s.1 then decide (σ.tail = X) else decide (σ.head = X)) := by
  obtain ⟨l, hl, hσ'⟩ := segmentAt_eq_some.1 hσ
  obtain ⟨j, p⟩ := X
  rcases ((isEnd_layerSegments hσ').1 (j, p)).1 hX with ⟨e, h⟩ | ⟨e, h⟩ <;> simp only at e <;>
    subst e
  · rw [(regionWord_eq hL).1 s.1 l hl, getElem?_bottomStrand hσ' h]
    simp
  · simp only [regionWord, hl, Option.elim_some, getElem?_topStrand hσ' h]
    simp

/-- The ends of a segment are two points at the levels below and above its layer. -/
theorem segmentAt_ends {s : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt L s = some σ) :
    σ.tail ≠ σ.head ∧ (σ.tail.1 = s.1 ∨ σ.tail.1 = s.1 + 1) ∧
      (σ.head.1 = s.1 ∨ σ.head.1 = s.1 + 1) ∧ s.1 < L.length := by
  obtain ⟨l, hl, hσ'⟩ := segmentAt_eq_some.1 hσ
  have h := isEnd_layerSegments hσ'
  refine ⟨h.2, ?_, ?_, (List.getElem?_eq_some_iff.1 hl).1⟩
  · exact ((h.1 σ.tail).1 (Or.inl rfl)).imp And.left And.left
  · exact ((h.1 σ.head).1 (Or.inr rfl)).imp And.left And.left

/-- Two segments with a shared end lie below and above it. -/
theorem level_of_sharedEnd {s t : ℕ × ℕ} {σ τ : Segment r} (hne : s ≠ t)
    (hs : segmentAt L s = some σ) (ht : segmentAt L t = some τ) {X : ℕ × ℕ}
    (hX : σ.tail = X ∨ σ.head = X) (hX' : τ.tail = X ∨ τ.head = X) :
    X.1 = s.1 ∧ s.1 = t.1 + 1 ∨ X.1 = t.1 ∧ t.1 = s.1 + 1 := by
  obtain ⟨-, -, -, -, ⟨a, b, -⟩ | ⟨a, b, -⟩⟩ := exists_slots_of_sharedEnd hne hs ht hX hX'
  exacts [Or.inl ⟨a, b⟩, Or.inr ⟨a.trans b.symm, b⟩]

/-- **One segment begins at a point and one ends at it.** -/
theorem eq_of_sharedEnd (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    {s t : ℕ × ℕ} {σ τ : Segment r} (hs : segmentAt L s = some σ) (ht : segmentAt L t = some τ)
    (h : σ.tail = τ.tail ∨ σ.head = τ.head) : s = t := by
  by_contra hne
  suffices ∀ X : ℕ × ℕ, (σ.tail = X ∧ τ.tail = X ∨ σ.head = X ∧ τ.head = X) → False by
    rcases h with h | h
    exacts [this _ (Or.inl ⟨rfl, h.symm⟩), this _ (Or.inr ⟨rfl, h.symm⟩)]
  intro X hX
  have h₁ : σ.tail = X ∨ σ.head = X := hX.imp And.left And.left
  have h₂ : τ.tail = X ∨ τ.head = X := hX.imp And.right And.right
  have e := (regionWord_of_end hL hs h₁).symm.trans (regionWord_of_end hL ht h₂)
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  have nσ := (segmentAt_ends hs).1
  have nτ := (segmentAt_ends ht).1
  rcases level_of_sharedEnd hne hs ht h₁ h₂ with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases hX with ⟨c, d⟩ | ⟨c, d⟩ <;> subst c <;> simp [a, b, d] at e <;>
      first
      | exact nτ (d.trans e.2.symm)
      | exact nτ (e.2.trans d.symm)
      | tauto

/-- **A segment has one successor.** -/
theorem follows_right_unique (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    {s t t' : ℕ × ℕ} (h : Follows L s t) (h' : Follows L s t') : t = t' := by
  obtain ⟨σ, τ, hσ, hτ, e⟩ := h
  obtain ⟨σ', τ', hσ', hτ', e'⟩ := h'
  obtain rfl : σ = σ' := Option.some_injective _ (hσ.symm.trans hσ')
  exact eq_of_sharedEnd hL hτ hτ' (Or.inl (e.symm.trans e'))

/-- **A segment has one predecessor.** -/
theorem follows_left_unique (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    {s s' t : ℕ × ℕ} (h : Follows L s t) (h' : Follows L s' t) : s = s' := by
  obtain ⟨σ, τ, hσ, hτ, e⟩ := h
  obtain ⟨σ', τ', hσ', hτ', e'⟩ := h'
  obtain rfl : τ = τ' := Option.some_injective _ (hτ.symm.trans hτ')
  exact eq_of_sharedEnd hL hσ hσ' (Or.inr (e.trans e'.symm))

/-- A successor is of the same component. -/
theorem follows_name (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    {s t : ℕ × ℕ} {σ τ : Segment r} (h : Follows L s t) (hs : segmentAt L s = some σ)
    (ht : segmentAt L t = some τ) : σ.strand.1 = τ.strand.1 := by
  obtain ⟨σ', τ', hσ, hτ, e⟩ := h
  obtain rfl : σ = σ' := Option.some_injective _ (hs.symm.trans hσ)
  obtain rfl : τ = τ' := Option.some_injective _ (ht.symm.trans hτ)
  exact (Prod.mk.inj (Option.some_injective _ ((regionWord_of_end hL hσ (Or.inr rfl)).symm.trans
    (regionWord_of_end hL hτ (Or.inl e.symm))))).1

/-- A point of a word at the bottom or the top of some layers is an end of a segment. -/
theorem exists_segment_of_mem {j p : ℕ} {l : TangleLayer r} (hl : L[j]? = some l) :
    (p < (l.dom TangleStrand.reverse PEmpty.elim).length →
      ∃ t σ, segmentAt L (j, t) = some σ ∧ (σ.tail = (j, p) ∨ σ.head = (j, p))) ∧
    (p < (l.cod TangleStrand.reverse PEmpty.elim).length →
      ∃ t σ, segmentAt L (j, t) = some σ ∧ (σ.tail = (j + 1, p) ∨ σ.head = (j + 1, p))) := by
  constructor <;> intro hp
  · have hlen : p < (bottomSlots l).length := by
      have := congrArg List.length (map_bottomSlots l j)
      simp only [List.length_map] at this
      omega
    obtain ⟨σ, hσ⟩ := exists_segment_of_slot (map_bottomSlots l j) (List.getElem_mem hlen)
    exact ⟨_, σ, segmentAt_eq_some.2 ⟨l, hl, hσ⟩,
      ((isEnd_layerSegments hσ).1 (j, p)).2 (Or.inl ⟨rfl, List.getElem?_eq_getElem hlen⟩)⟩
  · have hlen : p < (topSlots l).length := by
      have := congrArg List.length (map_topSlots l j)
      simp only [List.length_map] at this
      omega
    obtain ⟨σ, hσ⟩ := exists_segment_of_slot (map_topSlots l j) (List.getElem_mem hlen)
    exact ⟨_, σ, segmentAt_eq_some.2 ⟨l, hl, hσ⟩,
      ((isEnd_layerSegments hσ).1 (j + 1, p)).2 (Or.inr ⟨rfl, List.getElem?_eq_getElem hlen⟩)⟩

/-- A segment moved up by `b` levels. -/
def Segment.up (b : ℕ) (σ : Segment r) : Segment r :=
  (σ.strand, (b + σ.tail.1, σ.tail.2), (b + σ.head.1, σ.head.2))

/-- Raising commutes with directing a segment. -/
theorem Segment.ofUpward_up (b : ℕ) (x : TangleStrand r) (j j' i i' : ℕ) :
    (Segment.ofUpward x (j, i) (j', i')).up b = Segment.ofUpward x (b + j, i) (b + j', i') := by
  unfold Segment.ofUpward
  split <;> rfl

/-- The segments of a layer higher up. -/
theorem layerSegments_up (l : TangleLayer r) (b j : ℕ) :
    layerSegments l (b + j) = (layerSegments l j).map (Segment.up b) := by
  obtain ⟨p, piece, q⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals
    simp [layerSegments, map_mapIdx, Segment.ofUpward_up, Nat.add_assoc]

/-- **The segments of layers inside a diagram.** -/
theorem segmentAt_shift (B R C : List (TangleLayer r)) {a t : ℕ} (ha : a < R.length) :
    segmentAt (B ++ R ++ C) (B.length + a, t) = (segmentAt R (a, t)).map (Segment.up B.length) := by
  simp [segmentAt, List.getElem?_append_right, List.getElem?_append_left, ha, layerSegments_up,
    List.append_assoc]

/-- The segment with its component renamed. -/
def Segment.rename (ρ : Option (Fin r') → Option (Fin r)) (σ : Segment r') : Segment r :=
  (renameStrand ρ σ.strand, σ.tail, σ.head)

/-- Renaming commutes with directing a segment. -/
theorem Segment.ofUpward_rename (ρ : Option (Fin r') → Option (Fin r)) (x : TangleStrand r')
    (a b : ℕ × ℕ) :
    (Segment.ofUpward x a b).rename ρ = Segment.ofUpward (renameStrand ρ x) a b := by
  obtain ⟨c, _ | _⟩ := x <;> rfl

/-- The segments of renamed layers. -/
theorem segmentAt_rename (ρ : Option (Fin r') → Option (Fin r)) (L : List (TangleLayer r'))
    (s : ℕ × ℕ) :
    segmentAt (L.map (renameLayer ρ)) s = (segmentAt L s).map (Segment.rename ρ) := by
  have key : ∀ (l : TangleLayer r') (j : ℕ),
      layerSegments (renameLayer ρ l) j = (layerSegments l j).map (Segment.rename ρ) := by
    intro l j
    obtain ⟨p, piece, q⟩ := l
    rcases piece with f | x | x | ⟨x, y, o⟩
    · exact f.elim
    all_goals
      simp [layerSegments, renameLayer, mapLayer, mapPiece, map_mapIdx, mapIdx_map_eq,
        Segment.ofUpward_rename, Piece.dom, Piece.cod, Piece.cap, Piece.cup,
        Piece.cross]
  simp [segmentAt, Option.bind_map, Option.map_bind, key]

/-- A layer whose segments have new components. -/
def recolourLayer (f : ℕ → Option (Fin r')) (l : TangleLayer r) : TangleLayer r' :=
  match l.2.1 with
  | .inl e => e.elim
  | .inr (.inl x) => (l.1.mapIdx fun i z => (f i, z.2), .cap (f l.1.length, x.2),
      l.2.2.mapIdx fun i z => (f (l.1.length + 1 + i), z.2))
  | .inr (.inr (.inl x)) => (l.1.mapIdx fun i z => (f i, z.2), .cup (f l.1.length, x.2),
      l.2.2.mapIdx fun i z => (f (l.1.length + 1 + i), z.2))
  | .inr (.inr (.inr (x, y, o))) => (l.1.mapIdx fun i z => (f i, z.2),
      .cross (f l.1.length, x.2) (f (l.1.length + 1), y.2) o,
      l.2.2.mapIdx fun i z => (f (l.1.length + 2 + i), z.2))

/-- Layers whose segments have new components. -/
def recolourRegion (g : ℕ × ℕ → Option (Fin r')) (L : List (TangleLayer r)) :
    List (TangleLayer r') :=
  L.mapIdx fun j l => recolourLayer (fun t => g (j, t)) l

/-- A segment with a new component. -/
def Segment.recolour (c : Option (Fin r')) (σ : Segment r) : Segment r' :=
  ((c, σ.strand.2), σ.tail, σ.head)

/-- Recolouring commutes with directing a segment. -/
theorem Segment.ofUpward_recolour (c : Option (Fin r')) (x : TangleStrand r) (a b : ℕ × ℕ) :
    (Segment.ofUpward x a b).recolour c = Segment.ofUpward (c, x.2) a b := by
  obtain ⟨e, _ | _⟩ := x <;> rfl

/-- The segments of recoloured layers. -/
theorem segmentAt_recolour (g : ℕ × ℕ → Option (Fin r')) (L : List (TangleLayer r))
    (s : ℕ × ℕ) :
    segmentAt (recolourRegion g L) s = (segmentAt L s).map (Segment.recolour (g s)) := by
  have key : ∀ (l : TangleLayer r) (f : ℕ → Option (Fin r')) (j t : ℕ),
      (layerSegments (recolourLayer f l) j)[t]? =
        ((layerSegments l j)[t]?).map (Segment.recolour (f t)) := by
    intro l f j t
    obtain ⟨p, piece, q⟩ := l
    rcases piece with e | x | x | ⟨x, y, o⟩
    · exact e.elim
    all_goals
      simp only [layerSegments, recolourLayer, Piece.cap, Piece.cup, Piece.cross, Piece.dom,
        Piece.cod, List.getElem?_append, List.length_append, List.length_mapIdx,
        List.length_cons, List.length_nil, List.getElem?_mapIdx, List.mapIdx_mapIdx]
      split_ifs with h₁ h₂
    all_goals try simp only [Option.map_map, Function.comp_def, Segment.ofUpward_recolour]
    all_goals first
      | rfl
      | (congr 1; funext z; congr 3; omega)
      | skip
    all_goals
      rcases (show t = p.length ∨ t = p.length + 1 by omega) with rfl | rfl <;>
        first
        | omega
        | simp [Segment.ofUpward_recolour]
  obtain ⟨j, t⟩ := s
  simp only [segmentAt, recolourRegion, List.getElem?_mapIdx]
  rcases L[j]? with _ | l <;> simp [key]

/-- Recolouring keeps the slots and the lengths of the words. -/
theorem recolourLayer_slots (f : ℕ → Option (Fin r')) (l : TangleLayer r) :
    bottomSlots (recolourLayer f l) = bottomSlots l ∧ topSlots (recolourLayer f l) = topSlots l ∧
      ((recolourLayer f l).dom TangleStrand.reverse PEmpty.elim).length =
        (l.dom TangleStrand.reverse PEmpty.elim).length ∧
      ((recolourLayer f l).cod TangleStrand.reverse PEmpty.elim).length =
        (l.cod TangleStrand.reverse PEmpty.elim).length := by
  obtain ⟨p, e | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact e.elim
  all_goals
    simp [recolourLayer, bottomSlots, topSlots, Layer.dom, Layer.cod, Piece.dom, Piece.cod,
      Piece.cap, Piece.cup, Piece.cross]

/-- Renaming undoes recolouring where it gives back the components. -/
theorem map_renameLayer_recolour {ρ : Option (Fin r') → Option (Fin r)}
    {g : ℕ × ℕ → Option (Fin r')}
    (hg : ∀ s σ, segmentAt L s = some σ → ρ (g s) = σ.strand.1) :
    (recolourRegion g L).map (renameLayer ρ) = L := by
  refine List.ext_getElem? fun j => ?_
  simp only [recolourRegion, List.getElem?_map, List.getElem?_mapIdx]
  rcases hl : L[j]? with _ | l
  · rfl
  simp only [Option.map_some, Option.some.injEq]
  have h' : ((layerSegments l j).map Segment.strand).mapIdx
      (fun t x => renameStrand ρ (g (j, t), x.2)) = (layerSegments l j).map Segment.strand := by
    refine List.ext_getElem? fun t => ?_
    simp only [List.getElem?_mapIdx, List.getElem?_map]
    rcases ht : (layerSegments l j)[t]? with _ | σ
    · rfl
    · simp [renameStrand, hg (j, t) σ (segmentAt_eq_some.2 ⟨l, hl, ht⟩)]
  rw [map_strand_layerSegments] at h'
  obtain ⟨p, e | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact e.elim
  all_goals
    simp only [List.mapIdx_append, List.mapIdx_cons, List.mapIdx_nil, List.append_assoc] at h'
    obtain ⟨h₁, h₂⟩ := List.append_inj h' (by simp)
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h₂
    simp [renameLayer, mapLayer, recolourLayer, mapPiece, Piece.cap, Piece.cup, Piece.cross,
      map_mapIdx,
      h₁]
    simp only [List.length_cons, List.length_nil, Nat.add_comm,
      Nat.add_left_comm, Nat.zero_add] at h₂ ⊢
    tauto

/-- Layers that fit together are a diagram. -/
theorem exists_isPath_of_adjacent : ∀ {l : TangleLayer r} {L : List (TangleLayer r)},
    (∀ j a b, (l :: L)[j]? = some a → (l :: L)[j + 1]? = some b →
      a.cod TangleStrand.reverse PEmpty.elim = b.dom TangleStrand.reverse PEmpty.elim) →
    ∃ Q, IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim
      (l.dom TangleStrand.reverse PEmpty.elim) (l :: L) Q
  | _, [], _ => ⟨_, rfl, rfl⟩
  | l, l' :: L, h => by
    obtain ⟨Q, hQ⟩ := exists_isPath_of_adjacent (l := l') (L := L) fun j a b ha hb =>
      h (j + 1) a b (by simpa using ha) (by simpa using hb)
    exact ⟨Q, rfl, h 0 l l' rfl rfl ▸ hQ⟩

/-- **A recoloured diagram is a diagram**, if successors keep their colour. -/
theorem exists_isPath_recolour (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    (hne : L ≠ []) {ρ : Option (Fin r') → Option (Fin r)} {g : ℕ × ℕ → Option (Fin r')}
    (hρ : ∀ s σ, segmentAt L s = some σ → ρ (g s) = σ.strand.1)
    (hg : ∀ s t, Follows L s t → g s = g t) :
    ∃ P₁ Q₁, IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P₁ (recolourRegion g L) Q₁ ∧
      P₁.map (renameStrand ρ) = P ∧ Q₁.map (renameStrand ρ) = Q := by
  have hmap := map_renameLayer_recolour (L := L) hρ
  have adj : ∀ j a b, (recolourRegion g L)[j]? = some a →
      (recolourRegion g L)[j + 1]? = some b →
      a.cod TangleStrand.reverse PEmpty.elim = b.dom TangleStrand.reverse PEmpty.elim := by
    intro j a b ha hb
    have ha₀ := ha
    have hb₀ := hb
    simp only [recolourRegion, List.getElem?_mapIdx, Option.map_eq_some_iff] at ha₀ hb₀
    obtain ⟨l, hl, rfl⟩ := ha₀
    obtain ⟨m, hm, rfl⟩ := hb₀
    obtain ⟨-, eT, -, eC⟩ := recolourLayer_slots (fun t => g (j, t)) l
    obtain ⟨eB, -, eD, -⟩ := recolourLayer_slots (fun t => g (j + 1, t)) m
    have e := (regionWord_eq hL).1 (j + 1) m hm
    simp only [regionWord, hl, Option.elim_some] at e
    refine List.ext_getElem? fun p => ?_
    by_cases hp : p < (l.cod TangleStrand.reverse PEmpty.elim).length
    · obtain ⟨t, σ, hσ, hX⟩ := (exists_segment_of_mem (L := L) hl).2 hp
      obtain ⟨t', τ, hτ, hX'⟩ := (exists_segment_of_mem (L := L) (p := p) hm).1 (e ▸ hp)
      have hσ' : segmentAt (recolourRegion g L) (j, t) = some (σ.recolour (g (j, t))) := by
        rw [segmentAt_recolour, hσ]; rfl
      have hτ' : segmentAt (recolourRegion g L) (j + 1, t') =
          some (τ.recolour (g (j + 1, t'))) := by
        rw [segmentAt_recolour, hτ]; rfl
      obtain ⟨la, hla, hσl⟩ := segmentAt_eq_some.1 hσ'
      obtain rfl := Option.some_injective _ (ha.symm.trans hla)
      obtain ⟨lb, hlb, hτl⟩ := segmentAt_eq_some.1 hτ'
      obtain rfl := Option.some_injective _ (hb.symm.trans hlb)
      have sa := (((isEnd_layerSegments hσl).1 (j + 1, p)).1 hX).resolve_left (fun h => by
        simpa using h.1)
      have sb := (((isEnd_layerSegments hτl).1 (j + 1, p)).1 hX').resolve_right (fun h => by
        simpa using h.1)
      rw [getElem?_topStrand hσl sa.2, getElem?_bottomStrand hτl sb.2]
      -- the two directions agree, so one segment follows the other
      have d₁ := regionWord_of_end hL hσ hX
      have d₂ := regionWord_of_end hL hτ hX'
      rw [if_neg (by simp)] at d₁
      rw [if_pos rfl] at d₂
      have d : decide (σ.head = (j + 1, p)) = decide (τ.tail = (j + 1, p)) :=
        (Prod.mk.inj (Option.some_injective _ (d₁.symm.trans d₂))).2
      have c : g (j, t) = g (j + 1, t') := by
        by_cases hh : σ.head = (j + 1, p)
        · have ht : τ.tail = (j + 1, p) := by simpa [hh] using d
          exact hg _ _ ⟨σ, τ, hσ, hτ, hh.trans ht.symm⟩
        · have hh' : ¬ τ.tail = (j + 1, p) := by simpa [hh] using d
          exact (hg _ _ ⟨τ, σ, hτ, hσ,
            (hX'.resolve_left hh').trans (hX.resolve_right hh).symm⟩).symm
      simp only [Segment.recolour, Option.some.injEq, Prod.mk.injEq]
      exact ⟨c, d⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [eD, ← e]; omega)]
  obtain ⟨l, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨l₁, L₁, hL₁⟩ := List.exists_cons_of_ne_nil
    (show recolourRegion g (l :: L') ≠ [] by simp [recolourRegion])
  rw [hL₁] at adj hmap ⊢
  obtain ⟨Q₁, hQ₁⟩ := exists_isPath_of_adjacent adj
  refine ⟨_, Q₁, hQ₁, ?_⟩
  have h₂ := isPath_renameLayer (ρ := ρ) hQ₁
  have e₁ : (l₁.dom TangleStrand.reverse PEmpty.elim).map (renameStrand ρ) = P := by
    rw [hL.1, ← dom_renameLayer, (List.cons.inj hmap).1]
  rw [hmap, e₁] at h₂
  exact ⟨e₁, isPath_eq_end h₂ hL⟩

end FoamCat
