/-
Passes of components through the regions of moves.
-/
import Canon.FoamCategories.Kirby.Satellite
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionSegments

/-!
# Passes through a region

A step changes only a region of layers.  Outside it the segments of the two diagrams are the
same, moved between levels, and a component that enters the region at a point leaves it at the
same point on both sides: if its way on one side is given a new name, the other side has the
lifted names.  So the two ways around a component are cut into outside segments and passes that
correspond one to one, and any first few of the passes may be told apart on both sides at once.

## Main definitions

* `FoamCat.moveLevel`: a segment outside a region on the other side.
* `FoamCat.Corresponds`: corresponding parts of two ways.
* `FoamCat.mergeName`: the new name read as the old one.

## Main results

* `FoamCat.exists_corresponding_markings`: markings whose ways correspond.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ}

/-- A segment outside the `d` layers from `b` on, when these become `d'` layers. -/
def moveLevel (b d d' : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  (if s.1 < b then s.1 else s.1 - d + d', s.2)

/-- A point outside the inner levels, when the layers change. -/
def movePoint (b d d' : ℕ) (X : ℕ × ℕ) : ℕ × ℕ :=
  (if X.1 ≤ b then X.1 else X.1 - d + d', X.2)

/-- Corresponding parts: one segment outside and the moved one, or runs inside. -/
def Corresponds (b d d' : ℕ) (x y : List (ℕ × ℕ)) : Prop :=
  (∃ s, (s.1 < b ∨ b + d ≤ s.1) ∧ x = [s] ∧ y = [moveLevel b d d' s]) ∨
    (x ≠ [] ∧ y ≠ [] ∧ (∀ s ∈ x, b ≤ s.1 ∧ s.1 < b + d) ∧ ∀ s ∈ y, b ≤ s.1 ∧ s.1 < b + d')

/-- The name added last read as `i`. -/
def mergeName (i : Fin r) : Option (Fin (r + 1)) → Option (Fin r) :=
  Option.map (Fin.lastCases i id)

/-- The new name is read as `i`. -/
@[simp] theorem mergeName_last (i : Fin r) : mergeName i (some (Fin.last r)) = some i := by
  simp [mergeName]

/-- The old names are read as themselves. -/
@[simp] theorem mergeName_castSucc (i : Fin r) (c : Option (Fin r)) :
    mergeName i (c.map Fin.castSucc) = c := by
  cases c <;> simp [mergeName]

/-- Moving a segment outside back gives it again. -/
theorem moveLevel_moveLevel {b d d' : ℕ} {s : ℕ × ℕ} (h : s.1 < b ∨ b + d ≤ s.1) :
    moveLevel b d' d (moveLevel b d d' s) = s := by
  obtain ⟨j, t⟩ := s
  simp only [moveLevel, Prod.mk.injEq, and_true] at h ⊢
  split_ifs <;> omega

/-- A segment outside stays outside. -/
theorem moveLevel_outside {b d d' : ℕ} {s : ℕ × ℕ} (h : s.1 < b ∨ b + d ≤ s.1) :
    (moveLevel b d d' s).1 < b ∨ b + d' ≤ (moveLevel b d d' s).1 := by
  simp only [moveLevel]
  split_ifs <;> omega

variable {B R R' C : List (TangleLayer r)} {U V : List (TangleStrand r)} {s t : ℕ × ℕ}

/-- **The segments outside the region** are moved. -/
theorem segmentAt_moveLevel (hR : R ≠ [])
    (h : s.1 < B.length ∨ B.length + R.length ≤ s.1) :
    segmentAt (B ++ R' ++ C) (moveLevel B.length R.length R'.length s) =
      (segmentAt (B ++ R ++ C) s).map fun σ =>
        (σ.strand, movePoint B.length R.length R'.length σ.tail,
          movePoint B.length R.length R'.length σ.head) := by
  have hd := List.length_pos_iff.2 hR
  obtain ⟨j, u⟩ := s
  simp only at h
  rcases h with h | h
  · have key : ∀ X : List (TangleLayer r), segmentAt (B ++ X ++ C) (j, u) = segmentAt B (j, u) :=
      fun X => by simp [segmentAt, List.getElem?_append_left, h]
    rw [show moveLevel B.length R.length R'.length (j, u) = (j, u) by simp [moveLevel, h],
      key, key]
    rcases hσ : segmentAt B (j, u) with _ | σ
    · rfl
    obtain ⟨-, h₁, h₂, -⟩ := segmentAt_ends hσ
    obtain ⟨x, ⟨a, a'⟩, c, c'⟩ := σ
    change a = j ∨ a = j + 1 at h₁
    change c = j ∨ c = j + 1 at h₂
    simp [movePoint, Segment.strand, Segment.tail, Segment.head, show a ≤ B.length by omega,
      show c ≤ B.length by omega]
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show moveLevel B.length R.length R'.length (B.length + R.length + a, u) =
      (B.length + R'.length + a, u) by
        simp only [moveLevel, Prod.mk.injEq, and_true]
        split_ifs <;> omega]
    by_cases ha : a < C.length
    · have e₁ := segmentAt_shift (B ++ R) C [] (t := u) ha
      have e₂ := segmentAt_shift (B ++ R') C [] (t := u) ha
      simp only [List.append_nil, List.length_append] at e₁ e₂
      rw [e₁, e₂]
      rcases hσ : segmentAt C (a, u) with _ | σ
      · rfl
      obtain ⟨x, ⟨p, p'⟩, q, q'⟩ := σ
      simp only [Option.map_some, Segment.up, movePoint, Segment.strand, Segment.tail,
        Segment.head, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
      constructor <;> split_ifs <;> omega
    · simp only [segmentAt]
      rw [List.getElem?_eq_none (show (B ++ R' ++ C).length ≤ B.length + R'.length + a by
          simp; omega),
        List.getElem?_eq_none (show (B ++ R ++ C).length ≤ B.length + R.length + a by
          simp; omega)]
      rfl

/-- Successors outside the region are successors on the other side. -/
theorem follows_moveLevel (hR : R ≠ [])
    (hs : s.1 < B.length ∨ B.length + R.length ≤ s.1)
    (ht : t.1 < B.length ∨ B.length + R.length ≤ t.1) (h : Follows (B ++ R ++ C) s t) :
    Follows (B ++ R' ++ C) (moveLevel B.length R.length R'.length s)
      (moveLevel B.length R.length R'.length t) := by
  obtain ⟨σ, τ, hσ, hτ, e⟩ := h
  refine ⟨_, _, by rw [segmentAt_moveLevel hR hs, hσ]; rfl,
    by rw [segmentAt_moveLevel hR ht, hτ]; rfl, ?_⟩
  exact congrArg (movePoint B.length R.length R'.length) e

/-- Segments at one point, one inside the region and one outside, meet at its border. -/
theorem level_of_border {σ τ : Segment r} (hσ : segmentAt (B ++ R ++ C) s = some σ)
    (hτ : segmentAt (B ++ R ++ C) t = some τ) (hs : s.1 < B.length ∨ B.length + R.length ≤ s.1)
    (ht : B.length ≤ t.1 ∧ t.1 < B.length + R.length) {X : ℕ × ℕ}
    (hX : σ.tail = X ∨ σ.head = X) (hX' : τ.tail = X ∨ τ.head = X) :
    X.1 = B.length ∨ X.1 = B.length + R.length := by
  rcases level_of_sharedEnd (by rintro rfl; omega) hσ hτ hX hX' with h | h <;> omega

/-- A point at the border is an end of one segment of the region. -/
theorem eq_of_border {σ τ : Segment r} (hσ : segmentAt (B ++ R ++ C) s = some σ)
    (hτ : segmentAt (B ++ R ++ C) t = some τ)
    (hs : B.length ≤ s.1 ∧ s.1 < B.length + R.length)
    (ht : B.length ≤ t.1 ∧ t.1 < B.length + R.length) {X : ℕ × ℕ}
    (hX : σ.tail = X ∨ σ.head = X) (hX' : τ.tail = X ∨ τ.head = X)
    (h : X.1 = B.length ∨ X.1 = B.length + R.length) : s = t := by
  by_contra hne
  rcases level_of_sharedEnd hne hσ hτ hX hX' with e | e <;> omega

/-- A segment inside the region, read in the region. -/
theorem exists_segment_middle {σ : Segment r} (hσ : segmentAt (B ++ R ++ C) s = some σ)
    (hs : B.length ≤ s.1 ∧ s.1 < B.length + R.length) :
    ∃ σ₀, segmentAt R (s.1 - B.length, s.2) = some σ₀ ∧ σ = σ₀.up B.length := by
  obtain ⟨j, u⟩ := s
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hs.1
  rw [segmentAt_shift B R C (by simpa using hs.2)] at hσ
  simp only [Option.map_eq_some_iff, Nat.add_sub_cancel_left] at hσ ⊢
  exact hσ.imp fun _ h => ⟨h.1, h.2.symm⟩

/-- Segments raised alike meet only if they met before. -/
theorem Segment.up_inj {b : ℕ} {σ τ : Segment r} (h : (σ.up b).head = (τ.up b).tail) :
    σ.head = τ.tail := by
  simp only [Segment.up, Segment.head, Segment.tail, Prod.mk.injEq] at h ⊢
  exact Prod.ext (by omega) h.2

/-- Successors inside the region are successors in it. -/
theorem follows_middle (hs : B.length ≤ s.1 ∧ s.1 < B.length + R.length)
    (ht : B.length ≤ t.1 ∧ t.1 < B.length + R.length) (h : Follows (B ++ R ++ C) s t) :
    Follows R (s.1 - B.length, s.2) (t.1 - B.length, t.2) := by
  obtain ⟨σ, τ, hσ, hτ, e⟩ := h
  obtain ⟨σ₀, hσ₀, rfl⟩ := exists_segment_middle hσ hs
  obtain ⟨τ₀, hτ₀, rfl⟩ := exists_segment_middle hτ ht
  exact ⟨σ₀, τ₀, hσ₀, hτ₀, Segment.up_inj e⟩

/-- Successors in the region are successors in the diagram. -/
theorem follows_of_middle {a a' u u' : ℕ} (h : Follows R (a, u) (a', u')) :
    Follows (B ++ R ++ C) (B.length + a, u) (B.length + a', u') := by
  obtain ⟨σ, τ, hσ, hτ, e⟩ := h
  refine ⟨σ.up B.length, τ.up B.length,
    by rw [segmentAt_shift B R C (segmentAt_ends hσ).2.2.2, hσ]; rfl,
    by rw [segmentAt_shift B R C (segmentAt_ends hτ).2.2.2, hτ]; rfl, ?_⟩
  change (B.length + σ.head.1, σ.head.2) = (B.length + τ.tail.1, τ.tail.2)
  rw [e]

/-- A run inside the region and one on the other side from the same point of the border. -/
def IsPass (B R R' C : List (TangleLayer r)) (x y : List (ℕ × ℕ)) : Prop :=
  x ≠ [] ∧ y ≠ [] ∧ (∀ s ∈ x, B.length ≤ s.1 ∧ s.1 < B.length + R.length) ∧
    (∀ s ∈ y, B.length ≤ s.1 ∧ s.1 < B.length + R'.length) ∧
    List.IsChain (Follows (B ++ R ++ C)) x ∧ List.IsChain (Follows (B ++ R' ++ C)) y ∧
    (∀ s t, x.head? = some s → y.head? = some t →
      ∃ σ τ, segmentAt (B ++ R ++ C) s = some σ ∧ segmentAt (B ++ R' ++ C) t = some τ ∧
        (σ.tail.1 = B.length ∨ σ.tail.1 = B.length + R.length) ∧
        τ.tail = movePoint B.length R.length R'.length σ.tail) ∧
    ∀ s σ, x.getLast? = some s → segmentAt (B ++ R ++ C) s = some σ →
      σ.head.1 = B.length ∨ σ.head.1 = B.length + R.length

/-- **A run between two border points is closed**: a neighbour in the region is in it. -/
theorem mem_of_follows (hT : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim U (B ++ R ++ C) V)
    {x : List (ℕ × ℕ)} (hc : List.IsChain (Follows (B ++ R ++ C)) x)
    (hfirst : ∀ s σ, x.head? = some s → segmentAt (B ++ R ++ C) s = some σ →
      σ.tail.1 = B.length ∨ σ.tail.1 = B.length + R.length)
    (hlast : ∀ s σ, x.getLast? = some s → segmentAt (B ++ R ++ C) s = some σ →
      σ.head.1 = B.length ∨ σ.head.1 = B.length + R.length)
    (hs : B.length ≤ s.1 ∧ s.1 < B.length + R.length)
    (ht : B.length ≤ t.1 ∧ t.1 < B.length + R.length) (h : Follows (B ++ R ++ C) s t) :
    s ∈ x ↔ t ∈ x := by
  obtain ⟨σ, τ, hσ, hτ, e⟩ := id h
  have hne : ∀ h' : s = t, False := by
    rintro rfl
    obtain rfl := Option.some_injective _ (hσ.symm.trans hτ)
    exact (segmentAt_ends hσ).1 e.symm
  constructor <;> intro hmem <;> obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hmem <;> clear hmem
  · by_cases h' : m + 1 < x.length
    · rw [follows_right_unique hT h (List.isChain_iff_getElem.1 hc m h')]
      exact List.getElem_mem h'
    · have := hlast _ σ (by rw [List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega), Option.some.injEq]; congr 1; omega) hσ
      exact (hne (eq_of_border hσ hτ hs ht (Or.inr rfl) (Or.inl e.symm) this)).elim
  · cases m with
    | zero =>
      have := hfirst _ τ (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hm]) hτ
      exact (hne (eq_of_border hσ hτ hs ht (Or.inr e) (Or.inl rfl) this)).elim
    | succ m =>
      rw [follows_left_unique hT h (List.isChain_iff_getElem.1 hc m hm)]
      exact List.getElem_mem _

/-- The components along a chain agree. -/
theorem name_of_chain {L : List (TangleLayer r)} {P Q : List (TangleStrand r)}
    (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q) :
    ∀ {x : List (ℕ × ℕ)}, List.IsChain (Follows L) x → ∀ {a c : ℕ × ℕ} {σ τ : Segment r},
      x.head? = some a → c ∈ x → segmentAt L a = some σ → segmentAt L c = some τ →
      τ.strand.1 = σ.strand.1
  | [], _, _, _, _, _, h, _, _, _ => by simp at h
  | [a], _, _, _, _, _, h, hc, ha, hc' => by
    simp only [List.head?_cons, Option.some.injEq, List.mem_singleton] at h hc
    subst h hc
    rw [Option.some_injective _ (ha.symm.trans hc')]
  | a :: a' :: x, hch, _, c, σ, τ, h, hc, ha, hc' => by
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    obtain ⟨hf, hch⟩ := List.isChain_cons_cons.1 hch
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [Option.some_injective _ (ha.symm.trans hc')]
    obtain ⟨σ', ρ, hσ', hρ, -⟩ := id hf
    rw [follows_name hL hf ha hρ, name_of_chain hL hch rfl hc hρ hc']

/-- A chain inside the region, read in the region. -/
theorem isChain_middle {x : List (ℕ × ℕ)} (hc : List.IsChain (Follows (B ++ R ++ C)) x)
    (hin : ∀ s ∈ x, B.length ≤ s.1 ∧ s.1 < B.length + R.length) :
    List.IsChain (Follows R) (x.map fun s => (s.1 - B.length, s.2)) := by
  rw [List.isChain_iff_getElem] at hc ⊢
  intro m hm
  simp only [List.length_map] at hm
  simp only [List.getElem_map]
  exact follows_middle (hin _ (List.getElem_mem _)) (hin _ (List.getElem_mem _)) (hc m hm)

/-- The colouring of the region that tells some segments of a component apart. -/
def passColour (b : ℕ) (R : List (TangleLayer r)) (S : List (ℕ × ℕ)) (s : ℕ × ℕ) :
    Option (Fin (r + 1)) :=
  if (b + s.1, s.2) ∈ S then some (Fin.last r)
  else (segmentAt R s).elim none fun σ => σ.strand.1.map Fin.castSucc

/-- **Segments of a component told apart on both sides.** -/
theorem exists_coloured {P Q : List (TangleStrand r)} (h : IsMoveRegion P R R' Q) (hR : R ≠ [])
    {i : Fin r} {S : List (ℕ × ℕ)}
    (hname : ∀ s ∈ S, ∀ σ, segmentAt (B ++ R ++ C) s = some σ → σ.strand.1 = some i)
    (hclosed : ∀ s t, (B.length ≤ s.1 ∧ s.1 < B.length + R.length) →
      (B.length ≤ t.1 ∧ t.1 < B.length + R.length) → Follows (B ++ R ++ C) s t →
      (s ∈ S ↔ t ∈ S)) :
    ∃ (P₁ Q₁ : List (TangleStrand (r + 1))) (L L' : List (TangleLayer (r + 1))),
      IsMoveRegion P₁ L L' Q₁ ∧ P₁.map (renameStrand (mergeName i)) = P ∧
      Q₁.map (renameStrand (mergeName i)) = Q ∧ L.map (renameLayer (mergeName i)) = R ∧
      L'.map (renameLayer (mergeName i)) = R' ∧
      ∀ s σ, segmentAt L s = some σ →
        (σ.strand.1 = some (Fin.last r) ↔ (B.length + s.1, s.2) ∈ S) := by
  obtain ⟨E, F, M, M', p, q, -, -, -, hPR, -, -⟩ := id h
  have hρ : ∀ s σ, segmentAt R s = some σ →
      mergeName i (passColour B.length R S s) = σ.strand.1 := by
    intro s σ hσ
    simp only [passColour, hσ, Option.elim_some]
    split_ifs with hS
    · rw [mergeName_last, eq_comm]
      exact hname _ hS (σ.up B.length)
        (by rw [segmentAt_shift B R C (segmentAt_ends hσ).2.2.2, hσ]; rfl)
    · exact mergeName_castSucc i _
  have hg : ∀ s t, Follows R s t →
      passColour B.length R S s = passColour B.length R S t := by
    intro s t hst
    obtain ⟨σ, τ, hσ, hτ, -⟩ := id hst
    have e := hclosed _ _ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (segmentAt_ends hσ).2.2.2 _⟩
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (segmentAt_ends hτ).2.2.2 _⟩
      (follows_of_middle (B := B) (C := C) hst)
    simp only [passColour, e, hσ, hτ, Option.elim_some, follows_name hPR hst hσ hτ]
  obtain ⟨P₁, Q₁, hL, hP, hQ⟩ := exists_isPath_recolour hPR hR hρ hg
  have hmap := map_renameLayer_recolour (L := R) hρ
  obtain ⟨L', hL', hmap'⟩ := IsMoveRegion.exists_lift (ρ := mergeName i) (R' := R')
    (by rw [hP, hQ, hmap]; exact h) hL
  refine ⟨P₁, Q₁, _, L', hL', hP, hQ, hmap, hmap', fun s σ hσ => ?_⟩
  rw [segmentAt_recolour, Option.map_eq_some_iff] at hσ
  obtain ⟨σ, hσ, rfl⟩ := hσ
  simp only [Segment.recolour, Segment.strand, passColour, hσ, Option.elim_some]
  split_ifs with hS
  · simp [hS]
  · rcases σ.1.1 with _ | j <;> simp [hS, Fin.castSucc_ne_last]

/-- Segments of renamed layers where the renamed diagram has them. -/
theorem exists_segment_of_rename {r' : ℕ} {L : List (TangleLayer r')}
    {ρ : Option (Fin r') → Option (Fin r)} {σ : Segment r}
    (h : segmentAt (L.map (renameLayer ρ)) s = some σ) :
    ∃ τ, segmentAt L s = some τ ∧ ρ τ.strand.1 = σ.strand.1 ∧ τ.tail = σ.tail ∧
      τ.head = σ.head := by
  rw [segmentAt_rename, Option.map_eq_some_iff] at h
  obtain ⟨τ, hτ, rfl⟩ := h
  exact ⟨τ, hτ, rfl, rfl, rfl⟩

/-- The other side of a lifted region reads one component along a chain inside it. -/
theorem name_lift {r' : ℕ} {L' : List (TangleLayer r')} {P Q : List (TangleStrand r')}
    {ρ : Option (Fin r') → Option (Fin r)} (hL : L'.map (renameLayer ρ) = R')
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L' Q) {y : List (ℕ × ℕ)}
    (hc : List.IsChain (Follows (B ++ R' ++ C)) y)
    (hin : ∀ s ∈ y, B.length ≤ s.1 ∧ s.1 < B.length + R'.length) {a c : ℕ × ℕ}
    (ha : y.head? = some a) (hm : c ∈ y) {σ τ : Segment r'}
    (hσ : segmentAt L' (a.1 - B.length, a.2) = some σ)
    (hτ : segmentAt L' (c.1 - B.length, c.2) = some τ) : τ.strand.1 = σ.strand.1 := by
  refine name_of_chain hp (x := y.map fun s => (s.1 - B.length, s.2)) ?_
    (a := (a.1 - B.length, a.2)) (c := (c.1 - B.length, c.2)) (by simp [ha])
    (List.mem_map_of_mem hm) hσ hτ
  have h := isChain_middle hc hin
  rw [List.isChain_iff_getElem] at h ⊢
  intro m hm
  obtain ⟨σ₁, σ₂, h₁, h₂, e⟩ := h m hm
  rw [← hL] at h₁ h₂
  obtain ⟨τ₁, hτ₁, -, -, e₁⟩ := exists_segment_of_rename h₁
  obtain ⟨τ₂, hτ₂, -, e₂, -⟩ := exists_segment_of_rename h₂
  exact ⟨τ₁, τ₂, hτ₁, hτ₂, e₁.trans (e.trans e₂.symm)⟩

/-- Segments of the two sides at one point of a common end have one component. -/
theorem name_eq_of_boundary {L L' : List (TangleLayer r)} {P Q : List (TangleStrand r)}
    (hL : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    (hL' : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L' Q) {σ τ : Segment r}
    (hσ : segmentAt L s = some σ) (hτ : segmentAt L' t = some τ) {X X' : ℕ × ℕ}
    (hX : σ.tail = X ∨ σ.head = X) (hX' : τ.tail = X' ∨ τ.head = X') (hp : X.2 = X'.2)
    (h : X.1 = 0 ∧ X'.1 = 0 ∨ X.1 = L.length ∧ X'.1 = L'.length) :
    τ.strand.1 = σ.strand.1 := by
  have h₁ := regionWord_of_end hL hσ hX
  have h₂ := regionWord_of_end hL' hτ hX'
  rw [← hp] at h₂
  rcases h with ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [e] at h₁
    rw [e'] at h₂
    exact (Prod.mk.inj (Option.some_injective _ (h₂.symm.trans h₁))).1
  · rw [e, (regionWord_eq hL).2] at h₁
    rw [e', (regionWord_eq hL').2] at h₂
    exact (Prod.mk.inj (Option.some_injective _ (h₂.symm.trans h₁))).1

/-- **At corresponding entries** the two sides of a lifted region read one name. -/
theorem name_eq_of_entry {r' : ℕ} {L L' : List (TangleLayer r')} {P Q : List (TangleStrand r')}
    {ρ : Option (Fin r') → Option (Fin r)} (hL : L.map (renameLayer ρ) = R)
    (hL' : L'.map (renameLayer ρ) = R') (hR : R ≠ [])
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q)
    (hp' : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L' Q) {σ τ : Segment r}
    (hσ : segmentAt (B ++ R ++ C) s = some σ) (hτ : segmentAt (B ++ R' ++ C) t = some τ)
    (hs : B.length ≤ s.1 ∧ s.1 < B.length + R.length)
    (ht : B.length ≤ t.1 ∧ t.1 < B.length + R'.length)
    (hb : σ.tail.1 = B.length ∨ σ.tail.1 = B.length + R.length)
    (he : τ.tail = movePoint B.length R.length R'.length σ.tail) {a c : Segment r'}
    (ha : segmentAt L (s.1 - B.length, s.2) = some a)
    (hc : segmentAt L' (t.1 - B.length, t.2) = some c) : c.strand.1 = a.strand.1 := by
  obtain ⟨σ₀, hσ₀, rfl⟩ := exists_segment_middle hσ hs
  obtain ⟨τ₀, hτ₀, rfl⟩ := exists_segment_middle hτ ht
  rw [← hL, segmentAt_rename, ha, Option.map_some, Option.some.injEq] at hσ₀
  rw [← hL', segmentAt_rename, hc, Option.map_some, Option.some.injEq] at hτ₀
  subst hσ₀ hτ₀
  replace he : (B.length + c.tail.1, c.tail.2) =
      movePoint B.length R.length R'.length (B.length + a.tail.1, a.tail.2) := he
  replace hb : B.length + a.tail.1 = B.length ∨ B.length + a.tail.1 = B.length + R.length := hb
  simp only [movePoint, Prod.mk.injEq] at he
  refine name_eq_of_boundary hp hp' ha hc (Or.inl rfl) (Or.inl rfl) he.2.symm ?_
  have hd := List.length_pos_iff.2 hR
  rw [show L.length = R.length by simp [← hL], show L'.length = R'.length by simp [← hL']]
  rcases hb with b | b
  · split_ifs at he <;> exact Or.inl ⟨by omega, by omega⟩
  · split_ifs at he <;> exact Or.inr ⟨by omega, by omega⟩

/-- A segment outside the region has a copy on the other side. -/
theorem moveSegment_spec (hR : R ≠ []) (h : s.1 < B.length ∨ B.length + R.length ≤ s.1)
    {σ : Segment r} (hσ : segmentAt (B ++ R ++ C) s = some σ) :
    ∃ σ', segmentAt (B ++ R' ++ C) (moveLevel B.length R.length R'.length s) = some σ' ∧
      σ'.strand = σ.strand ∧ σ'.tail = movePoint B.length R.length R'.length σ.tail ∧
      σ'.head = movePoint B.length R.length R'.length σ.head :=
  ⟨(σ.strand, movePoint B.length R.length R'.length σ.tail,
      movePoint B.length R.length R'.length σ.head),
    by rw [segmentAt_moveLevel hR h, hσ]; rfl, rfl, rfl, rfl⟩

/-- **A pass has one exit on both sides**: after it the two ways leave at corresponding
segments. -/
theorem next_of_pass {P Q : List (TangleStrand r)} {i : Fin r} (h : IsMoveRegion P R R' Q)
    (hR : R ≠ []) (hR' : R' ≠ [])
    (hT : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim U (B ++ R ++ C) V)
    (hT' : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim U (B ++ R' ++ C) V)
    {x y : List (ℕ × ℕ)} {t' : ℕ × ℕ} (hx : x ≠ []) (hy : y ≠ [])
    (hs : s.1 < B.length ∨ B.length + R.length ≤ s.1)
    (ht : t.1 < B.length ∨ B.length + R.length ≤ t.1)
    (ht' : t'.1 < B.length ∨ B.length + R'.length ≤ t'.1)
    (hname : ∀ σ, segmentAt (B ++ R ++ C) s = some σ → σ.strand.1 = some i)
    (hxin : ∀ a ∈ x, B.length ≤ a.1 ∧ a.1 < B.length + R.length)
    (hyin : ∀ a ∈ y, B.length ≤ a.1 ∧ a.1 < B.length + R'.length)
    (hc : List.IsChain (Follows (B ++ R ++ C)) (s :: x ++ [t]))
    (hc' : List.IsChain (Follows (B ++ R' ++ C))
      (moveLevel B.length R.length R'.length s :: y ++ [t'])) :
    t' = moveLevel B.length R.length R'.length t ∧ IsPass B R R' C x y := by
  obtain ⟨x₀, x₁, rfl⟩ := List.exists_cons_of_ne_nil hx
  obtain ⟨y₀, y₁, rfl⟩ := List.exists_cons_of_ne_nil hy
  obtain ⟨hsx, hcx⟩ := List.isChain_cons_cons.1 hc
  obtain ⟨hsy, hcy⟩ := List.isChain_cons_cons.1 hc'
  rw [List.append_eq, ← List.cons_append] at hcx hcy
  obtain ⟨hcx, -, hxt⟩ := List.isChain_append.1 hcx
  obtain ⟨hcy, -, hyt⟩ := List.isChain_append.1 hcy
  obtain ⟨xl, hxl⟩ := (⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil x₀ x₁)⟩ :
    ∃ a, (x₀ :: x₁).getLast? = some a)
  obtain ⟨yl, hyl⟩ := (⟨_, List.getLast?_eq_some_getLast (List.cons_ne_nil y₀ y₁)⟩ :
    ∃ a, (y₀ :: y₁).getLast? = some a)
  obtain ⟨σs, σ₀, hσs, hσ₀, e₀⟩ := id hsx
  obtain ⟨σs', τ₀, hσs', hτ₀, e₀'⟩ := id hsy
  obtain ⟨σl, ρt, hσl, hρt, el⟩ := hxt xl hxl t rfl
  obtain ⟨τl, ρt', hτl, hρt', el'⟩ := hyt yl hyl t' rfl
  have hxlm := List.mem_of_getLast? hxl
  have hylm := List.mem_of_getLast? hyl
  have hin₀ := hxin x₀ List.mem_cons_self
  have bfirst : σ₀.tail.1 = B.length ∨ σ₀.tail.1 = B.length + R.length :=
    level_of_border hσs hσ₀ hs hin₀ (Or.inr e₀) (Or.inl rfl)
  have blast : σl.head.1 = B.length ∨ σl.head.1 = B.length + R.length :=
    level_of_border hρt hσl ht (hxin _ hxlm) (Or.inl el.symm) (Or.inr rfl)
  have blast' : τl.head.1 = B.length ∨ τl.head.1 = B.length + R'.length :=
    level_of_border hρt' hτl ht' (hyin _ hylm) (Or.inl el'.symm) (Or.inr rfl)
  -- the entry
  obtain ⟨σm, hσm, -, -, hm⟩ := moveSegment_spec (R' := R') hR hs hσs
  obtain rfl := Option.some_injective _ (hσm.symm.trans hσs')
  have entry : τ₀.tail = movePoint B.length R.length R'.length σ₀.tail := by
    rw [← e₀', hm, e₀]
  have hfirst : ∀ a σ, (x₀ :: x₁).head? = some a → segmentAt (B ++ R ++ C) a = some σ →
      σ.tail.1 = B.length ∨ σ.tail.1 = B.length + R.length := by
    intro a σ ha hσ
    obtain rfl : x₀ = a := Option.some_injective _ ha
    obtain rfl := Option.some_injective _ (hσ.symm.trans hσ₀)
    exact bfirst
  have hlast : ∀ a σ, (x₀ :: x₁).getLast? = some a → segmentAt (B ++ R ++ C) a = some σ →
      σ.head.1 = B.length ∨ σ.head.1 = B.length + R.length := by
    intro a σ ha hσ
    obtain rfl : xl = a := Option.some_injective _ (hxl.symm.trans ha)
    obtain rfl := Option.some_injective _ (hσ.symm.trans hσl)
    exact blast
  refine ⟨?_, List.cons_ne_nil _ _, List.cons_ne_nil _ _, hxin, hyin, hcx, hcy,
    fun a c ha hc => ?_, hlast⟩
  swap
  · obtain rfl : x₀ = a := Option.some_injective _ ha
    obtain rfl : y₀ = c := Option.some_injective _ hc
    exact ⟨σ₀, τ₀, hσ₀, hτ₀, bfirst, entry⟩
  -- the new name on both sides
  have n₀ : σ₀.strand.1 = some i := (follows_name hT hsx hσs hσ₀).symm.trans (hname _ hσs)
  obtain ⟨P₁, Q₁, L, L', hLL', -, -, hmap, hmap', hcol⟩ :=
    exists_coloured (B := B) (C := C) h hR (i := i) (S := x₀ :: x₁)
      (fun a ha σ hσ => (name_of_chain hT hcx rfl ha hσ₀ hσ).trans n₀)
      (fun a a' ha ha' hf => mem_of_follows hT hcx hfirst hlast ha ha' hf)
  obtain ⟨E, F, M, M', p, q, -, -, -, hLP, hLP', -⟩ := id hLL'
  have hlen : L.length = R.length := by simp [← hmap]
  have hlen' : L'.length = R'.length := by simp [← hmap']
  have hd := List.length_pos_iff.2 hR
  have hd' := List.length_pos_iff.2 hR'
  obtain ⟨σ₀r, hσ₀r, eσ₀⟩ := exists_segment_middle hσ₀ hin₀
  obtain ⟨τ₀r, hτ₀r, eτ₀⟩ := exists_segment_middle hτ₀ (hyin y₀ List.mem_cons_self)
  obtain ⟨τlr, hτlr, eτl⟩ := exists_segment_middle hτl (hyin _ hylm)
  rw [← hmap] at hσ₀r
  rw [← hmap'] at hτ₀r hτlr
  obtain ⟨a₀, ha₀, -, ta₀, -⟩ := exists_segment_of_rename hσ₀r
  obtain ⟨c₀, hc₀, -, tc₀, -⟩ := exists_segment_of_rename hτ₀r
  obtain ⟨cl, hcl, -, -, hcl'⟩ := exists_segment_of_rename hτlr
  have Tσ₀ : σ₀.tail = (B.length + a₀.tail.1, a₀.tail.2) := by rw [eσ₀, ta₀]; rfl
  have Tτ₀ : τ₀.tail = (B.length + c₀.tail.1, c₀.tail.2) := by rw [eτ₀, tc₀]; rfl
  have Hτl : τl.head = (B.length + cl.head.1, cl.head.2) := by rw [eτl, hcl']; rfl
  have nc₀ : c₀.strand.1 = some (Fin.last r) := by
    rw [name_eq_of_entry hmap hmap' hR hLP hLP' hσ₀ hτ₀ hin₀ (hyin y₀ List.mem_cons_self) bfirst
      entry ha₀ hc₀, hcol _ _ ha₀]
    simp [Nat.add_sub_cancel' hin₀.1]
  have ncl : cl.strand.1 = some (Fin.last r) :=
    (name_lift hmap' hLP' hcy hyin rfl hylm hc₀ hcl).trans nc₀
  -- the segment of the first side at the exit of the second
  obtain ⟨j, u, ω, hω, hXω, hXlev⟩ : ∃ j u ω, segmentAt L (j, u) = some ω ∧
      (∃ X, (ω.tail = X ∨ ω.head = X) ∧ X.2 = cl.head.2 ∧
        (X.1 = 0 ∧ cl.head.1 = 0 ∨ X.1 = L.length ∧ cl.head.1 = L'.length)) ∧
      (j = 0 ∨ j + 1 = L.length) := by
    have hword := regionWord_of_end hLP' hcl (Or.inr rfl : cl.tail = cl.head ∨ cl.head = cl.head)
    have hp := (List.getElem?_eq_some_iff.1 hword).1
    rw [Hτl] at blast'
    rcases blast' with b | b <;> simp only at b
    · rw [show cl.head.1 = 0 by omega] at hp
      have e := (regionWord_eq hLP).1 0 L[0] (List.getElem?_eq_getElem (by omega))
      simp only [regionWord] at hp e
      obtain ⟨u, ω, hω, hX⟩ := (exists_segment_of_mem (L := L) (p := cl.head.2) (j := 0)
        (List.getElem?_eq_getElem (by omega))).1 (e ▸ hp)
      exact ⟨0, u, ω, hω, ⟨_, hX, rfl, Or.inl ⟨rfl, by omega⟩⟩, Or.inl rfl⟩
    · obtain ⟨d₀, hd₀⟩ := Nat.exists_eq_succ_of_ne_zero (show L.length ≠ 0 by omega)
      rw [show cl.head.1 = L'.length by omega, (regionWord_eq hLP').2,
        ← (regionWord_eq hLP).2, hd₀] at hp
      simp only [regionWord, List.getElem?_eq_getElem (show d₀ < L.length by omega),
        Option.elim_some] at hp
      obtain ⟨u, ω, hω, hX⟩ := (exists_segment_of_mem (L := L) (p := cl.head.2) (j := d₀)
        (List.getElem?_eq_getElem (by omega))).2 hp
      exact ⟨d₀, u, ω, hω, ⟨_, hX, rfl, Or.inr ⟨hd₀.symm, by omega⟩⟩, Or.inr (by omega)⟩
  obtain ⟨X, hX, hX2, hX1⟩ := hXω
  have nω : ω.strand.1 = some (Fin.last r) :=
    (name_eq_of_boundary hLP hLP' hω hcl hX (Or.inr rfl) hX2 hX1).symm.trans ncl
  have hmem := (hcol _ _ hω).1 nω
  obtain ⟨m, hm', em⟩ := List.getElem_of_mem hmem
  -- it is the exit of the first side
  have hωR : segmentAt R (j, u) = some (ω.rename (mergeName i)) := by
    rw [← hmap, segmentAt_rename, hω]; rfl
  obtain ⟨ω', hω', Tω, Hω⟩ : ∃ ω', segmentAt (B ++ R ++ C) (B.length + j, u) = some ω' ∧
      ω'.tail = (B.length + ω.tail.1, ω.tail.2) ∧ ω'.head = (B.length + ω.head.1, ω.head.2) :=
    ⟨_, by rw [segmentAt_shift B R C (segmentAt_ends hωR).2.2.2, hωR]; rfl, rfl, rfl⟩
  have mv : movePoint B.length R.length R'.length (B.length + X.1, X.2) = τl.head := by
    rw [Hτl, hlen, hlen'] at *
    simp only [movePoint, Prod.mk.injEq]
    exact ⟨by split_ifs <;> omega, hX2⟩
  have bX : B.length + X.1 = B.length ∨ B.length + X.1 = B.length + R.length := by omega
  have hXend : ω'.tail = (B.length + X.1, X.2) ∨ ω'.head = (B.length + X.1, X.2) := by
    rw [Tω, Hω]
    rcases hX with rfl | rfl <;> simp
  have exit : σl.head = (B.length + X.1, X.2) := by
    rcases hXend with hE | hE
    · exfalso
      cases m with
      | zero =>
        simp only [List.getElem_cons_zero] at em
        rw [← em] at hω'
        obtain rfl := Option.some_injective _ (hω'.symm.trans hσ₀)
        rw [hE, mv] at entry
        have := eq_of_border hτ₀ hτl (hyin y₀ List.mem_cons_self) (hyin _ hylm) (Or.inl entry)
          (Or.inr rfl) blast'
        subst this
        obtain rfl := Option.some_injective _ (hτ₀.symm.trans hτl)
        exact (segmentAt_ends hτ₀).1 entry
      | succ m =>
        obtain ⟨ρ, ρ', hρ, hρ', e⟩ := List.isChain_iff_getElem.1 hcx m hm'
        rw [em, hω'] at hρ'
        obtain rfl := Option.some_injective _ hρ'
        have := eq_of_border hρ hω' (hxin _ (List.getElem_mem _))
          (hxin _ hmem) (Or.inr (e.trans hE)) (Or.inl hE) bX
        rw [this] at hρ
        obtain rfl := Option.some_injective _ (hρ.symm.trans hω')
        exact (segmentAt_ends hρ).1 e.symm
    · by_cases hl : m + 1 < (x₀ :: x₁).length
      · exfalso
        obtain ⟨ρ, ρ', hρ, hρ', e⟩ := List.isChain_iff_getElem.1 hcx m hl
        rw [em, hω'] at hρ
        obtain rfl := Option.some_injective _ hρ
        have := eq_of_border hρ' hω' (hxin _ (List.getElem_mem _))
          (hxin _ hmem) (Or.inl (e.symm.trans hE)) (Or.inr hE) bX
        rw [this] at hρ'
        obtain rfl := Option.some_injective _ (hρ'.symm.trans hω')
        exact (segmentAt_ends hρ').1 e.symm
      · obtain rfl : xl = (B.length + j, u) := by
          rw [List.getLast?_eq_getElem?, show (x₀ :: x₁).length - 1 = m by omega,
            List.getElem?_eq_getElem hm', em] at hxl
          exact (Option.some_injective _ hxl).symm
        obtain rfl := Option.some_injective _ (hσl.symm.trans hω')
        exact hE
  obtain ⟨ρm, hρm, -, htm, -⟩ := moveSegment_spec (R' := R') hR ht hρt
  exact eq_of_sharedEnd hT' hρt' hρm (Or.inl (by rw [← el', htm, ← el, exit, mv]))

/-- A chain cut at one of its inner terms. -/
theorem isChain_cut {α : Type*} {f : α → α → Prop} {a t z : α} {y rest : List α}
    (h : List.IsChain f (a :: (y ++ t :: rest) ++ [z])) :
    List.IsChain f (a :: y ++ [t]) ∧ List.IsChain f (t :: rest ++ [z]) := by
  rw [show a :: (y ++ t :: rest) ++ [z] = (a :: y) ++ t :: (rest ++ [z]) by simp,
    List.isChain_split] at h
  exact h

/-- A way from inside is cut before its first segment outside. -/
theorem exists_cut_outside (b d : ℕ) : ∀ l : List (ℕ × ℕ),
    (∀ a ∈ l, b ≤ a.1 ∧ a.1 < b + d) ∨ ∃ x t rest, l = x ++ t :: rest ∧
      (∀ a ∈ x, b ≤ a.1 ∧ a.1 < b + d) ∧ (t.1 < b ∨ b + d ≤ t.1)
  | [] => .inl (by simp)
  | a :: l => by
    by_cases ha : b ≤ a.1 ∧ a.1 < b + d
    · rcases exists_cut_outside b d l with h | ⟨x, t, rest, rfl, hx, ht⟩
      · exact .inl (List.forall_mem_cons.2 ⟨ha, h⟩)
      · exact .inr ⟨a :: x, t, rest, rfl, List.forall_mem_cons.2 ⟨ha, hx⟩, ht⟩
    · exact .inr ⟨[], a, l, rfl, by simp, by omega⟩

/-- **One step of the two ways**: from corresponding segments outside to the next ones outside. -/
theorem next_outside {P Q : List (TangleStrand r)} {i : Fin r} (h : IsMoveRegion P R R' Q)
    (hR : R ≠ []) (hR' : R' ≠ [])
    (hT : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim U (B ++ R ++ C) V)
    (hT' : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim U (B ++ R' ++ C) V)
    {x y : List (ℕ × ℕ)} {t' : ℕ × ℕ}
    (hs : s.1 < B.length ∨ B.length + R.length ≤ s.1)
    (ht : t.1 < B.length ∨ B.length + R.length ≤ t.1)
    (ht' : t'.1 < B.length ∨ B.length + R'.length ≤ t'.1)
    (hname : ∀ σ, segmentAt (B ++ R ++ C) s = some σ → σ.strand.1 = some i)
    (hxin : ∀ a ∈ x, B.length ≤ a.1 ∧ a.1 < B.length + R.length)
    (hyin : ∀ a ∈ y, B.length ≤ a.1 ∧ a.1 < B.length + R'.length)
    (hc : List.IsChain (Follows (B ++ R ++ C)) (s :: x ++ [t]))
    (hc' : List.IsChain (Follows (B ++ R' ++ C))
      (moveLevel B.length R.length R'.length s :: y ++ [t'])) :
    t' = moveLevel B.length R.length R'.length t ∧ (x = [] ∧ y = [] ∨ IsPass B R R' C x y) := by
  rcases x with _ | ⟨x₀, x₁⟩
  · have hst := follows_moveLevel (R' := R') hR hs ht (List.isChain_pair.1 hc)
    rcases y with _ | ⟨y₀, y₁⟩
    · exact ⟨follows_right_unique hT' (List.isChain_pair.1 hc') hst, .inl ⟨rfl, rfl⟩⟩
    · have e := follows_right_unique hT' (List.isChain_cons_cons.1 hc').1 hst
      have := hyin y₀ List.mem_cons_self
      have := moveLevel_outside (d' := R'.length) ht
      rw [e] at *
      omega
  · rcases y with _ | ⟨y₀, y₁⟩
    · have hst := follows_moveLevel (R' := R) hR' (moveLevel_outside hs) ht'
        (List.isChain_pair.1 hc')
      rw [moveLevel_moveLevel hs] at hst
      have e := follows_right_unique hT (List.isChain_cons_cons.1 hc).1 hst
      have := hxin x₀ List.mem_cons_self
      have := moveLevel_outside (d' := R.length) ht'
      rw [e] at *
      omega
    · obtain ⟨e, hp⟩ := next_of_pass h hR hR' hT hT' (List.cons_ne_nil _ _)
        (List.cons_ne_nil _ _) hs ht ht' hname hxin hyin hc hc'
      exact ⟨e, .inr hp⟩

/-- A pair of parts of the two ways. -/
def IsPassPair (B R R' C : List (TangleLayer r)) (z : List (ℕ × ℕ) × List (ℕ × ℕ)) : Prop :=
  (∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ z.1 = [s] ∧
    z.2 = [moveLevel B.length R.length R'.length s]) ∨ IsPass B R R' C z.1 z.2

/-- A pair of parts of the two ways consists of corresponding parts. -/
theorem IsPassPair.corresponds {z : List (ℕ × ℕ) × List (ℕ × ℕ)} (h : IsPassPair B R R' C z) :
    Corresponds B.length R.length R'.length z.1 z.2 :=
  h.imp id fun ⟨a, b, c, d, _⟩ => ⟨a, b, c, d⟩

/-- The first part of a pair is one segment outside. -/
def IsOutsidePair (B R : List (TangleLayer r)) (z : List (ℕ × ℕ) × List (ℕ × ℕ)) : Prop :=
  ∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ z.1 = [s]

/-- **The ways between two segments outside** are cut into corresponding parts, of which no two
neighbours are passes. -/
theorem exists_passPairs {P Q : List (TangleStrand r)} {i : Fin r} (h : IsMoveRegion P R R' Q)
    (hR : R ≠ []) (hR' : R' ≠ [])
    (hT : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim U (B ++ R ++ C) V)
    (hT' : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim U (B ++ R' ++ C) V)
    {s₀ : ℕ × ℕ} (hs₀ : s₀.1 < B.length ∨ B.length + R.length ≤ s₀.1) :
    ∀ (n : ℕ) {s : ℕ × ℕ} {l l' : List (ℕ × ℕ)}, l.length ≤ n →
      (s.1 < B.length ∨ B.length + R.length ≤ s.1) →
      (∀ a ∈ s :: l, ∀ σ, segmentAt (B ++ R ++ C) a = some σ → σ.strand.1 = some i) →
      List.IsChain (Follows (B ++ R ++ C)) (s :: l ++ [s₀]) →
      List.IsChain (Follows (B ++ R' ++ C)) (moveLevel B.length R.length R'.length s :: l' ++
        [moveLevel B.length R.length R'.length s₀]) →
      s₀ ∉ l → moveLevel B.length R.length R'.length s₀ ∉ l' →
      ∃ ps : List (List (ℕ × ℕ) × List (ℕ × ℕ)), l = (ps.map Prod.fst).flatten ∧
        l' = (ps.map Prod.snd).flatten ∧ (∀ z ∈ ps, IsPassPair B R R' C z) ∧
        List.IsChain (fun z z' => IsOutsidePair B R z ∨ IsOutsidePair B R z') ps := by
  intro n
  induction n with
  | zero =>
    intro s l l' hn hs hname hc hc' h0 h0'
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hn)
    rcases exists_cut_outside B.length R'.length l' with hy | ⟨y, t', rest', rfl, hy, ht'⟩
    · rcases (next_outside h hR hR' hT hT' hs hs₀ (moveLevel_outside hs₀)
        (hname s List.mem_cons_self) (x := []) (by simp) hy hc hc').2 with ⟨-, rfl⟩ | hp
      · exact ⟨[], rfl, rfl, by simp, List.isChain_nil⟩
      · exact absurd rfl hp.1
    · have hc'' := (isChain_cut hc').1
      have e := (next_outside h hR hR' hT hT' hs hs₀ ht' (hname s List.mem_cons_self) (x := [])
        (by simp) hy hc hc'').1
      exact absurd (List.mem_append_right y (e ▸ List.mem_cons_self)) h0'
  | succ n ih =>
    intro s l l' hn hs hname hc hc' h0 h0'
    rcases exists_cut_outside B.length R.length l with hx | ⟨x, t, rest, rfl, hx, ht⟩
    · rcases exists_cut_outside B.length R'.length l' with hy | ⟨y, t', rest', rfl, hy, ht'⟩
      · rcases (next_outside h hR hR' hT hT' hs hs₀ (moveLevel_outside hs₀)
          (hname s List.mem_cons_self) hx hy hc hc').2 with ⟨rfl, rfl⟩ | hp
        · exact ⟨[], rfl, rfl, by simp, List.isChain_nil⟩
        · exact ⟨[(l, l')], by simp, by simp, by simpa using .inr hp, List.isChain_singleton _⟩
      · have hc'' := (isChain_cut hc').1
        have e := (next_outside h hR hR' hT hT' hs hs₀ ht' (hname s List.mem_cons_self) hx hy hc
          hc'').1
        exact absurd (List.mem_append_right y (e ▸ List.mem_cons_self)) h0'
    · have hc₁ := (isChain_cut hc).1
      rcases exists_cut_outside B.length R'.length l' with hy | ⟨y, t', rest', rfl, hy, ht'⟩
      · have e := (next_outside h hR hR' hT hT' hs ht (moveLevel_outside hs₀)
          (hname s List.mem_cons_self) hx hy hc₁ hc').1
        have e' := congrArg (moveLevel B.length R'.length R.length) e
        rw [moveLevel_moveLevel hs₀, moveLevel_moveLevel ht] at e'
        exact absurd (List.mem_append_right x (e' ▸ List.mem_cons_self)) h0
      · have hc₁' := (isChain_cut hc').1
        obtain ⟨rfl, hp⟩ := next_outside h hR hR' hT hT' hs ht ht' (hname s List.mem_cons_self)
          hx hy hc₁ hc₁'
        obtain ⟨ps, rfl, rfl, hps, hch⟩ := ih (s := t) (l := rest) (l' := rest')
          (by simp only [List.length_append, List.length_cons] at hn; omega) ht
          (fun a ha => hname a (List.mem_cons_of_mem _ (List.mem_append_right x ha)))
          (isChain_cut hc).2 (isChain_cut hc').2
          (fun ha => h0 (List.mem_append_right x (List.mem_cons_of_mem _ ha)))
          (fun ha => h0' (List.mem_append_right y (List.mem_cons_of_mem _ ha)))
        have hps' : ∀ z ∈ ([t], [moveLevel B.length R.length R'.length t]) :: ps,
            IsPassPair B R R' C z :=
          List.forall_mem_cons.2 ⟨.inl ⟨t, ht, rfl, rfl⟩, hps⟩
        have hch' : List.IsChain (fun z z' => IsOutsidePair B R z ∨ IsOutsidePair B R z')
            (([t], [moveLevel B.length R.length R'.length t]) :: ps) :=
          List.isChain_cons.2 ⟨fun _ _ => .inl ⟨t, ht, rfl⟩, hch⟩
        rcases hp with ⟨rfl, rfl⟩ | hp
        · exact ⟨_, by simp, by simp, hps', hch'⟩
        · exact ⟨(x, y) :: ([t], [moveLevel B.length R.length R'.length t]) :: ps, by simp,
            by simp, List.forall_mem_cons.2 ⟨.inr hp, hps'⟩,
            List.isChain_cons_cons.2 ⟨.inr ⟨t, ht, rfl⟩, hch'⟩⟩

/-- The way around a component may start at any of its segments. -/
theorem exists_circuit_from {L : List (TangleLayer r)} {i : Fin r} {path : List (ℕ × ℕ)}
    (h : IsCircuit L i path) (hs : s ∈ path) :
    ∃ l, IsCircuit L i (s :: l) ∧ s ∉ l ∧ List.IsChain (Follows L) (s :: l ++ [s]) := by
  obtain ⟨⟨-, hnd, hnm, hch⟩, hall⟩ := h
  obtain ⟨a, c, rfl⟩ := List.append_of_mem hs
  have perm : (s :: c ++ a).Perm (a ++ s :: c) := List.perm_append_comm
  have hnd' := perm.nodup_iff.2 hnd
  have hch' : List.IsChain (Follows L) (s :: (c ++ a) ++ [s]) := by
    rcases a with _ | ⟨a₀, a₁⟩
    · simpa using hch
    · simp only [List.cons_append, List.take_succ_cons, List.take_zero] at hch
      rw [show a₀ :: (a₁ ++ s :: c ++ [a₀]) = (a₀ :: a₁) ++ ((s :: c) ++ [a₀]) by simp] at hch
      obtain ⟨h₁, h₂, h₁₂⟩ := List.isChain_append.1 hch
      have h₃ : List.IsChain (Follows L) (a₀ :: a₁ ++ [s]) :=
        List.isChain_append.2 ⟨h₁, List.isChain_singleton _, fun p hp q hq =>
          h₁₂ p hp q (by simpa using hq)⟩
      rw [show s :: (c ++ a₀ :: a₁) ++ [s] = (s :: c) ++ ((a₀ :: a₁) ++ [s]) by simp]
      obtain ⟨h₄, -, h₅⟩ := List.isChain_append.1 h₂
      exact List.isChain_append.2 ⟨h₄, h₃, fun p hp q hq => h₅ p hp q (by simpa using hq)⟩
  refine ⟨c ++ a, ⟨⟨List.cons_ne_nil _ _, hnd', fun x hx => hnm x (perm.mem_iff.1 hx), ?_⟩,
    fun x σ hx hi => perm.mem_iff.2 (hall x σ hx hi)⟩, (List.nodup_cons.1 hnd').1, hch'⟩
  simpa using hch'

/-- **Each component has a segment outside the region.** -/
theorem exists_outside_segment {u v : List Bool} {T : FramedTangle r u v}
    {P Q : List (TangleStrand r)} (h : IsMoveRegion P R R' Q) (hR : R ≠ [])
    (eT : T.layers = B ++ R ++ C) (i : Fin r) :
    ∃ s σ, segmentAt T.layers s = some σ ∧ σ.strand.1 = some i ∧
      (s.1 < B.length ∨ B.length + R.length ≤ s.1) := by
  obtain ⟨path, ⟨hne, -, hnm, -⟩, -⟩ := T.exists_circuit i
  obtain ⟨s, path, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨σ, hσ, hi⟩ := hnm s List.mem_cons_self
  by_cases hin : B.length ≤ s.1 ∧ s.1 < B.length + R.length
  swap
  · exact ⟨s, σ, hσ, hi, by omega⟩
  rw [eT] at hσ
  obtain ⟨σ₀, hσ₀, rfl⟩ := exists_segment_middle hσ hin
  obtain ⟨l, hl, hσl⟩ := segmentAt_eq_some.1 hσ₀
  have hmem : some i ∈ (P ++ Q).map Prod.fst := by
    obtain ⟨x, hx, e⟩ : ∃ x ∈ l.dom TangleStrand.reverse PEmpty.elim ++
        l.cod TangleStrand.reverse PEmpty.elim, x.1 = σ₀.strand.1 := by
      rcases ((isEnd_layerSegments hσl).1 σ₀.tail).1 (Or.inl rfl) with ⟨-, e⟩ | ⟨-, e⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_of_getElem? (getElem?_bottomStrand hσl e)), rfl⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_of_getElem? (getElem?_topStrand hσl e)), rfl⟩
    have := h.names_mem l (List.mem_append_left _ (List.mem_of_getElem? hl)) x hx
    rwa [e, show σ₀.strand.1 = some i from hi] at this
  simp only [List.mem_map, List.mem_append] at hmem
  obtain ⟨x, hx, hxi⟩ := hmem
  have hp := T.isPath
  rw [eT] at hp
  obtain ⟨E, F, M, M', p, q, -, -, -, hPR, -, -⟩ := id h
  obtain ⟨S₂, hBR, hC⟩ := isPath_cut_layers hp
  obtain ⟨S₁, hB, hR₁⟩ := isPath_cut_layers hBR
  obtain ⟨l₀, R₀, rfl⟩ := List.exists_cons_of_ne_nil hR
  obtain rfl : S₁ = P := hR₁.1.trans hPR.1.symm
  obtain rfl : S₂ = Q := isPath_eq_end hR₁ hPR
  obtain ⟨j, l', hj, hjl, hxl⟩ : ∃ j l', (j < B.length ∨ B.length + (l₀ :: R₀).length ≤ j) ∧
      T.layers[j]? = some l' ∧ x ∈ l'.dom TangleStrand.reverse PEmpty.elim ++
        l'.cod TangleStrand.reverse PEmpty.elim := by
    rcases hx with hx | hx
    · rcases List.eq_nil_or_concat B with rfl | ⟨B₀, l', rfl⟩
      · rw [← hB] at hx
        simp only [List.mem_map] at hx
        obtain ⟨b, -, rfl⟩ := hx
        simp at hxi
      · rw [List.concat_eq_append] at hB eT
        obtain ⟨S, hS, e₁, e₂⟩ := isPath_cut_layers hB
        exact ⟨B₀.length, l', Or.inl (by simp), by simp [eT],
          List.mem_append_right _ (by rwa [show l'.cod TangleStrand.reverse PEmpty.elim = S₁
            from e₂])⟩
    · rcases C with _ | ⟨l', C₀⟩
      · obtain rfl : S₂ = v.map fun b => (none, b) := hC
        simp only [List.mem_map] at hx
        obtain ⟨b, -, rfl⟩ := hx
        simp at hxi
      · exact ⟨B.length + (l₀ :: R₀).length, l', Or.inr le_rfl,
          by rw [eT, List.getElem?_append_right (by simp)]; simp,
          List.mem_append_left _ (hC.1 ▸ hx)⟩
  rcases List.mem_append.1 hxl with hd | hd
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨t, τ, hτ, hX⟩ := (exists_segment_of_mem (L := T.layers) (p := k) hjl).1 hk
    obtain ⟨l'', hl'', hτl⟩ := segmentAt_eq_some.1 hτ
    obtain rfl := Option.some_injective _ (hjl.symm.trans hl'')
    refine ⟨(j, t), τ, hτ, ?_, hj⟩
    have e := (((isEnd_layerSegments hτl).1 (j, k)).1 hX).resolve_right (fun h => by
      simpa using h.1)
    have e' := getElem?_bottomStrand hτl e.2
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e'
    rw [← hxi, e']
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hd
    obtain ⟨t, τ, hτ, hX⟩ := (exists_segment_of_mem (L := T.layers) (p := k) hjl).2 hk
    obtain ⟨l'', hl'', hτl⟩ := segmentAt_eq_some.1 hτ
    obtain rfl := Option.some_injective _ (hjl.symm.trans hl'')
    refine ⟨(j, t), τ, hτ, ?_, hj⟩
    have e := (((isEnd_layerSegments hτl).1 (j + 1, k)).1 hX).resolve_left (fun h => by
      simpa using h.1)
    have e' := getElem?_topStrand hτl e.2
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at e'
    rw [← hxi, e']

/-- Parts of a way without repetition that share a segment are one. -/
theorem part_unique {α β : Type*} {f : α → List β} {a : β} :
    ∀ {ps : List α}, (ps.map f).flatten.Nodup → ∀ {z z' : α}, z ∈ ps → z' ∈ ps → a ∈ f z →
      a ∈ f z' → z = z'
  | [], _, _, _, h, _, _, _ => by simp at h
  | p :: ps, hnd, z, z', h, h', ha, ha' => by
    simp only [List.map_cons, List.flatten_cons, List.nodup_append] at hnd
    have hf : ∀ {w}, w ∈ ps → a ∈ f w → a ∈ (ps.map f).flatten := fun hw ha =>
      List.mem_flatten.2 ⟨_, List.mem_map_of_mem hw, ha⟩
    rcases List.mem_cons.1 h with e | h <;> rcases List.mem_cons.1 h' with e' | h'
    · exact e.trans e'.symm
    · exact absurd rfl (hnd.2.2 a (e ▸ ha) a (hf h' ha'))
    · exact absurd rfl (hnd.2.2 a (e' ▸ ha') a (hf h ha))
    · exact part_unique hnd.2.1 h h' ha ha'

/-- **The first passes told apart on both sides.** -/
theorem exists_coloured_prefix {P Q : List (TangleStrand r)} (h : IsMoveRegion P R R' Q)
    (hR : R ≠ [])
    (hT : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim U (B ++ R ++ C) V) {i : Fin r}
    {ps : List (List (ℕ × ℕ) × List (ℕ × ℕ))} (hps : ∀ z ∈ ps, IsPassPair B R R' C z)
    (hM : IsCircuit (B ++ R ++ C) i (ps.map Prod.fst).flatten)
    (hM' : IsCircuit (B ++ R' ++ C) i (ps.map Prod.snd).flatten) (n : ℕ) :
    ∃ (P₁ Q₁ : List (TangleStrand (r + 1))) (L L' : List (TangleLayer (r + 1))),
      IsMoveRegion P₁ L L' Q₁ ∧ P₁.map (renameStrand (mergeName i)) = P ∧
      Q₁.map (renameStrand (mergeName i)) = Q ∧ L.map (renameLayer (mergeName i)) = R ∧
      L'.map (renameLayer (mergeName i)) = R' ∧
      (∀ s σ, segmentAt L s = some σ → (σ.strand.1 = some (Fin.last r) ↔
        (B.length + s.1, s.2) ∈ ((ps.take n).map Prod.fst).flatten)) ∧
      ∀ s σ, segmentAt L' s = some σ → (σ.strand.1 = some (Fin.last r) ↔
        (B.length + s.1, s.2) ∈ ((ps.take n).map Prod.snd).flatten) := by
  have sub : ∀ {z : List (ℕ × ℕ) × List (ℕ × ℕ)}, z ∈ ps.take n → z ∈ ps :=
    fun hz => List.mem_of_mem_take hz
  have pass : ∀ {z : List (ℕ × ℕ) × List (ℕ × ℕ)} {a : ℕ × ℕ}, z ∈ ps → a ∈ z.1 →
      (B.length ≤ a.1 ∧ a.1 < B.length + R.length) → IsPass B R R' C z.1 z.2 := by
    intro z a hz ha hin
    refine (hps z hz).resolve_left ?_
    rintro ⟨s, hs, e, -⟩
    rw [e, List.mem_singleton] at ha
    subst ha
    omega
  obtain ⟨P₁, Q₁, L, L', hLL, hP, hQ, hmap, hmap', hcol⟩ :=
    exists_coloured (B := B) (C := C) h hR (i := i) (S := ((ps.take n).map Prod.fst).flatten)
      (fun a ha σ hσ => by
        obtain ⟨σ', hσ', hi⟩ := hM.1.2.2.1 a (by
          obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 ha
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl
          exact List.mem_flatten.2 ⟨_, List.mem_map_of_mem (sub hz), hal⟩)
        rwa [Option.some_injective _ (hσ.symm.trans hσ')])
      (fun s t hs ht hf => by
        simp only [List.mem_flatten, List.mem_map]
        constructor <;> rintro ⟨_, ⟨z, hz, rfl⟩, hm⟩ <;> refine ⟨_, ⟨z, hz, rfl⟩, ?_⟩
        all_goals
          obtain ⟨hne, hne', hin, -, hc, -, hfirst, hlast⟩ :=
            pass (sub hz) hm (by assumption)
          have hf' : ∀ a σ, z.1.head? = some a → segmentAt (B ++ R ++ C) a = some σ →
              σ.tail.1 = B.length ∨ σ.tail.1 = B.length + R.length := by
            intro a σ ha hσ
            obtain ⟨σ', -, hσ', -, b, -⟩ := hfirst a _ ha (List.head?_eq_some_head hne')
            rwa [Option.some_injective _ (hσ.symm.trans hσ')]
          have := mem_of_follows hT hc hf' hlast hs ht hf
          tauto)
  refine ⟨P₁, Q₁, L, L', hLL, hP, hQ, hmap, hmap', hcol, fun s σ hσ => ?_⟩
  obtain ⟨E, F, M, M', p, q, -, -, -, hLP, hLP', -⟩ := id hLL
  have hR'σ : segmentAt R' s = some (σ.rename (mergeName i)) := by
    rw [← hmap', segmentAt_rename, hσ]; rfl
  have hin : s.1 < R'.length := (segmentAt_ends hR'σ).2.2.2
  have hσT : segmentAt (B ++ R' ++ C) (B.length + s.1, s.2) =
      some ((σ.rename (mergeName i)).up B.length) := by
    rw [segmentAt_shift B R' C hin, hR'σ]; rfl
  by_cases hmem : (B.length + s.1, s.2) ∈ (ps.map Prod.snd).flatten
  swap
  · refine ⟨fun hl => absurd (hM'.2 _ _ hσT ?_) hmem, fun hm => absurd ?_ hmem⟩
    · simp [Segment.up, Segment.rename, Segment.strand, renameStrand,
        show σ.1.1 = some (Fin.last r) from hl]
    · obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 hm
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl
      exact List.mem_flatten.2 ⟨_, List.mem_map_of_mem (sub hz), hal⟩
  obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 hmem
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl
  obtain ⟨hx, hy, hxin, hyin, -, hcy, hfirst, -⟩ : IsPass B R R' C z.1 z.2 := by
    refine (hps z hz).resolve_left ?_
    rintro ⟨a, ha, -, e⟩
    rw [e, List.mem_singleton] at hal
    have := moveLevel_outside (d' := R'.length) ha
    rw [← hal] at this
    dsimp only at this
    omega
  obtain ⟨σ₀, τ₀, hσ₀, hτ₀, bfirst, entry⟩ := hfirst _ _ (List.head?_eq_some_head hx)
    (List.head?_eq_some_head hy)
  have hx₀ := hxin _ (List.head_mem hx)
  obtain ⟨σr, hσr, eσ⟩ := exists_segment_middle hσ₀ hx₀
  obtain ⟨τr, hτr, eτ⟩ := exists_segment_middle hτ₀ (hyin _ (List.head_mem hy))
  rw [← hmap] at hσr
  rw [← hmap'] at hτr
  obtain ⟨a₀, ha₀, -, ta₀, -⟩ := exists_segment_of_rename hσr
  obtain ⟨c₀, hc₀, -, tc₀, -⟩ := exists_segment_of_rename hτr
  have e₁ : σ.strand.1 = c₀.strand.1 :=
    name_lift hmap' hLP' hcy hyin (List.head?_eq_some_head hy) hal hc₀ (by simpa using hσ)
  have e₂ : c₀.strand.1 = a₀.strand.1 :=
    name_eq_of_entry hmap hmap' hR hLP hLP' hσ₀ hτ₀ hx₀ (hyin _ (List.head_mem hy)) bfirst entry
      ha₀ hc₀
  rw [e₁, e₂, hcol _ _ ha₀, Nat.add_sub_cancel' hx₀.1]
  simp only [List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, hm⟩
    obtain rfl := part_unique hM.1.2.1 hz (sub hw) (List.head_mem hx) hm
    exact ⟨_, ⟨z, hw, rfl⟩, hal⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, hm⟩
    obtain rfl := part_unique hM'.1.2.1 hz (sub hw) hal hm
    exact ⟨_, ⟨z, hw, rfl⟩, List.head_mem hx⟩

/-- **Markings of the two sides of a move whose ways correspond**: outside segments and passes
one to one, the marks outside, no two passes in a row, and the first passes told apart on both
sides at once. -/
theorem exists_corresponding_markings {u v : List Bool} {T T' : FramedTangle r u v}
    {P Q : List (TangleStrand r)} (h : IsMoveRegion P R R' Q) (hR : R ≠ []) (hR' : R' ≠ [])
    (eT : T.layers = B ++ R ++ C) (eT' : T'.layers = B ++ R' ++ C) :
    ∃ (M : TangleMarking T) (M' : TangleMarking T'), ∀ i,
      ∃ ps : List (List (ℕ × ℕ) × List (ℕ × ℕ)),
        M.path i = (ps.map Prod.fst).flatten ∧ M'.path i = (ps.map Prod.snd).flatten ∧
        (∀ p ∈ ps, Corresponds B.length R.length R'.length p.1 p.2) ∧
        (∀ p ∈ ps.head?, ∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ p.1 = [s]) ∧
        (∀ m, ∀ hm : m + 1 < ps.length,
          (∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ ps[m].1 = [s]) ∨
            ∃ s, (s.1 < B.length ∨ B.length + R.length ≤ s.1) ∧ ps[m + 1].1 = [s]) ∧
        ∀ n ≤ ps.length, ∃ (P₁ Q₁ : List (TangleStrand (r + 1)))
          (L L' : List (TangleLayer (r + 1))),
          IsMoveRegion P₁ L L' Q₁ ∧ P₁.map (renameStrand (mergeName i)) = P ∧
          Q₁.map (renameStrand (mergeName i)) = Q ∧ L.map (renameLayer (mergeName i)) = R ∧
          L'.map (renameLayer (mergeName i)) = R' ∧
          (∀ s σ, segmentAt L s = some σ → (σ.strand.1 = some (Fin.last r) ↔
            (B.length + s.1, s.2) ∈ ((ps.take n).map Prod.fst).flatten)) ∧
          ∀ s σ, segmentAt L' s = some σ → (σ.strand.1 = some (Fin.last r) ↔
            (B.length + s.1, s.2) ∈ ((ps.take n).map Prod.snd).flatten) := by
  have hT := eT ▸ T.isPath
  have hT' := eT' ▸ T'.isPath
  have key : ∀ i, ∃ (ps : List (List (ℕ × ℕ) × List (ℕ × ℕ))) (s₀ : ℕ × ℕ),
      IsCircuit T.layers i (ps.map Prod.fst).flatten ∧
      IsCircuit T'.layers i (ps.map Prod.snd).flatten ∧
      (∀ z ∈ ps, IsPassPair B R R' C z) ∧
      (s₀.1 < B.length ∨ B.length + R.length ≤ s₀.1) ∧
      List.IsChain (fun z z' => IsOutsidePair B R z ∨ IsOutsidePair B R z') ps ∧
      ps.head? = some ([s₀], [moveLevel B.length R.length R'.length s₀]) := by
    intro i
    obtain ⟨s₀, σ, hσ, hi, hs₀⟩ := exists_outside_segment h hR eT i
    obtain ⟨path, hpath⟩ := T.exists_circuit i
    obtain ⟨l, hl, h0, hc⟩ := exists_circuit_from hpath (hpath.2 _ _ hσ hi)
    obtain ⟨path', hpath'⟩ := T'.exists_circuit i
    have hσ' := hσ
    rw [eT] at hσ'
    obtain ⟨σ', hm, e, -⟩ := moveSegment_spec (R' := R') hR hs₀ hσ'
    rw [← eT'] at hm
    obtain ⟨l', hl', h0', hc'⟩ := exists_circuit_from hpath'
      (hpath'.2 _ _ hm (by rw [e]; exact hi))
    obtain ⟨ps, rfl, rfl, hps, hch⟩ := exists_passPairs (i := i) h hR hR' hT hT' hs₀ l.length
      (s := s₀) le_rfl hs₀ (fun a ha σ hσ => by
        obtain ⟨σ₁, hσ₁, hi₁⟩ := hl.1.2.2.1 a ha
        rw [eT, hσ] at hσ₁
        rwa [Option.some_injective _ hσ₁])
      (eT ▸ hc) (eT' ▸ hc') h0 h0'
    exact ⟨([s₀], [moveLevel B.length R.length R'.length s₀]) :: ps, s₀, by simpa using hl,
      by simpa using hl', List.forall_mem_cons.2 ⟨.inl ⟨s₀, hs₀, rfl, rfl⟩, hps⟩, hs₀,
      List.isChain_cons.2 ⟨fun _ _ => .inl ⟨s₀, hs₀, rfl⟩, hch⟩, rfl⟩
  choose ps s₀ hM hM' hps hs₀ hch hhead using key
  refine ⟨⟨fun i => ((ps i).map Prod.fst).flatten, hM⟩,
    ⟨fun i => ((ps i).map Prod.snd).flatten, hM'⟩, fun i => ⟨ps i, rfl, rfl,
      fun p hp => (hps i p hp).corresponds, fun p hp => ?_,
      List.isChain_iff_getElem.1 (hch i), fun n _ =>
        exists_coloured_prefix h hR hT (hps i) (eT ▸ hM i) (eT' ▸ hM' i) n⟩⟩
  rw [hhead i, Option.mem_some_iff] at hp
  exact ⟨s₀ i, hs₀ i, hp ▸ rfl⟩

end FoamCat
