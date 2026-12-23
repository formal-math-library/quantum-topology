/-
Labels of drawn spheres as states.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Circle
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Spread
import Canon.Lemmas.FurtherNotions.RTDefect.LabelStrands
import Canon.Lemmas.FurtherNotions.RTDefect.WallIntervals

/-!
# Labels of drawn spheres as states

The labels of a drawn sphere are morphisms between its two rows for which every wall does the same
at both ends of each of its pieces.  They are the states of the circle through the two rows, so they
are the states of the sphere.

## Main results

* `FurtherNotions.RTDefect.mem_states_iff`: the states of the circle.
* `FurtherNotions.RTDefect.isStateSpace_drawing`: the labels are the states of the sphere.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

/-- The place of a mark on the circle, from the left end of the rows on. -/
def place (b : Bool) (i : ℕ) : ℤ :=
  if b then i + 1 else -(i + 1)

/-- The turns of the strands of a piece of wall between two rows are those on the circle. -/
theorem strandTurn_iff {B : Type u} [Category.{v} B] [MonoidalCategory B] (θ : 𝟭 B ≅ 𝟭 B)
    {A X M : B} {g g' : A ⊗ X ⟶ M} (σ : ℤˣ) (behind b b' : Bool) {i i' : ℕ}
    (h : if behind then place b' i' < place b i else place b i < place b' i') :
    strandTurn θ behind (if b then σ else -σ) b b' i i' A ▷ X ≫ g =
        strandTurn θ behind (if b' then -σ else σ) b' b i' i A ▷ X ≫ g' ↔
      (endTurn θ σ A ≫ if b then 𝟙 A else RowHub.dualTurn θ behind σ A) ▷ X ≫ g =
        (if b' then 𝟙 A else RowHub.dualTurn θ behind (-σ) A) ▷ X ≫ g' := by
  have h₁ : g = θ.inv.app A ▷ X ≫ g' ↔ θ.hom.app A ▷ X ≫ g = g' :=
    Iso.eq_inv_comp (whiskerRightIso (θ.app A) X)
  have h₂ : θ.hom.app A ▷ X ≫ g = θ.hom.app A ▷ X ≫ g' ↔ g = g' :=
    cancel_epi (whiskerRightIso (θ.app A) X).hom
  rcases Int.units_eq_one_or σ with rfl | rfl <;> cases behind <;> cases b <;> cases b' <;>
    simp only [place, if_true, if_false, Bool.false_eq_true] at h <;>
    simp [strandTurn, endTurn, RowHub.dualTurn, h₁, h₂]
  all_goals first
    | exact absurd h (by omega)
    | rw [if_pos (by omega)]
    | rw [if_neg (by omega)]; simp

/-- A strand may be changed before it is joined to a morphism. -/
theorem withStrand_restrict {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
    {n : Bool → ℕ} {X : ∀ b, Fin (n b) → B} (f : orderedTensor (X false) ⟶ orderedTensor (X true))
    (behind : Bool) {A A' : B} (t : A' ⟶ A) :
    ∀ (b : Bool) (i : Fin (n b)) (a : A ⊗ X b i ⟶ X b i),
      withStrand f behind b i (t ▷ _ ≫ a) = t ▷ _ ≫ withStrand f behind b i a
  | false, i, a => by simp only [withStrand, passAlong_restrict, Category.assoc]
  | true, i, a => by simp only [withStrand, passAlong_restrict, whisker_exchange_assoc]

/-- The strands of a wall at two marks and on the circle. -/
theorem strand_iff {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
    (θ : 𝟭 B ≅ 𝟭 B) {n : Bool → ℕ} {X : ∀ b, Fin (n b) → B}
    {f : orderedTensor (X false) ⟶ orderedTensor (X true)} {A M T : B}
    (e : orderedTensor (X true) ≅ M) {Ψ : (A ⊗ orderedTensor (X false) ⟶ M) → (A ⟶ T)}
    (hΨ : Function.Injective Ψ) (hΨ' : ∀ t g, Ψ (t ▷ _ ≫ g) = t ≫ Ψ g) {behind b b' : Bool}
    {σ : ℤˣ} {i : Fin (n b)} {i' : Fin (n b')} {a : A ⊗ X b i ⟶ X b i}
    {a' : A ⊗ X b' i' ⟶ X b' i'} {x y : A ⟶ T}
    (hx : x = Ψ ((if b then 𝟙 A else RowHub.dualTurn θ behind σ A) ▷ _ ≫
      withStrand f behind b i a ≫ e.hom))
    (hy : y = Ψ ((if b' then 𝟙 A else RowHub.dualTurn θ behind (-σ) A) ▷ _ ≫
      withStrand f behind b' i' a' ≫ e.hom))
    {m m' : ℕ} (h : if behind then place b' m' < place b m else place b m < place b' m')
    {s s' : ℤˣ} (hs : s = if b then σ else -σ) (hs' : s' = if b' then -σ else σ) :
    endTurn θ σ A ≫ x = y ↔
      withStrand f behind b i (strandTurn θ behind s b b' m m' A ▷ _ ≫ a) =
        withStrand f behind b' i' (strandTurn θ behind s' b' b m' m A ▷ _ ≫ a') := by
  rw [hx, hy, ← hΨ', hΨ.eq_iff, withStrand_restrict, withStrand_restrict, hs, hs']
  refine Iff.trans ?_ ((strandTurn_iff θ σ behind b b' h (g := withStrand f behind b i a ≫ e.hom)
    (g' := withStrand f behind b' i' a' ≫ e.hom)).symm.trans ?_)
  · rw [comp_whiskerRight, Category.assoc]
  · rw [← Category.assoc, ← Category.assoc, cancel_mono]

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The sign of an end, from that of the wall at a mark. -/
theorem endSign_of_isInward {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {p u : ℕ} {b : Bool}
    {s : ℤˣ} (h : IsInward S p u ↔ s = if b then 1 else -1) :
    s = if b then endSign S (p, u) else -endSign S (p, u) := by
  rw [IsInward] at h
  rw [endSign]
  dsimp only
  generalize S.orient {p, u} = x at *
  generalize shuffleSign {u} {p} = y at *
  revert b s x y
  decide

/-- The two ends of a piece of wall have different signs. -/
theorem endSign_of_isPiece (d : EquatorialSphere P E) {l : List ℕ} {p u q t : ℕ}
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hp : [p, u] <+: l)
    (hq : [q, t] <+: l.reverse) : endSign d.sphere (q, t) = -endSign d.sphere (p, u) := by
  have h := isInward_of_isPiece d hl hp hq
  rw [IsInward, IsInward] at h
  rw [endSign, endSign]
  dsimp only
  generalize d.sphere.orient {p, u} = x at *
  generalize shuffleSign {u} {p} = y at *
  generalize d.sphere.orient {q, t} = x' at *
  generalize shuffleSign {t} {q} = y' at *
  revert x y x' y'
  decide

/-- Every edge in a wall at a mark is one of the ends of the walls there. -/
theorem exists_end (d : EquatorialSphere P E) {x : ℕ × ℕ}
    {w : WallAmong P d.regions} (hx : x.1 ≠ x.2) (hw : d.sphere.label {x.1, x.2} = some ⟨2, w.1⟩)
    (hm : ∃ b, x.1 ∈ d.marks b) :
    ∃ b i behind s a, x.1 = (d.marks b)[i] ∧ (x.2, ⟨w, s, a⟩) ∈ d.ends b i behind := by
  obtain ⟨b, hb⟩ := hm
  obtain ⟨i, hi, hb⟩ := List.mem_iff_getElem.1 hb
  obtain ⟨_, _, -, -, h⟩ := d.exists_isPuncture b ⟨i, hi⟩
  have hl := (forall₂_strand_actions d b ⟨i, hi⟩).length_eq
  have hu := (mem_ends_iff h x.2).2 (hb.symm ▸ ⟨hx, _, hw⟩)
  have key {behind : Bool} (hu : x.2 ∈ d.next b ⟨i, hi⟩ behind) :
      ∃ e, (x.2, e) ∈ d.ends b ⟨i, hi⟩ behind := by
    have h : (d.ends b ⟨i, hi⟩ behind).map Prod.fst = d.next b ⟨i, hi⟩ behind := by
      refine List.map_fst_zip ?_
      rw [List.length_append] at hl
      rw [List.length_drop]
      cases behind
      · exact (Nat.le_sub_of_add_le' hl.le)
      · exact (Nat.le_add_right _ _).trans hl.le
    rw [← h] at hu
    simpa using hu
  obtain ⟨behind, ⟨w', s, a⟩, he⟩ : ∃ behind e, (x.2, e) ∈ d.ends b ⟨i, hi⟩ behind := by
    rcases List.mem_append.1 hu with hu | hu <;> exact ⟨_, key hu⟩
  obtain rfl : w' = w := Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj
    ((label_end d b ⟨i, hi⟩ behind he).1.symm.trans (hb ▸ hw)))).2)
  exact ⟨b, ⟨i, hi⟩, behind, s, a, hb.symm, he⟩

/-- The places of the marks on the circle. -/
theorem idxOf_mark (d : EquatorialSphere P E) {c : List ℕ}
    (hc : c = (d.marks false).reverse ++ d.left :: (d.marks true ++ [d.right])) (hn : c.Nodup)
    (b : Bool) (i : Fin (d.marks b).length) :
    (c.idxOf (d.marks b)[i] : ℤ) = place b i + (d.marks false).length := by
  have key {j : ℕ} (hj : j < c.length) (h : c[j] = (d.marks b)[i]) : c.idxOf (d.marks b)[i] = j :=
    h ▸ hn.idxOf_getElem j hj
  subst hc
  have hi := i.2
  cases b
  · rw [key (j := (d.marks false).length - 1 - i) (by simp; omega) ?_]
    · simp only [place, Bool.false_eq_true, if_false]
      omega
    · rw [List.getElem_append_left (by simp; omega), List.getElem_reverse]
      exact getElem_congr_idx (by omega)
  · rw [key (j := (d.marks false).length + 1 + i) (by simp; omega) ?_]
    · simp only [place, if_true]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_reverse, show (d.marks false).length + 1 + i.1 -
        (d.marks false).length = i.1 + 1 by omega, List.getElem_cons_succ]
      exact List.getElem_append_left hi

/-- The vertex at a place of a row. -/
abbrev mark (d : EquatorialSphere P E) (b : Bool) (i : Fin (d.marks b).length) : ℕ :=
  (d.marks b)[i]

/-- The marks are on the circle. -/
theorem mem_circle (d : EquatorialSphere P E) {b : Bool} {v : ℕ} (hv : v ∈ d.marks b) :
    v ∈ (d.marks false).reverse ++ d.left :: (d.marks true ++ [d.right]) := by
  cases b <;> simp [hv]

/-- The two ends of the rows are not on walls. -/
theorem isPiece_circle (d : EquatorialSphere P E) {l : List ℕ} (h : 1 < l.length) :
    IsPiece d.sphere {v | v ∈ (d.marks false).reverse ++ d.left :: (d.marks true ++ [d.right])} l ↔
      IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l := by
  refine and_congr_right fun hl => and_congr_right fun _ => forall₂_congr fun i hi => ?_
  refine iff_congr ?_ Iff.rfl
  obtain ⟨w, hw⟩ := exists_isWallEdge hl h (List.getElem_mem hi)
  have key {x : ℕ} (hx : x ∈ [d.left, d.right]) : l[i] ≠ x := by
    rintro rfl
    obtain ⟨c, hc⟩ := d.label_ends _ hx
    rcases label_of_isWallEdge (isDefectSphere_sphere d).1 hw with ⟨_, h⟩ | ⟨_, h⟩ <;>
      exact absurd (congrArg (fun z : Σ i, HigherLabel P E i => (z.1 : ℕ))
        (Option.some.inj (hc.symm.trans h))) (by norm_num)
  simp [key (x := d.left) (by simp), key (x := d.right) (by simp)]

/-- One of two members of a list comes first. -/
theorem pair_sublist_or {α : Type*} {l : List α} {x y : α} (hxy : x ≠ y) (hx : x ∈ l) (hy : y ∈ l) :
    [x, y].Sublist l ∨ [y, x].Sublist l := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
  rcases List.mem_append.1 hy with hy | hy
  · exact .inr ((List.singleton_sublist.2 hy).append (List.singleton_sublist.2 List.mem_cons_self))
  · exact .inl (((List.singleton_sublist.2 ((List.mem_cons.1 hy).resolve_left hxy.symm)).cons_cons
      x).trans (List.sublist_append_right _ _))

/-- The order of two members of a list without repetitions. -/
theorem idxOf_lt_of_sublist {α : Type*} [DecidableEq α] {l : List α} (hn : l.Nodup) {x y : α}
    (h : [x, y].Sublist l) : l.idxOf x < l.idxOf y := by
  obtain ⟨r, r', rfl, hx, hy⟩ := List.cons_sublist_iff.1 h
  have hy' : y ∉ r := fun h => List.disjoint_of_nodup_append hn h (hy.subset (by simp))
  rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_notMem hy']
  exact (List.idxOf_lt_length_iff.2 hx).trans_le (Nat.le_add_right _ _)

section States

variable {d : EquatorialSphere P E}
  {T : RowHub (ℕ × ℕ) fun w : WallAmong P d.regions => (w.mon E).X}
  (hn : (T.back ++ T.front).Nodup) {c : List ℕ} (hcn : c.Nodup)
  (hc : c = (d.marks false).reverse ++ d.left :: (d.marks true ++ [d.right]))
  (hb : T.back.Pairwise fun x y => c.idxOf y.1 ≤ c.idxOf x.1)
  (hf : T.front.Pairwise fun x y => c.idxOf x.1 ≤ c.idxOf y.1)
  (hs : ∀ (b : Bool) (i : Fin (d.marks b).length) (behind : Bool),
    ((if b then d.next b i behind else (d.next b i behind).reverse).map
      (Prod.mk (mark d b i))).Sublist (T.side behind))
  {f : orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)} {f' : 𝟙_ _ ⟶ T.obj}
  {M : (regionProduct E d.regions).carrier} (e : orderedTensor (d.obj true) ≅ M)
  (h : ∀ behind (w : WallAmong P d.regions),
    ∃ Ψ : ((w.mon E).X ⊗ orderedTensor (d.obj false) ⟶ M) → ((w.mon E).X ⟶ T.obj),
      Function.Injective Ψ ∧ (∀ t g, Ψ (t ▷ _ ≫ g) = t ≫ Ψ g) ∧
        ∀ b i u s a, (u, ⟨w, s, a⟩) ∈ d.ends b i behind →
          strandOn f' (T.act (mark d b i, u) w) =
            Ψ ((if b then 𝟙 _ else RowHub.dualTurn (regionProduct E d.regions).twist behind
              (endSign d.sphere (mark d b i, u)) _) ▷ _ ≫ withStrand f behind b i a ≫ e.hom))
include hs in
/-- The ends of walls on the circle. -/
theorem mem_side_circle {b : Bool} {i : Fin (d.marks b).length} {behind : Bool} {u : ℕ}
    (hu : u ∈ d.next b i behind) : (mark d b i, u) ∈ T.side behind :=
  (hs b i behind).subset (List.mem_map_of_mem (by cases b <;> simpa))

include hn hcn hc hb hf hs

/-- The order of the ends of a piece of wall on the circle. -/
theorem place_lt_place {behind : Bool} {b : Bool} {i : Fin (d.marks b).length} {u : ℕ}
    {b' : Bool} {i' : Fin (d.marks b').length} {u' : ℕ} (hu : u ∈ d.next b i behind)
    (hu' : u' ∈ d.next b' i' behind)
    (hxy : [(mark d b i, u), (mark d b' i', u')].Sublist (T.back ++ T.front)) {m m' : ℕ}
    (hm : b = b' → m ≠ m' ∧ (m < m' ↔ IsLeftOf d behind i u i' u')) :
    if behind then place b' m' < place b m else place b m < place b' m' := by
  have hx := mem_side_circle hs hu
  have hy := mem_side_circle hs hu'
  by_cases hne : mark d b i = mark d b' i'
  · obtain ⟨rfl, hi⟩ := eq_of_marks_eq d hne
    obtain rfl := Fin.ext hi
    have hne' : u ≠ u' := fun e => by simpa [e] using hn.sublist hxy
    have hL (u) (hu : u ∈ d.next b i behind) :
        u ∈ if b then d.next b i behind else (d.next b i behind).reverse := by
      cases b <;> simpa
    have hL := (pair_sublist_or hne' (hL u hu) (hL u' hu')).resolve_right fun h =>
      (idxOf_lt_of_sublist hn hxy).not_gt (idxOf_lt_of_sublist hn
        (((h.map _).trans (hs b i behind)).trans (by
          cases behind
          exacts [List.sublist_append_right _ _, List.sublist_append_left _ _])))
    have hn' := nodup_next d b i behind
    have hm := hm rfl
    have h₁ := fun h => idxOf_lt_of_sublist (l := d.next b i behind) (x := u) (y := u') hn' h
    have h₂ := fun h => idxOf_lt_of_sublist (List.nodup_reverse.2 hn') (x := u) (y := u') h
    have h₃ := fun h => idxOf_lt_of_sublist (l := d.next b i behind) (x := u') (y := u) hn' h
    have h₄ := fun h => idxOf_lt_of_sublist (List.nodup_reverse.2 hn') (x := u') (y := u) h
    cases b <;> cases behind <;> simp [IsLeftOf, nextRight] at hm hL <;> simp [place]
    · have := h₃ (by simpa using hL.reverse)
      omega
    · have := h₂ hL
      omega
    · have := h₁ hL
      omega
    · have := h₄ hL.reverse
      omega
  · have hne' : c.idxOf (mark d b i) ≠ c.idxOf (mark d b' i') :=
      mt (List.idxOf_inj (hc ▸ mem_circle d (List.getElem_mem i.2))).1 hne
    have h₁ : (c.idxOf (mark d b i) : ℤ) = _ := idxOf_mark d hc hcn b i
    have h₂ : (c.idxOf (mark d b' i') : ℤ) = _ := idxOf_mark d hc hcn b' i'
    have hd := List.disjoint_of_nodup_append hn
    have hxy := pair_sublist_append.1 hxy
    have hpl : if behind then place b' i' < place b i else place b i < place b' i' := by
      cases behind
      · have : c.idxOf (mark d b i) ≤ c.idxOf (mark d b' i') :=
          List.pairwise_iff_forall_sublist.1 hf ((hxy.resolve_left fun h =>
            hd (h.subset (by simp)) hx).resolve_left fun h => hd h.1 hx)
        rw [if_neg Bool.false_ne_true]
        omega
      · have : c.idxOf (mark d b' i') ≤ c.idxOf (mark d b i) :=
          List.pairwise_iff_forall_sublist.1 hb ((or_assoc.2 hxy).resolve_right
            (fun h => hd hx (h.subset (by simp))) |>.resolve_right fun h => hd hy h.2)
        rw [if_pos rfl]
        omega
    have hi (e : b = b') : i.1 ≠ i'.1 := by
      subst e
      exact fun e => hne (congrArg (mark d b) (Fin.ext e))
    cases b <;> cases b' <;> cases behind <;> simp [IsLeftOf, place] at hm hpl hi ⊢ <;> omega

include e h

/-- The strands at both ends of a piece of wall. -/
theorem strand_iff_of_isPiece {behind : Bool} {b : Bool} {i : Fin (d.marks b).length} {u : ℕ}
    {b' : Bool} {i' : Fin (d.marks b').length} {u' : ℕ} {w : WallAmong P d.regions} {s s' : ℤˣ}
    {a : (w.mon E).X ⊗ d.obj b i ⟶ d.obj b i} {a' : (w.mon E).X ⊗ d.obj b' i' ⟶ d.obj b' i'}
    (he : (u, ⟨w, s, a⟩) ∈ d.ends b i behind) (he' : (u', ⟨w, s', a'⟩) ∈ d.ends b' i' behind)
    {l : List ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l)
    (hp : [mark d b i, u] <+: l) (hq : [mark d b' i', u'] <+: l.reverse)
    (hxy : [(mark d b i, u), (mark d b' i', u')].Sublist (T.back ++ T.front)) {m m' : ℕ}
    (hm : b = b' → m ≠ m' ∧ (m < m' ↔ IsLeftOf d behind i u i' u')) :
    endTurn (regionProduct E d.regions).twist (endSign d.sphere (mark d b i, u)) _ ≫
          strandOn f' (T.act (mark d b i, u) w) =
        strandOn f' (T.act (mark d b' i', u') w) ↔
      withStrand f behind b i
          (strandTurn (regionProduct E d.regions).twist behind s b b' m m' _ ▷ _ ≫ a) =
        withStrand f behind b' i'
          (strandTurn (regionProduct E d.regions).twist behind s' b' b m' m _ ▷ _ ≫ a') := by
  obtain ⟨Ψ, h₁, h₂, h₃⟩ := h behind w
  have hσ := endSign_of_isPiece d hl hp hq
  have hs₁ : s = if b then endSign d.sphere (mark d b i, u) else -_ :=
    endSign_of_isInward (label_end d b i behind he).2
  have hs₂ : s' = if b' then endSign d.sphere (mark d b' i', u') else -_ :=
    endSign_of_isInward (label_end d b' i' behind he').2
  rw [hσ, neg_neg] at hs₂
  exact strand_iff (regionProduct E d.regions).twist e h₁ h₂ (h₃ _ _ _ _ _ he)
    (hσ ▸ h₃ _ _ _ _ _ he') (place_lt_place hn hcn hc hb hf hs (List.of_mem_zip he).1
      (List.of_mem_zip he').1 hxy hm) hs₁ hs₂

/-- The states of the circle are the labels of the drawing. -/
theorem mem_states_iff :
    f' ∈ T.hub.states k (regionProduct E d.regions).twist (endSign d.sphere)
      (wallEnds d.sphere d.regions {v | v ∈ c}) ↔ ∃ x : d.Label, x.hom = f := by
  have hS := (isDefectSphere_sphere d).1
  have hM (v x) (h : d.sphere.label {v} = some ⟨1, x⟩) : v ∈ {v | ∃ b, v ∈ d.marks b} :=
    ⟨_, d.mem_marks v x h⟩
  subst hc
  rw [exists_label_iff_of_isPiece]
  constructor
  · intro H behind b i u b' i' u' w s s' a a' he he' ⟨l, hl, hp, hq⟩ m m' hm
    have hp' : [mark d b i, u] <+: l.reverse.reverse := by rwa [List.reverse_reverse]
    have hu := (List.of_mem_zip he).1
    have hu' := (List.of_mem_zip he').1
    have hne : (mark d b i, u) ≠ (mark d b' i', u') := fun e => by
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
      have h' : IsInward d.sphere (mark d b i) u ↔ ¬ IsInward d.sphere (mark d b' i') u :=
        isInward_of_isPiece d hl hp hq
      exact iff_not_self (e₁ ▸ h')
    rcases pair_sublist_or hne (RowHub.mem_of_mem_side (mem_side_circle hs hu))
      (RowHub.mem_of_mem_side (mem_side_circle hs hu')) with h₁ | h₁
    · exact (strand_iff_of_isPiece hn hcn rfl hb hf hs e h he he' hl hp hq h₁ hm).1
        (H w _ _ ⟨(label_end d b i behind he).1, l, (isPiece_circle d hp.length_le).2 hl, hp, hq⟩
          h₁)
    · refine ((strand_iff_of_isPiece hn hcn rfl hb hf hs e h he' he (isPiece_reverse hl) hq hp' h₁
        fun e => ?_).1 (H w _ _ ⟨(label_end d b' i' behind he').1, _,
          (isPiece_circle d hq.length_le).2 (isPiece_reverse hl), hq, hp'⟩ h₁)).symm
      subst e
      obtain ⟨hm₁, hm₂⟩ := hm rfl
      refine ⟨hm₁.symm, ?_⟩
      rw [isLeftOf_iff_not hu fun e e' => hne (by rw [e, e']), ← hm₂]
      omega
  · rintro H w ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨hw, l, hl, hp, hq⟩ hxy
    replace hl := (isPiece_circle d hp.length_le).1 hl
    have hw' := (label_eq_of_areEnds hS hM ⟨l, hl, hp, hq⟩).symm.trans hw
    have key {l : List ℕ} {p u : ℕ} (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l)
        (hp : [p, u] <+: l) : p ≠ u ∧ ∃ b, p ∈ d.marks b := by
      obtain ⟨t, rfl⟩ := hp
      exact ⟨(List.isChain_cons_cons.1 hl.1).1.1, (hl.2.2 0 (by simp)).2 (.inl rfl)⟩
    have hx := key hl hp
    have hy := key (isPiece_reverse hl) hq
    obtain ⟨b, i, behind, s, a, hx, he⟩ := exists_end d (x := (x₁, x₂)) hx.1 hw hx.2
    obtain ⟨b', i', behind', s', a', hy, he'⟩ := exists_end d (x := (y₁, y₂)) hy.1 hw' hy.2
    dsimp only at hx hy he he' hp hq
    subst hx hy
    obtain rfl := behind_eq_of_isPiece d hl hp hq (List.of_mem_zip he).1 (List.of_mem_zip he').1
    obtain ⟨m, m', hm⟩ : ∃ m m' : ℕ, b = b' → m ≠ m' ∧
        (m < m' ↔ IsLeftOf d behind i x₂ i' y₂) := by
      by_cases hr : IsLeftOf d behind i x₂ i' y₂
      exacts [⟨0, 1, by simp [hr]⟩, ⟨1, 0, by simp [hr]⟩]
    exact (strand_iff_of_isPiece hn hcn rfl hb hf hs e h he he' hl hp hq hxy hm).2
      (H _ _ _ _ _ _ _ _ _ _ _ _ he he' ⟨l, hl, hp, hq⟩ m m' hm)

end States

/-- The hubs of the vertices on the circle of a drawn sphere. -/
theorem exists_circle (d : EquatorialSphere P E)
    [LeftRigidCategory (regionProduct E d.regions).carrier]
    (hθ : IsRibbon (regionProduct E d.regions).twist) {c : List ℕ}
    (hc : c = (d.marks false).reverse ++ d.left :: (d.marks true ++ [d.right])) :
    ∃ (back front : ∀ b, Fin (d.marks b).length → List (ℕ × ℕ))
      (act : ∀ b i, ℕ × ℕ → ∀ w : WallAmong P d.regions, (w.mon E).X ⊗ d.obj b i ⟶ d.obj b i)
      (G G' : RowHub (ℕ × ℕ) fun w : WallAmong P d.regions => (w.mon E).X)
      (_ : 𝟙_ _ ≅ G.obj) (_ : 𝟙_ _ ≅ G'.obj),
      let R b i : RowHub (ℕ × ℕ) fun w : WallAmong P d.regions => (w.mon E).X :=
        ⟨d.obj b i, back b i, front b i, act b i⟩
      let l := (List.ofFn fun i => (R false i).dual (regionProduct E d.regions).twist
        (endSign d.sphere)).reverse ++ G :: List.ofFn (R true)
      c.Forall₂ (fun v F => IsVertexHub d.sphere d.regions v F.hub) (l ++ [G']) ∧
        (l ++ [G']).IsChain RowHub.Touches ∧
        ∀ b i behind, ((if b then d.next b i behind else (d.next b i behind).reverse).map
            (Prod.mk (mark d b i))).Sublist ((R b i).side behind) ∧
          ∀ u w s a, (u, ⟨w, s, a⟩) ∈ d.ends b i behind → act b i (mark d b i, u) w = a := by
  choose back front act h₁ h₂ h₃ h₄ using exists_rowHub d hθ
  have hS := isDefectSphere_sphere d
  have hrow (b : Bool) := List.isChain_iff_getElem.1 (isChain_row d b)
  obtain ⟨_, hl⟩ := d.label_ends d.left (by simp)
  obtain ⟨_, hr⟩ := d.label_ends d.right (by simp)
  have hl' (b : Bool) : d.left ≠ (d.marks b ++ [d.right])[0]'(by simp) ∧
      {d.left, (d.marks b ++ [d.right])[0]'(by simp)} ∈ d.sphere.faces := hrow b 0 (by simp)
  have hr' (b : Bool) : d.right ≠ (d.left :: d.marks b)[(d.marks b).length]'(by simp) ∧
      {d.right, (d.left :: d.marks b)[(d.marks b).length]'(by simp)} ∈ d.sphere.faces := by
    have h := hrow b (d.marks b).length (by simp)
    rw [List.getElem_append_left (by simp), show (d.left :: d.marks b ++ [d.right])[
      (d.marks b).length + 1]'(by simp) = d.right by simp] at h
    rw [Finset.pair_comm]
    exact ⟨h.1.symm, h.2⟩
  obtain ⟨back₀, front₀, hG, hG₀⟩ := exists_pole (I := d.regions) hS hl (hl' false) (hl' true)
  obtain ⟨back₁, front₁, hG', hG₁⟩ := exists_pole (I := d.regions) hS hr (hr' true) (hr' false)
  let G back front : RowHub (ℕ × ℕ) fun w : WallAmong P d.regions => (w.mon E).X :=
    ⟨𝟙_ _, back, front, fun _ _ => 0⟩
  let R (b : Bool) i : RowHub (ℕ × ℕ) fun w : WallAmong P d.regions => (w.mon E).X :=
    if b then ⟨d.obj b i, back b i, front b i, act b i⟩ else
      RowHub.dual (regionProduct E d.regions).twist (endSign d.sphere)
        ⟨d.obj b i, back b i, front b i, act b i⟩
  have h₁ (b : Bool) : (d.marks b).Forall₂ (fun v F => IsVertexHub d.sphere d.regions v F.hub)
      (List.ofFn (R b)) := forall₂_ofFn.2 (h₁ b)
  refine ⟨back, front, act, G back₀ front₀, G back₁ front₁, Iso.refl _, Iso.refl _, ?_, ?_, h₄⟩
  · subst hc
    rw [List.append_assoc]
    exact List.rel_append (List.forall₂_reverse_iff.2 (h₁ false))
      (.cons hG (List.rel_append (h₁ true) (.cons hG' .nil)))
  · rw [List.append_assoc]
    refine isChain_circle (m := d.marks) (f := fun F => F.front.getLast?)
      (g := fun F => F.front.head?) (x := R) (x₀ := G back₀ front₀) (x₁ := G back₁ front₁) hG₀ hG₁
      fun b i => ?_
    cases b
    · exact ⟨h₂ false i, h₃ false i⟩
    · exact ⟨h₂ true i, h₃ true i⟩

/-- Vertices with a hub. -/
theorem IsVertexHub.mem_vertices {S : StratifiedComplex (HigherLabel P E) 1} {I : Finset ι}
    [LeftRigidCategory (regionProduct E I).carrier] {v : ℕ} {F : WallHub P E I}
    (h : IsVertexHub S I v F) : v ∈ S.vertices := by
  have key {X ε star} (h : IsStrandAt (I := I) S v X ε star) : v ∈ S.vertices := by
    have h := h.label_point
    rcases X with x | w
    exacts [mem_faces.2 (by rw [h.1]; rfl), mem_faces.2 (by rw [h]; rfl)]
  cases h with
  | region h => exact mem_faces.2 (by rw [h]; rfl)
  | positive h => exact key h
  | negative h => exact key h

/-- The labels of a drawn sphere are its states. -/
theorem isStateSpace_drawing {d : EquatorialSphere P E}
    [LeftRigidCategory (regionProduct E d.regions).carrier]
    (hθ : IsRibbon (regionProduct E d.regions).twist)
    {L : Submodule k (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))}
    (hL : ∀ f, f ∈ L ↔ ∃ x : d.Label, x.hom = f) : IsStateSpace d.sphere d.regions L := by
  have hS := isDefectSphere_sphere d
  obtain ⟨c, hc⟩ : ∃ c, c = (d.marks false).reverse ++ d.left :: (d.marks true ++ [d.right]) :=
    ⟨_, rfl⟩
  have hcn : c.Nodup := by
    refine (List.Perm.nodup_iff ?_).1 d.nodup_circle
    rw [← Multiset.coe_eq_coe, hc]
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil]
    abel
  obtain ⟨back, front, act, G, G', e, e', h₁, h₂, h₃⟩ := exists_circle d hθ hc
  obtain ⟨hn, hb, hf, F, hF, hJ⟩ := exists_joinSteps hcn h₁ h₂
  have hS' := isStateSpace_of_joinSteps (I := d.regions) hθ hS (fun s w h =>
      ⟨(d.mem_regions _).2 (exists_regions_of_wall P E hS.1 ⟨s, h⟩ (.inl rfl)),
        (d.mem_regions _).2 (exists_regions_of_wall P E hS.1 ⟨s, h⟩ (.inr rfl))⟩)
    (U := c.toFinset) (fun v hv => mem_vertexFinset.2 (hF v (List.mem_toFinset.1 hv)).mem_vertices)
    ⟨d.left, by simp [hc]⟩
    (fun v x h => List.mem_toFinset.2 (hc ▸ mem_circle d (d.mem_marks v x h)))
    (fun u w h => by
      obtain ⟨l, hl, h⟩ := exists_isPiece_infix h
      rw [List.coe_toFinset, hc]
      exact ⟨l, (isPiece_circle d h.length_le).2 hl, h⟩) (F := F)
    (fun v hv => hF v (List.mem_toFinset.1 hv)) hJ
  rw [List.coe_toFinset] at hS'
  let R b i : RowHub (ℕ × ℕ) fun w : WallAmong P d.regions => (w.mon E).X :=
    ⟨d.obj b i, back b i, front b i, act b i⟩
  obtain ⟨M, f, Φ, h⟩ := RowHub.exists_bend_circle k hθ.1 e e' (F := R) hn
  refine hS'.congr (Φ.ofSubmodules _ _ (Submodule.ext fun g => ?_))
  rw [Submodule.mem_map_equiv, hL]
  refine (mem_states_iff ((RowHub.perm_foldr _).nodup_iff.2 hn) hcn hc hb hf
    (fun b i behind => (h₃ b i behind).1.trans ?_) f (fun behind w => ?_)).symm
  · cases b
    · exact RowHub.side_sublist_foldr (F := (R false i).dual _ _) (List.mem_append_left _
        (List.mem_append_left _ (List.mem_reverse.2 (List.mem_ofFn.2 ⟨i, rfl⟩))))
    · exact RowHub.side_sublist_foldr (F := R true i) (List.mem_append_left _
        (List.mem_append_right _ (.tail _ (List.mem_ofFn.2 ⟨i, rfl⟩))))
  · obtain ⟨Ψ, hΨ, hΨ', h⟩ := h behind w
    refine ⟨Ψ, hΨ, hΨ', fun b i u s a ha => ?_⟩
    have h₃ := h₃ b i behind
    have h := h (Φ.symm g) b i (mark d b i, u) (h₃.1.subset (List.mem_map_of_mem (by
      have := (List.of_mem_zip ha).1
      cases b <;> simpa)))
    rwa [Φ.apply_symm_apply, show (R b i).act _ w = a from h₃.2 u w s a ha] at h

end FurtherNotions.RTDefect

end
