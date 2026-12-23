import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourLifts
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Closed curves of sliced diagrams without coupons

The strands of a sliced diagram are made up of segments, one for each vertical strand and each
turning point of a slice and two for each crossing. Segments that meet have one colour. So a colour
that is not on the two boundary lines belongs to closed curves, and the strands of the diagram can
be marked so that exactly those of a given closed curve have the mark `true`.

## Main definitions

* `Published2.Links.SlicedTangle.wordSegment`: the segments of a word of slices.
* `Published2.Links.SlicedTangle.IsClosedCurve`: closed curves, as lists of segments.

## Main results

* `Published2.Links.SlicedTangle.exists_closedCurve`
* `Published2.Links.SlicedTangle.IsClosedCurve.exists_mark`
-/

namespace Published2.Links.SlicedTangle

open Canon (TangleEnd)
open Canon.SlicedTangle (Generator Slice NoCoupon)

universe u

/-- In a finite set in which every element has a successor and no two have the same one, every
element lies on a cycle. -/
theorem exists_cycle {α : Type*} {R : α → α → Prop} {A : Set α} (hA : A.Finite)
    (hnext : ∀ a ∈ A, ∃ b ∈ A, R a b) (hinj : ∀ a b c, R a c → R b c → a = b) {a : α} (ha : a ∈ A) :
    ∃ l : List α, a ∈ l ∧ l.Nodup ∧ (∀ b ∈ l, b ∈ A) ∧ (l ++ l.take 1).IsChain R := by
  have := hA.to_subtype
  choose f hf hR using hnext
  let g : A → A := fun x => ⟨f x.1 x.2, hf x.1 x.2⟩
  have hg : Function.Injective g := fun x y h => by
    refine Subtype.ext (hinj _ _ (f x.1 x.2) (hR _ _) ?_)
    rw [show f x.1 x.2 = f y.1 y.2 from congrArg Subtype.val h]
    exact hR _ _
  let a' : A := ⟨a, ha⟩
  have hp := Function.minimalPeriod_pos_of_mem_periodicPts (hg.mem_periodicPts a')
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have key : (List.range (Function.minimalPeriod g a')).map (fun k => (g^[k] a').1) ++
      ((List.range (Function.minimalPeriod g a')).map (fun k => (g^[k] a').1)).take 1 =
        (List.range (Function.minimalPeriod g a' + 1)).map fun k => (g^[k] a').1 := by
    rw [List.range_succ, List.map_append, List.map_singleton, Function.iterate_minimalPeriod, hm,
      List.range_succ_eq_map]
    rfl
  refine ⟨(List.range (Function.minimalPeriod g a')).map fun k => (g^[k] a').1,
    List.mem_map.2 ⟨0, List.mem_range.2 hp, rfl⟩, ?_, fun b hb => ?_, ?_⟩
  · refine List.Nodup.map_on (fun i hi k hk h => ?_) List.nodup_range
    exact Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.1 hi) (List.mem_range.1 hk)
      (Subtype.ext h)
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
    exact (g^[k] a').2
  · rw [key, List.isChain_iff_getElem]
    intro i hi
    simp only [List.getElem_map, List.getElem_range, Function.iterate_succ_apply']
    exact hR _ _

variable {κ : Type u}

/-- A strand piece inside one slice: its colour, the point at which it begins along its direction
and the point at which it ends. A point is a level between slices and a place at that level. -/
abbrev Segment (κ : Type u) : Type u := κ × (ℕ × ℕ) × (ℕ × ℕ)

/-- The segment between `y` and `z` of a strand that runs from `y` to `z` if it runs upwards. -/
def segment (a : TangleEnd κ) (y z : ℕ × ℕ) : Segment κ :=
  if a.2 then (a.1, y, z) else (a.1, z, y)

/-- The number of segments of an elementary tangle. -/
def numSegments : Generator κ (NoCoupon κ) → ℕ
  | .crossing _ _ _ => 2
  | _ => 1

/-- The segments of an elementary tangle above the level `j` with `p` strands on its left. -/
def generatorSegments (j p : ℕ) : Generator κ (NoCoupon κ) → List (Segment κ)
  | .crossing a b _ => [segment a (j, p) (j + 1, p + 1), segment b (j, p + 1) (j + 1, p)]
  | .cup a => [segment a (j + 1, p + 1) (j + 1, p)]
  | .cap a => [segment a.flip (j, p + 1) (j, p)]
  | .coupon box => nomatch box

/-- The segments of a slice above the level `j`. -/
def segments (x : Slice κ (NoCoupon κ)) (j : ℕ) : List (Segment κ) :=
  x.left.mapIdx (fun i a => segment a (j, i) (j + 1, i)) ++
    generatorSegments j x.left.length x.gen ++
    x.right.mapIdx fun i a => segment a (j, x.left.length + x.gen.src.length + i)
      (j + 1, x.left.length + x.gen.tgt.length + i)

/-- The number of the segment of an elementary tangle at a place of its bottom line or top line. -/
def generatorIndex (top : Bool) (i : ℕ) : Generator κ (NoCoupon κ) → ℕ
  | .crossing _ _ _ => if top then 1 - i else i
  | _ => 0

/-- The number of the segment at a place of the bottom line or the top line of a slice. -/
def segmentIndex (x : Slice κ (NoCoupon κ)) (top : Bool) (i : ℕ) : ℕ :=
  let p := x.left.length
  let m := if top then x.gen.tgt.length else x.gen.src.length
  if i < p then i
  else if i < p + m then p + generatorIndex top (i - p) x.gen
  else i - m + numSegments x.gen

theorem length_generatorSegments (j p : ℕ) (g : Generator κ (NoCoupon κ)) :
    (generatorSegments j p g).length = numSegments g := by
  cases g with
  | coupon box => exact nomatch box
  | _ => rfl

section

variable (l r : List (TangleEnd κ)) (g : Generator κ (NoCoupon κ)) (j i : ℕ)

theorem getElem?_beside {α : Type*} (l m r : List α) (i : ℕ) :
    (i < l.length → (l ++ (m ++ r))[i]? = l[i]?) ∧
      (i < m.length → (l ++ (m ++ r))[l.length + i]? = m[i]?) ∧
      (l ++ (m ++ r))[l.length + m.length + i]? = r[i]? := by
  refine ⟨fun h => List.getElem?_append_left h, fun h => ?_, ?_⟩
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_left (by omega)]
    congr 1; omega
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
    congr 1; omega

theorem getElem?_segments :
    (i < l.length → (segments ⟨l, g, r⟩ j)[i]? = l[i]?.map fun a => segment a (j, i) (j + 1, i)) ∧
      (i < numSegments g → (segments ⟨l, g, r⟩ j)[l.length + i]? =
        (generatorSegments j l.length g)[i]?) ∧
      (segments ⟨l, g, r⟩ j)[l.length + numSegments g + i]? =
        r[i]?.map fun a => segment a (j, l.length + g.src.length + i)
          (j + 1, l.length + g.tgt.length + i) := by
  have h := getElem?_beside (l.mapIdx (fun i a => segment a (j, i) (j + 1, i)))
    (generatorSegments j l.length g) (r.mapIdx fun i a => segment a (j, l.length + g.src.length + i)
      (j + 1, l.length + g.tgt.length + i)) i
  simp only [← List.append_assoc, List.length_mapIdx, length_generatorSegments,
    List.getElem?_mapIdx] at h
  exact h

theorem segmentIndex_eq (top : Bool) :
    (i < l.length → segmentIndex ⟨l, g, r⟩ top i = i) ∧
      (i < (if top then g.tgt.length else g.src.length) →
        segmentIndex ⟨l, g, r⟩ top (l.length + i) = l.length + generatorIndex top i g) ∧
      segmentIndex ⟨l, g, r⟩ top (l.length + (if top then g.tgt.length else g.src.length) + i) =
        l.length + numSegments g + i := by
  simp only [segmentIndex]
  refine ⟨fun h => if_pos h, fun h => ?_, ?_⟩
  · rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [if_neg (by omega), if_neg (by omega)]
    omega

end

/-- The strand with the colour `k` has an end at `y` in the segment number `m` of a slice above the
level `j`: it begins there when `out` holds, and ends there otherwise. -/
def IsEnd (x : Slice κ (NoCoupon κ)) (j m : ℕ) (k : κ) (y : ℕ × ℕ) (out : Bool) : Prop :=
  (y.1 = j ∧ x.src[y.2]? = some (k, out) ∧ segmentIndex x false y.2 = m) ∨
    (y.1 = j + 1 ∧ x.tgt[y.2]? = some (k, !out) ∧ segmentIndex x true y.2 = m)

/-- A strand from the bottom line to the top line has its ends there. -/
theorem isEnd_segment {x : Slice κ (NoCoupon κ)} {j m i i' : ℕ} {a : TangleEnd κ}
    (h : x.src[i]? = some a) (h' : x.tgt[i']? = some a) (hm : segmentIndex x false i = m)
    (hm' : segmentIndex x true i' = m) :
    IsEnd x j m (segment a (j, i) (j + 1, i')).1 (segment a (j, i) (j + 1, i')).2.1 true ∧
      IsEnd x j m (segment a (j, i) (j + 1, i')).1 (segment a (j, i) (j + 1, i')).2.2 false := by
  obtain ⟨k, _ | _⟩ := a
  · exact ⟨.inr ⟨rfl, h', hm'⟩, .inl ⟨rfl, h, hm⟩⟩
  · exact ⟨.inl ⟨rfl, h, hm⟩, .inr ⟨rfl, h', hm'⟩⟩

/-- The two ends of a segment. -/
theorem isEnd_of_getElem? {x : Slice κ (NoCoupon κ)} {j m : ℕ} {σ : Segment κ}
    (h : (segments x j)[m]? = some σ) :
    IsEnd x j m σ.1 σ.2.1 true ∧ IsEnd x j m σ.1 σ.2.2 false := by
  obtain ⟨l, g, r⟩ := x
  have S := getElem?_segments l r g j
  by_cases h₁ : m < l.length
  · rw [(S m).1 h₁] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    exact isEnd_segment (((getElem?_beside l g.src r m).1 h₁).trans ha)
      (((getElem?_beside l g.tgt r m).1 h₁).trans ha) ((segmentIndex_eq l r g m false).1 h₁)
      ((segmentIndex_eq l r g m true).1 h₁)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h₁)
  by_cases h₂ : m < numSegments g
  · rw [(S m).2.1 h₂] at h
    have src := fun i => (getElem?_beside l g.src r i).2.1
    have tgt := fun i => (getElem?_beside l g.tgt r i).2.1
    have low := fun i => (segmentIndex_eq l r g i false).2.1
    have upp := fun i => (segmentIndex_eq l r g i true).2.1
    cases g with
    | coupon box => exact nomatch box
    | crossing a b o =>
      obtain rfl | rfl : m = 0 ∨ m = 1 := by simp only [numSegments] at h₂; omega
      · obtain rfl := Option.some.inj h
        exact isEnd_segment (src 0 Nat.zero_lt_two) (tgt 1 Nat.one_lt_two) (low 0 Nat.zero_lt_two)
          (upp 1 Nat.one_lt_two)
      · obtain rfl := Option.some.inj h
        exact isEnd_segment (src 1 Nat.one_lt_two) (tgt 0 Nat.zero_lt_two) (low 1 Nat.one_lt_two)
          (upp 0 Nat.zero_lt_two)
    | cup a =>
      obtain rfl : m = 0 := by simp only [numSegments] at h₂; omega
      obtain rfl := Option.some.inj h
      have h₀ := tgt 0 Nat.zero_lt_two
      have h₁ := tgt 1 Nat.one_lt_two
      obtain ⟨k, _ | _⟩ := a
      · exact ⟨.inr ⟨rfl, h₀, upp 0 Nat.zero_lt_two⟩, .inr ⟨rfl, h₁, upp 1 Nat.one_lt_two⟩⟩
      · exact ⟨.inr ⟨rfl, h₁, upp 1 Nat.one_lt_two⟩, .inr ⟨rfl, h₀, upp 0 Nat.zero_lt_two⟩⟩
    | cap a =>
      obtain rfl : m = 0 := by simp only [numSegments] at h₂; omega
      obtain rfl := Option.some.inj h
      have h₀ := src 0 Nat.zero_lt_two
      have h₁ := src 1 Nat.one_lt_two
      obtain ⟨k, _ | _⟩ := a
      · exact ⟨.inl ⟨rfl, h₁, low 1 Nat.one_lt_two⟩, .inl ⟨rfl, h₀, low 0 Nat.zero_lt_two⟩⟩
      · exact ⟨.inl ⟨rfl, h₀, low 0 Nat.zero_lt_two⟩, .inl ⟨rfl, h₁, low 1 Nat.one_lt_two⟩⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h₂)
    rw [← Nat.add_assoc, (S m).2.2] at h
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [← Nat.add_assoc]
    exact isEnd_segment (((getElem?_beside l g.src r m).2.2).trans ha)
      (((getElem?_beside l g.tgt r m).2.2).trans ha) (segmentIndex_eq l r g m false).2.2
      (segmentIndex_eq l r g m true).2.2

/-- **The segment at a place of the bottom line.** -/
theorem exists_segment_src {x : Slice κ (NoCoupon κ)} {i : ℕ} {a : TangleEnd κ} (j : ℕ)
    (h : x.src[i]? = some a) : ∃ σ, (segments x j)[segmentIndex x false i]? = some σ ∧
      σ.1 = a.1 ∧ (if a.2 then σ.2.1 else σ.2.2) = (j, i) := by
  obtain ⟨l, g, r⟩ := x
  have S := getElem?_segments l r g j
  have src := getElem?_beside l g.src r
  have low := fun i => segmentIndex_eq l r g i false
  by_cases h₁ : i < l.length
  · rw [(low i).1 h₁, (S i).1 h₁, ← (src i).1 h₁]
    refine ⟨_, congrArg (Option.map _) h, ?_⟩
    obtain ⟨k, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h₁)
  by_cases h₂ : i < g.src.length
  · rw [(low i).2.1 h₂]
    replace h := ((src i).2.1 h₂).symm.trans h
    cases g with
    | coupon box => exact nomatch box
    | crossing a b o =>
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simp [Generator.src] at h₂; omega
      · obtain rfl := Option.some.inj h
        exact ⟨_, (S 0).2.1 Nat.zero_lt_two, by obtain ⟨k, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩⟩
      · obtain rfl := Option.some.inj h
        exact ⟨_, (S 1).2.1 Nat.one_lt_two, by obtain ⟨k, _ | _⟩ := b <;> exact ⟨rfl, rfl⟩⟩
    | cup a => exact absurd h₂ (Nat.not_lt_zero _)
    | cap a =>
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simp [Generator.src] at h₂; omega
      · obtain rfl := Option.some.inj h
        exact ⟨_, (S 0).2.1 Nat.zero_lt_one, by obtain ⟨k, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩⟩
      · obtain rfl := Option.some.inj h
        exact ⟨_, (S 0).2.1 Nat.zero_lt_one, by obtain ⟨k, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h₂)
    rw [← Nat.add_assoc] at h ⊢
    replace h := (src i).2.2.symm.trans h
    rw [show segmentIndex ⟨l, g, r⟩ false (l.length + g.src.length + i) = _ from (low i).2.2,
      (S i).2.2]
    refine ⟨_, congrArg (Option.map _) h, ?_⟩
    obtain ⟨k, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩

/-- **The segment at a place of the top line.** -/
theorem exists_segment_tgt {x : Slice κ (NoCoupon κ)} {i : ℕ} {a : TangleEnd κ} (j : ℕ)
    (h : x.tgt[i]? = some a) : ∃ σ, (segments x j)[segmentIndex x true i]? = some σ ∧
      σ.1 = a.1 ∧ (if a.2 then σ.2.2 else σ.2.1) = (j + 1, i) := by
  obtain ⟨l, g, r⟩ := x
  have S := getElem?_segments l r g j
  have tgt := getElem?_beside l g.tgt r
  have upp := fun i => segmentIndex_eq l r g i true
  by_cases h₁ : i < l.length
  · rw [(upp i).1 h₁, (S i).1 h₁, ← (tgt i).1 h₁]
    refine ⟨_, congrArg (Option.map _) h, ?_⟩
    obtain ⟨k, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h₁)
  by_cases h₂ : i < g.tgt.length
  · rw [(upp i).2.1 h₂]
    replace h := ((tgt i).2.1 h₂).symm.trans h
    cases g with
    | coupon box => exact nomatch box
    | crossing a b o =>
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simp [Generator.tgt] at h₂; omega
      · obtain rfl := Option.some.inj h
        exact ⟨_, (S 1).2.1 Nat.one_lt_two, by obtain ⟨k, _ | _⟩ := b <;> exact ⟨rfl, rfl⟩⟩
      · obtain rfl := Option.some.inj h
        exact ⟨_, (S 0).2.1 Nat.zero_lt_two, by obtain ⟨k, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩⟩
    | cap a => exact absurd h₂ (Nat.not_lt_zero _)
    | cup a =>
      obtain rfl | rfl : i = 0 ∨ i = 1 := by simp [Generator.tgt] at h₂; omega
      · obtain rfl := Option.some.inj h
        exact ⟨_, (S 0).2.1 Nat.zero_lt_one, by obtain ⟨k, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩⟩
      · obtain rfl := Option.some.inj h
        exact ⟨_, (S 0).2.1 Nat.zero_lt_one, by obtain ⟨k, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h₂)
    rw [← Nat.add_assoc] at h ⊢
    replace h := (tgt i).2.2.symm.trans h
    rw [show segmentIndex ⟨l, g, r⟩ true (l.length + g.tgt.length + i) = _ from (upp i).2.2,
      (S i).2.2]
    refine ⟨_, congrArg (Option.map _) h, ?_⟩
    obtain ⟨k, _ | _⟩ := a <;> exact ⟨rfl, rfl⟩

open Canon.SlicedTangle (IsPath)

section Words

variable {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))}
  {x x' : Slice κ (NoCoupon κ)} {j j' m m' : ℕ}

/-- The first slice of a path begins on its bottom line. -/
theorem src_eq_of_isPath (h : IsPath s w t) (hx : w[0]? = some x) : x.src = s := by
  cases w with
  | nil => simp at hx
  | cons y w =>
    obtain rfl := Option.some.inj hx
    exact h.1

/-- Consecutive slices of a path meet. -/
theorem tgt_eq_src_of_isPath (h : IsPath s w t) (hx : w[j]? = some x) (hx' : w[j + 1]? = some x') :
    x.tgt = x'.src := by
  induction w generalizing s j with
  | nil => simp at hx
  | cons y w ih =>
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hx
      exact (src_eq_of_isPath h.2 hx').symm
    | succ j => exact ih h.2 hx hx'

/-- The last slice of a path ends on its top line. -/
theorem tgt_eq_of_isPath (h : IsPath s w t) (hx : w[j]? = some x) (hw : w.length = j + 1) :
    x.tgt = t := by
  induction w generalizing s j with
  | nil => simp at hx
  | cons y w ih =>
    cases j with
    | zero =>
      obtain rfl := Option.some.inj hx
      obtain rfl : w = [] := List.eq_nil_of_length_eq_zero (by simpa using hw)
      exact h.2
    | succ j => exact ih h.2 hx (by simpa using hw)

/-- Strands with an end at one point have one colour; at most one begins there and at most one ends
there; and where one begins and one ends the point is between two slices. -/
theorem isEnd_unique (h : IsPath s w t) (hx : w[j]? = some x) (hx' : w[j']? = some x') {k k' : κ}
    {y : ℕ × ℕ} {out out' : Bool} (h₁ : IsEnd x j m k y out) (h₂ : IsEnd x' j' m' k' y out') :
    k = k' ∧ (out = out' → (j, m) = (j', m')) ∧ (out ≠ out' → y.1 ≠ 0 ∧ y.1 < w.length) := by
  have hj := (List.getElem?_eq_some_iff.1 hx).1
  have hj' := (List.getElem?_eq_some_iff.1 hx').1
  obtain ⟨y₁, y₂⟩ := y
  rcases h₁ with ⟨h₁, h₃, h₄⟩ | ⟨h₁, h₃, h₄⟩ <;> rcases h₂ with ⟨h₂, h₅, h₆⟩ | ⟨h₂, h₅, h₆⟩ <;>
    simp only at h₁ h₂ h₃ h₄ h₅ h₆
  · obtain rfl : j = j' := h₁.symm.trans h₂
    obtain rfl := Option.some.inj (hx.symm.trans hx')
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h₃.symm.trans h₅))
    exact ⟨rfl, fun _ => by rw [← h₄, h₆], fun h => absurd rfl h⟩
  · obtain rfl : j = j' + 1 := h₁.symm.trans h₂
    rw [tgt_eq_src_of_isPath h hx' hx] at h₅
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h₃.symm.trans h₅))
    exact ⟨rfl, fun h => by simp at h, fun _ => ⟨by simp only; omega, by simp only; omega⟩⟩
  · obtain rfl : j' = j + 1 := h₂.symm.trans h₁
    rw [tgt_eq_src_of_isPath h hx hx'] at h₃
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h₃.symm.trans h₅))
    exact ⟨rfl, fun h => by simp at h, fun _ => ⟨by simp only; omega, by simp only; omega⟩⟩
  · obtain rfl : j = j' := by omega
    obtain rfl := Option.some.inj (hx.symm.trans hx')
    obtain ⟨rfl, h⟩ := Prod.mk.inj (Option.some.inj (h₃.symm.trans h₅))
    obtain rfl := Bool.not_inj h
    exact ⟨rfl, fun _ => by rw [← h₄, h₆], fun h => absurd rfl h⟩

/-- The segment number `a.2` of the slice number `a.1` of a word. -/
def wordSegment (w : List (Slice κ (NoCoupon κ))) (a : ℕ × ℕ) : Option (Segment κ) :=
  w[a.1]?.bind fun x => (segments x a.1)[a.2]?

/-- The segment `b` begins where the segment `a` ends. -/
def Meets (w : List (Slice κ (NoCoupon κ))) (a b : ℕ × ℕ) : Prop :=
  ∃ σ τ, wordSegment w a = some σ ∧ wordSegment w b = some τ ∧ σ.2.2 = τ.2.1

/-- The slice of a segment, and the two ends of the segment. -/
theorem exists_of_wordSegment {a : ℕ × ℕ} {σ : Segment κ} (h : wordSegment w a = some σ) :
    ∃ x, w[a.1]? = some x ∧ (segments x a.1)[a.2]? = some σ ∧
      IsEnd x a.1 a.2 σ.1 σ.2.1 true ∧ IsEnd x a.1 a.2 σ.1 σ.2.2 false := by
  obtain ⟨x, hx, hσ⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨x, hx, hσ, isEnd_of_getElem? hσ⟩

/-- Segments that meet have one colour. -/
theorem Meets.colour_eq (h : IsPath s w t) {a b : ℕ × ℕ} {σ τ : Segment κ}
    (ha : wordSegment w a = some σ) (hb : wordSegment w b = some τ) (hab : Meets w a b) :
    σ.1 = τ.1 := by
  obtain ⟨σ', τ', ha', hb', hy⟩ := hab
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  obtain rfl := Option.some.inj (hb.symm.trans hb')
  obtain ⟨x, hx, -, -, h₁⟩ := exists_of_wordSegment ha
  obtain ⟨x', hx', -, h₂, -⟩ := exists_of_wordSegment hb
  exact (isEnd_unique h hx hx' h₁ (hy ▸ h₂)).1

/-- A segment is met by one segment only. -/
theorem Meets.left_unique (h : IsPath s w t) {a b c : ℕ × ℕ} (hac : Meets w a c)
    (hbc : Meets w b c) : a = b := by
  obtain ⟨σ, υ, ha, hc, h₁⟩ := hac
  obtain ⟨τ, υ', hb, hc', h₂⟩ := hbc
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  obtain ⟨x, hx, -, -, h₃⟩ := exists_of_wordSegment ha
  obtain ⟨x', hx', -, -, h₄⟩ := exists_of_wordSegment hb
  exact (isEnd_unique h hx hx' h₃ (h₁.trans h₂.symm ▸ h₄)).2.1 rfl

/-- A segment meets one segment only. -/
theorem Meets.right_unique (h : IsPath s w t) {a b c : ℕ × ℕ} (hab : Meets w a b)
    (hac : Meets w a c) : b = c := by
  obtain ⟨σ, τ, ha, hb, h₁⟩ := hab
  obtain ⟨σ', υ, ha', hc, h₂⟩ := hac
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  obtain ⟨x, hx, -, h₃, -⟩ := exists_of_wordSegment hb
  obtain ⟨x', hx', -, h₄, -⟩ := exists_of_wordSegment hc
  exact (isEnd_unique h hx hx' h₃ (h₂.symm.trans h₁ ▸ h₄)).2.1 rfl

/-- A strand whose colour is not on the two boundary lines goes on. -/
theorem exists_meets (h : IsPath s w t) {a : ℕ × ℕ} {σ : Segment κ} (ha : wordSegment w a = some σ)
    (hσ : ∀ e ∈ s ++ t, e.1 ≠ σ.1) : ∃ b, Meets w a b := by
  obtain ⟨x, hx, -, -, ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, -⟩⟩ := exists_of_wordSegment ha
  · rcases ha₀ : a.1 with _ | j
    · rw [ha₀] at hx
      rw [src_eq_of_isPath h hx] at h₂
      exact absurd rfl (hσ _ (List.mem_append_left _ (List.mem_of_getElem? h₂)))
    · have hj := (List.getElem?_eq_some_iff.1 hx).1
      obtain ⟨z, hz⟩ : ∃ z, w[j]? = some z := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      rw [ha₀] at hx
      rw [← tgt_eq_src_of_isPath h hz hx] at h₂
      obtain ⟨τ, hτ, -, hy⟩ := exists_segment_tgt j h₂
      refine ⟨(j, segmentIndex z true σ.2.2.2), σ, τ, ha, ?_, ?_⟩
      · simpa [wordSegment, hz] using hτ
      · exact (Prod.ext (h₁.trans ha₀) rfl : σ.2.2 = (j + 1, σ.2.2.2)).trans hy.symm
  · rcases hz : w[a.1 + 1]? with _ | z
    · have hj := (List.getElem?_eq_some_iff.1 hx).1
      have := List.getElem?_eq_none_iff.1 hz
      rw [tgt_eq_of_isPath h hx (by omega)] at h₂
      exact absurd rfl (hσ _ (List.mem_append_right _ (List.mem_of_getElem? h₂)))
    · rw [tgt_eq_src_of_isPath h hx hz] at h₂
      obtain ⟨τ, hτ, -, hy⟩ := exists_segment_src (a.1 + 1) h₂
      refine ⟨(a.1 + 1, segmentIndex z false σ.2.2.2), σ, τ, ha, ?_, ?_⟩
      · simpa [wordSegment, hz] using hτ
      · exact (Prod.ext h₁ rfl : σ.2.2 = (a.1 + 1, σ.2.2.2)).trans hy.symm

/-- A strand whose colour is not on the two boundary lines lies on a closed curve. -/
theorem exists_closedCurve (h : IsPath s w t) {a : ℕ × ℕ} {σ : Segment κ}
    (ha : wordSegment w a = some σ) (hσ : ∀ e ∈ s ++ t, e.1 ≠ σ.1) :
    ∃ l : List (ℕ × ℕ), a ∈ l ∧ l.Nodup ∧ (∀ b ∈ l, ∃ τ, wordSegment w b = some τ ∧ τ.1 = σ.1) ∧
      (l ++ l.take 1).IsChain (Meets w) := by
  refine exists_cycle (R := Meets w) (A := {b | ∃ τ, wordSegment w b = some τ ∧ τ.1 = σ.1}) ?_ ?_
    (fun a b c => Meets.left_unique h) ⟨σ, ha, rfl⟩
  · refine ((Set.finite_Iio w.length).biUnion fun j _ => (Set.finite_Iio
      ((w[j]?.map fun x => (segments x j).length).getD 0)).image (Prod.mk j)).subset ?_
    rintro ⟨j, m⟩ ⟨τ, hτ, -⟩
    obtain ⟨x, hx, hτ, -⟩ := exists_of_wordSegment hτ
    have hj := (List.getElem?_eq_some_iff.1 hx).1
    refine Set.mem_biUnion (Set.mem_Iio.2 hj) ⟨m, ?_, rfl⟩
    simpa [hx] using (List.getElem?_eq_some_iff.1 hτ).1
  · rintro b ⟨τ, hb, hτ⟩
    obtain ⟨c, hc⟩ := exists_meets h hb (hτ ▸ hσ)
    obtain ⟨τ', υ, hb', hc', hy⟩ := id hc
    exact ⟨c, ⟨υ, hc', (hc.colour_eq h hb hc').symm.trans hτ⟩, hc⟩

end Words

/-! ### Marked strands -/

universe u'

variable {κ' : Type u'}

/-- New colours do not move the segments. -/
theorem segments_colourStrands (f : κ' → κ) (x : Slice κ' (NoCoupon κ')) (j : ℕ) :
    segments (x.colourStrands f : Slice κ (NoCoupon κ)) j =
      (segments x j).map (Prod.map f _root_.id) := by
  have hs : ∀ (a : TangleEnd κ') (y z : ℕ × ℕ), segment (Prod.map f _root_.id a) y z =
      Prod.map f _root_.id (segment a y z) := by
    rintro ⟨k, _ | _⟩ y z <;> rfl
  have hl : ∀ (l : List (TangleEnd κ')) (y z : ℕ → ℕ × ℕ),
      (l.map (Prod.map f _root_.id)).mapIdx (fun i a => segment a (y i) (z i)) =
        (l.mapIdx fun i a => segment a (y i) (z i)).map (Prod.map f _root_.id) := fun l y z => by
    refine List.ext_getElem? fun i => ?_
    simp [hs, Function.comp_def]
  obtain ⟨l, g, r⟩ := x
  simp only [segments, Slice.colourStrands, hl, List.map_append, List.length_map,
    Canon.SlicedTangle.Generator.src_colourStrands, Canon.SlicedTangle.Generator.tgt_colourStrands]
  cases g with
  | coupon box => exact nomatch box
  | _ => simp [Generator.colourStrands, generatorSegments, hs, ← Canon.SlicedTangle.map_flip]

theorem wordSegment_recolour (f : κ' → κ) (v : List (Slice κ' (NoCoupon κ'))) (a : ℕ × ℕ) :
    wordSegment (Canon.SlicedTangle.recolour f v) a =
      (wordSegment v a).map (Prod.map f _root_.id) := by
  simp only [wordSegment, Canon.SlicedTangle.recolour, List.getElem?_map]
  rcases v[a.1]? with _ | x
  · rfl
  · simp [segments_colourStrands]

theorem meets_recolour (f : κ' → κ) {v : List (Slice κ' (NoCoupon κ'))} {a b : ℕ × ℕ} :
    Meets (Canon.SlicedTangle.recolour f v) a b ↔ Meets v a b := by
  simp only [Meets, wordSegment_recolour, Option.map_eq_some_iff]
  constructor
  · rintro ⟨_, _, ⟨σ, hσ, rfl⟩, ⟨τ, hτ, rfl⟩, h⟩
    exact ⟨σ, τ, hσ, hτ, h⟩
  · rintro ⟨σ, τ, hσ, hτ, h⟩
    exact ⟨_, _, ⟨σ, hσ, rfl⟩, ⟨τ, hτ, rfl⟩, h⟩

/-- An end with a mark. -/
def markEnd (b : Bool) (a : TangleEnd κ) : TangleEnd (κ × Bool) := ((a.1, b), a.2)

/-- An elementary tangle whose segments have the marks `q`, counted from `p`. -/
def markGenerator (q : ℕ → Bool) (p : ℕ) :
    Generator κ (NoCoupon κ) → Generator (κ × Bool) (NoCoupon (κ × Bool))
  | .crossing a b o => .crossing (markEnd (q p) a) (markEnd (q (p + 1)) b) o
  | .cup a => .cup (markEnd (q p) a)
  | .cap a => .cap (markEnd (q p) a)
  | .coupon box => nomatch box

/-- A slice whose segments have the marks `q`. -/
def markSlice (q : ℕ → Bool) (x : Slice κ (NoCoupon κ)) : Slice (κ × Bool) (NoCoupon (κ × Bool)) :=
  ⟨x.left.mapIdx fun i => markEnd (q i), markGenerator q x.left.length x.gen,
    x.right.mapIdx fun i => markEnd (q (x.left.length + numSegments x.gen + i))⟩

/-- Without its marks a marked slice is the slice. -/
theorem colourStrands_markSlice (q : ℕ → Bool) (x : Slice κ (NoCoupon κ)) :
    (markSlice q x).colourStrands Prod.fst = x := by
  have hl : ∀ (l : List (TangleEnd κ)) (f : ℕ → Bool),
      (l.mapIdx fun i => markEnd (f i)).map (Prod.map Prod.fst _root_.id) = l := fun l f => by
    refine List.ext_getElem? fun i => ?_
    simp [markEnd, Function.comp_def]
  obtain ⟨l, g, r⟩ := x
  simp only [markSlice, Slice.colourStrands, hl]
  cases g with
  | coupon box => exact nomatch box
  | _ => rfl

/-- The ends of a marked slice have the marks of their segments. -/
theorem getElem?_markSlice (q : ℕ → Bool) (x : Slice κ (NoCoupon κ)) (i : ℕ) :
    (markSlice q x).src[i]? = x.src[i]?.map (markEnd (q (segmentIndex x false i))) ∧
      (markSlice q x).tgt[i]? = x.tgt[i]?.map (markEnd (q (segmentIndex x true i))) := by
  obtain ⟨l, g, r⟩ := x
  have key : ∀ (top : Bool) (m : List (TangleEnd κ)) (m' : List (TangleEnd (κ × Bool))),
      m.length = (if top then g.tgt.length else g.src.length) → m'.length = m.length →
      (∀ k < m.length, m'[k]? = m[k]?.map (markEnd (q (l.length + generatorIndex top k g)))) →
      (l.mapIdx (fun i => markEnd (q i)) ++ (m' ++ r.mapIdx fun i =>
        markEnd (q (l.length + numSegments g + i))))[i]? =
        (l ++ (m ++ r))[i]?.map (markEnd (q (segmentIndex ⟨l, g, r⟩ top i))) := by
    intro top m m' hm hm' h
    have L := getElem?_beside l m r
    have L' := getElem?_beside (l.mapIdx fun i => markEnd (q i)) m'
      (r.mapIdx fun i => markEnd (q (l.length + numSegments g + i)))
    have I := fun i => segmentIndex_eq l r g i top
    rw [← hm] at I
    rw [hm', List.length_mapIdx] at L'
    by_cases h₁ : i < l.length
    · rw [(I i).1 h₁, (L i).1 h₁, (L' i).1 h₁, List.getElem?_mapIdx]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h₁)
    by_cases h₂ : i < m.length
    · rw [(I i).2.1 h₂, (L i).2.1 h₂, (L' i).2.1 h₂, h i h₂]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h₂)
      rw [← Nat.add_assoc, (I i).2.2, (L i).2.2, (L' i).2.2, List.getElem?_mapIdx]
  have two : ∀ {P : ℕ → Prop}, P 0 → P 1 → ∀ k < 2, P k := fun {P} h₀ h₁ k hk => by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    exacts [h₀, h₁]
  constructor
  · refine key false g.src (markGenerator q l.length g).src rfl ?_ ?_ <;> cases g with
      | coupon box => exact nomatch box
      | _ => first
        | rfl
        | exact two rfl rfl
        | exact fun k hk => absurd hk (Nat.not_lt_zero k)
  · refine key true g.tgt (markGenerator q l.length g).tgt rfl ?_ ?_ <;> cases g with
      | coupon box => exact nomatch box
      | _ => first
        | rfl
        | exact two rfl rfl
        | exact fun k hk => absurd hk (Nat.not_lt_zero k)

section Marks

variable {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))}

/-- A word of slices whose neighbours meet is a path. -/
theorem isPath_of_forall (h₀ : w = [] → s = t) (h₁ : ∀ x, w[0]? = some x → x.src = s)
    (h₂ : ∀ j x y, w[j]? = some x → w[j + 1]? = some y → x.tgt = y.src)
    (h₃ : ∀ j x, w[j]? = some x → w.length = j + 1 → x.tgt = t) : IsPath s w t := by
  induction w generalizing s with
  | nil => exact h₀ rfl
  | cons x w ih =>
    refine ⟨h₁ x rfl, ih (fun h => h₃ 0 x rfl (by simp [h])) (fun y hy => (h₂ 0 x y rfl hy).symm)
      (fun j y z hy hz => h₂ (j + 1) y z hy hz) fun j y hy hl => h₃ (j + 1) y hy (by simp [hl])⟩

/-- **Marks of strands.** If segments that meet have one mark and no strand with an end on the two
boundary lines has the mark `true`, the marked slices form a path. -/
theorem isPath_mark (h : IsPath s w t) {Q : ℕ × ℕ → Bool} (hQ : ∀ a b, Meets w a b → Q a = Q b)
    (hs : ∀ x i, w[0]? = some x → i < s.length → Q (0, segmentIndex x false i) = false)
    (ht : ∀ j x i, w[j]? = some x → w.length = j + 1 → i < t.length →
      Q (j, segmentIndex x true i) = false) :
    IsPath (s.map (markEnd false)) (w.mapIdx fun j => markSlice fun m => Q (j, m))
      (t.map (markEnd false)) := by
  refine isPath_of_forall (fun h₀ => ?_) (fun x' hx' => ?_) (fun j x' y' hx' hy' => ?_)
    fun j x' hx' hl => ?_
  · obtain rfl : w = [] := by simpa using h₀
    exact congrArg _ (show s = t from h)
  · rw [List.getElem?_mapIdx] at hx'
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hx'
    refine List.ext_getElem? fun i => ?_
    rw [(getElem?_markSlice _ x i).1, src_eq_of_isPath h hx, List.getElem?_map]
    rcases hi : s[i]? with _ | a
    · rfl
    · rw [hs x i hx (List.getElem?_eq_some_iff.1 hi).1]
  · rw [List.getElem?_mapIdx] at hx' hy'
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hx'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
    have hxy := tgt_eq_src_of_isPath h hx hy
    refine List.ext_getElem? fun i => ?_
    rw [(getElem?_markSlice _ x i).2, (getElem?_markSlice _ y i).1, hxy]
    rcases hi : y.src[i]? with _ | a
    · rfl
    · obtain ⟨σ, hσ, -, h₁⟩ := exists_segment_tgt j (hxy ▸ hi)
      obtain ⟨τ, hτ, -, h₂⟩ := exists_segment_src (j + 1) hi
      have hσ' : wordSegment w (j, segmentIndex x true i) = some σ := by simpa [wordSegment, hx]
      have hτ' : wordSegment w (j + 1, segmentIndex y false i) = some τ := by
        simpa [wordSegment, hy]
      suffices Q (j, segmentIndex x true i) = Q (j + 1, segmentIndex y false i) by rw [this]
      obtain ⟨k, _ | _⟩ := a
      · exact (hQ _ _ ⟨τ, σ, hτ', hσ', h₂.trans h₁.symm⟩).symm
      · exact hQ _ _ ⟨σ, τ, hσ', hτ', h₁.trans h₂.symm⟩
  · rw [List.getElem?_mapIdx] at hx'
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hx'
    rw [List.length_mapIdx] at hl
    refine List.ext_getElem? fun i => ?_
    rw [(getElem?_markSlice _ x i).2, tgt_eq_of_isPath h hx hl, List.getElem?_map]
    rcases hi : t[i]? with _ | a
    · rfl
    · rw [ht j x i hx hl (List.getElem?_eq_some_iff.1 hi).1]

/-- Without its marks a marked word is the word. -/
theorem recolour_mark (Q : ℕ × ℕ → Bool) : Canon.SlicedTangle.recolour Prod.fst
    (w.mapIdx fun j => markSlice fun m => Q (j, m)) = w := by
  refine List.ext_getElem? fun i => ?_
  simp [Canon.SlicedTangle.recolour, colourStrands_markSlice, Function.comp_def]

end Marks

/-! ### Closed curves -/

section ClosedCurves

variable {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))} {k : κ} {l : List (ℕ × ℕ)}

/-- The segments `l` make up, in this order, a closed curve of the colour `k`. -/
def IsClosedCurve (w : List (Slice κ (NoCoupon κ))) (k : κ) (l : List (ℕ × ℕ)) : Prop :=
  l ≠ [] ∧ l.Nodup ∧ (∀ a ∈ l, ∃ σ, wordSegment w a = some σ ∧ σ.1 = k) ∧
    (l ++ l.take 1).IsChain (Meets w)

/-- Each segment of a closed curve has a next one and a previous one. -/
theorem IsClosedCurve.exists_meets (h : IsClosedCurve w k l) {a : ℕ × ℕ} (ha : a ∈ l) :
    (∃ b ∈ l, Meets w a b) ∧ ∃ b ∈ l, Meets w b a := by
  obtain ⟨hl, -, -, hc⟩ := h
  obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.take_one, List.head?_cons, Option.toList_some, List.isChain_iff_getElem] at hc
  simp only [List.length_append, List.length_cons, List.length_nil] at hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [List.length_cons] at hi
  constructor
  · have := hc i (by omega)
    rw [List.getElem_append_left (by simpa using hi)] at this
    refine ⟨_, ?_, this⟩
    rw [List.getElem_append]
    split_ifs with h
    · exact List.getElem_mem _
    · simp
  · rcases i with _ | i
    · have := hc l.length (by omega)
      rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)] at this
      exact ⟨_, List.getElem_mem _, by simpa using this⟩
    · have := hc i (by omega)
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simpa using hi)]
        at this
      exact ⟨_, List.getElem_mem _, this⟩

/-- The colour `k` occurs on a line of a word of slices that starts on the line `s`. -/
def Occurs (s : List (TangleEnd κ)) (w : List (Slice κ (NoCoupon κ))) (k : κ) : Prop :=
  (∃ a ∈ s, a.1 = k) ∨ ∃ x ∈ w, ∃ a ∈ x.tgt, a.1 = k

/-- The bottom lines of the slices of a path are lines of the path. -/
theorem occurs_src (h : IsPath s w t) {x : Slice κ (NoCoupon κ)} (hx : x ∈ w) {a : TangleEnd κ}
    (ha : a ∈ x.src) : Occurs s w a.1 := by
  induction w generalizing s with
  | nil => simp at hx
  | cons y w ih =>
    obtain ⟨hy, h⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl ⟨a, hy ▸ ha, rfl⟩
    · obtain ⟨b, hb, e⟩ | ⟨z, hz, b, hb, e⟩ := ih h hx
      · exact .inr ⟨y, List.mem_cons_self, b, hb, e⟩
      · exact .inr ⟨z, List.mem_cons_of_mem _ hz, b, hb, e⟩

/-- The colours of the segments occur. -/
theorem occurs_of_wordSegment (h : IsPath s w t) {a : ℕ × ℕ} {σ : Segment κ}
    (ha : wordSegment w a = some σ) : Occurs s w σ.1 := by
  obtain ⟨x, hx, -, ⟨-, h₁, -⟩ | ⟨-, h₁, -⟩, -⟩ := exists_of_wordSegment ha
  · exact occurs_src h (List.mem_of_getElem? hx) (List.mem_of_getElem? h₁)
  · exact .inr ⟨x, List.mem_of_getElem? hx, _, List.mem_of_getElem? h₁, rfl⟩

/-- A colour that occurs, but not on the bottom line, is the colour of a segment. -/
theorem exists_wordSegment (hk : Occurs s w k) (hs : ∀ a ∈ s, a.1 ≠ k) :
    ∃ a σ, wordSegment w a = some σ ∧ σ.1 = k := by
  obtain ⟨a, ha, e⟩ | ⟨x, hx, a, ha, e⟩ := hk
  · exact absurd e (hs a ha)
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    obtain ⟨σ, hσ, h, -⟩ := exists_segment_tgt j hi
    exact ⟨(j, _), σ, by simpa [wordSegment, hj] using hσ, h.trans e⟩

/-- The strands of a path can be marked so that exactly those of a given closed curve have the mark
`true`. -/
theorem IsClosedCurve.exists_mark (h : IsPath s w t) (hl : IsClosedCurve w k l) :
    ∃ v, IsPath (s.map (markEnd false)) v (t.map (markEnd false)) ∧
      Canon.SlicedTangle.recolour Prod.fst v = w ∧ ∀ a σ, wordSegment w a = some σ →
        Occurs (s.map (markEnd false)) v (σ.1, decide (a ∈ l)) := by
  -- the ends of the segments of the curve are not on the boundary lines
  have inner : ∀ {a σ}, wordSegment w a = some σ → a ∈ l →
      (σ.2.1.1 ≠ 0 ∧ σ.2.1.1 < w.length) ∧ σ.2.2.1 ≠ 0 ∧ σ.2.2.1 < w.length := by
    intro a σ hσ ha
    obtain ⟨⟨b, -, σ', τ, h₁, hτ, e⟩, c, -, υ, σ'', hυ, h₂, e'⟩ := hl.exists_meets ha
    obtain rfl := Option.some.inj (hσ.symm.trans h₁)
    obtain rfl := Option.some.inj (hσ.symm.trans h₂)
    obtain ⟨x, hx, -, hi, ho⟩ := exists_of_wordSegment hσ
    obtain ⟨y, hy, -, hi', -⟩ := exists_of_wordSegment hτ
    obtain ⟨z, hz, -, -, ho'⟩ := exists_of_wordSegment hυ
    exact ⟨(isEnd_unique h hx hz hi (e' ▸ ho')).2.2 (by decide),
      (isEnd_unique h hx hy ho (e ▸ hi')).2.2 (by decide)⟩
  have hQ : ∀ a b, Meets w a b → decide (a ∈ l) = decide (b ∈ l) := fun a b hab => by
    refine decide_eq_decide.2 ⟨fun ha => ?_, fun hb => ?_⟩
    · obtain ⟨c, hc, hac⟩ := (hl.exists_meets ha).1
      exact hab.right_unique h hac ▸ hc
    · obtain ⟨c, hc, hcb⟩ := (hl.exists_meets hb).2
      exact hab.left_unique h hcb ▸ hc
  have hp := isPath_mark h hQ (fun x i hx hi => ?_) fun j x i hx hj hi => ?_
  · refine ⟨_, hp, recolour_mark fun a => decide (a ∈ l), fun a σ hσ => ?_⟩
    obtain ⟨x, hx, -, hi, -⟩ := exists_of_wordSegment hσ
    have hx' : markSlice (fun m => decide ((a.1, m) ∈ l)) x ∈
        w.mapIdx fun j => markSlice fun m => decide ((j, m) ∈ l) :=
      List.mem_of_getElem? (i := a.1) (by simp [hx])
    obtain ⟨-, h₁, h₂⟩ | ⟨-, h₁, h₂⟩ := hi
    · have := (getElem?_markSlice (fun m => decide ((a.1, m) ∈ l)) x σ.2.1.2).1
      rw [h₁, h₂] at this
      exact occurs_src hp hx' (List.mem_of_getElem? this)
    · have := (getElem?_markSlice (fun m => decide ((a.1, m) ∈ l)) x σ.2.1.2).2
      rw [h₁, h₂] at this
      exact .inr ⟨_, hx', _, List.mem_of_getElem? this, rfl⟩
  · refine decide_eq_false fun ha => ?_
    obtain ⟨σ, hσ, -, e⟩ := exists_segment_src 0 (x := x) (i := i)
      (by rw [src_eq_of_isPath h hx]; exact List.getElem?_eq_getElem hi)
    have := inner (a := (0, segmentIndex x false i)) (σ := σ) (by simpa [wordSegment, hx]) ha
    split_ifs at e <;> simp [e] at this
  · refine decide_eq_false fun ha => ?_
    obtain ⟨σ, hσ, -, e⟩ := exists_segment_tgt j (x := x) (i := i)
      (by rw [tgt_eq_of_isPath h hx hj]; exact List.getElem?_eq_getElem hi)
    have := inner (a := (j, segmentIndex x true i)) (σ := σ) (by simpa [wordSegment, hx]) ha
    split_ifs at e <;> simp [e, hj] at this

end ClosedCurves

end Published2.Links.SlicedTangle
