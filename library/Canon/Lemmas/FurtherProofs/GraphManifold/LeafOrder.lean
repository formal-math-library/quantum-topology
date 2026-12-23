/-
Partial orders that look like an oriented simply connected one-manifold.
-/
import Mathlib.Order.Interval.Set.OrderIso
import Mathlib.Topology.UnitInterval

/-!
# Leaf orders

The leaves of a taut foliation of codimension one in the universal cover form an oriented simply
connected one-manifold, which need not be Hausdorff.  Only its order is needed: one leaf is smaller
than another if a path runs from it to the other upwards.  This file collects the properties of such
an order and derives its first consequences: every point `l` has an upper and a lower side, and two
points are in one of four positions.

## Main definitions

* `IsLeafOrder L`: the partial order `L` is the order of an oriented simply connected one-manifold.
* `LeafOrder.Above l m`, `LeafOrder.Below l m`: the point `m` lies on the upper or on the lower side
  of `l`.
* `LeafOrder.Nested x y`: the point `y` lies above `x` and `x` lies below `y`.
-/

namespace FurtherProofs.GraphManifold

universe u

section

variable {L : Type u} [PartialOrder L]

/-- The set `U` is an upper side of the point `l`: it contains what is larger than `l` and nothing
else that is comparable to `l`, and one leaves or enters it only through `l`. -/
structure IsSide (l : L) (U : Set L) : Prop where
  mem : ∀ m, l < m → m ∈ U
  notMem : ∀ m, m ≤ l → m ∉ U
  mem_iff : ∀ a b, a ≤ b → ¬ (a ≤ l ∧ l ≤ b) → (a ∈ U ↔ b ∈ U)

/-- The points `a` and `b` are comparable. -/
def LeafOrder.Cmp (a b : L) : Prop := a ≤ b ∨ b ≤ a

end

/-- The partial order `L` is the order of an oriented simply connected one-manifold, Hausdorff or
not: between two comparable points lies a real interval, two intervals that begin (or end) at one
point begin (or end) together, any two points are joined by intervals, and every point separates
what lies above it from what lies below. -/
class IsLeafOrder (L : Type u) [PartialOrder L] : Prop where
  exists_strictMono : ∀ {x y : L}, x < y →
    ∃ f : unitInterval → L, StrictMono f ∧ Set.range f = Set.Icc x y
  exists_le_le : ∀ {l x y : L}, l < x → l < y → ∃ z, l < z ∧ z ≤ x ∧ z ≤ y
  exists_ge_ge : ∀ {l x y : L}, x < l → y < l → ∃ z, z < l ∧ x ≤ z ∧ y ≤ z
  joined : ∀ x y : L, Relation.ReflTransGen LeafOrder.Cmp x y
  exists_isSide : ∀ l : L, ∃ U, IsSide l U

namespace LeafOrder

variable {L : Type u} [PartialOrder L] {a b l m x y z w : L}

/-- The point `m` lies on the upper side of `l`. -/
def Above (l m : L) : Prop := ∀ U, IsSide l U → m ∈ U

/-- The point `m` lies on the lower side of `l`. -/
def Below (l m : L) : Prop := m ≠ l ∧ ¬ Above l m

/-- The point `y` lies above `x`, and `x` lies below `y`. -/
def Nested (x y : L) : Prop := Above x y ∧ Below y x

theorem Cmp.symm (h : Cmp a b) : Cmp b a := Or.symm h

theorem above_of_lt (h : l < m) : Above l m := fun _ hU => hU.mem m h

theorem above_congr (hab : a ≤ b) (h : ¬ (a ≤ l ∧ l ≤ b)) : Above l a ↔ Above l b :=
  forall₂_congr fun _ hU => hU.mem_iff a b hab h

theorem Above.not_below (h : Above l m) : ¬ Below l m := fun h' => h'.2 h

theorem eq_or_above_or_below (l m : L) : m = l ∨ Above l m ∨ Below l m := by
  by_cases h : m = l
  · exact .inl h
  · by_cases h' : Above l m
    exacts [.inr (.inl h'), .inr (.inr ⟨h, h'⟩)]

variable [IsLeafOrder L]

theorem not_above_of_le (h : m ≤ l) : ¬ Above l m := fun h' =>
  let ⟨U, hU⟩ := IsLeafOrder.exists_isSide l
  hU.notMem m h (h' U hU)

theorem not_above_self : ¬ Above l l := not_above_of_le le_rfl

theorem Above.ne (h : Above l m) : m ≠ l := fun e => not_above_of_le e.le h

theorem below_of_lt (h : m < l) : Below l m := ⟨h.ne, not_above_of_le h.le⟩

theorem Above.mono (h : Above l a) (hab : a ≤ b) : Above l b :=
  (above_congr hab fun h' => not_above_of_le h'.1 h).1 h

theorem Below.mono (h : Below l b) (hab : a ≤ b) : Below l a := by
  refine ⟨?_, fun h' => h.2 (h'.mono hab)⟩
  rintro rfl
  exact h.2 (above_of_lt (hab.lt_of_ne h.1.symm))

/-- One comes to the upper side only through the point. -/
theorem le_and_lt_of_cmp (h : Cmp a b) (ha : ¬ Above l a) (hb : Above l b) : a ≤ l ∧ l < b := by
  rcases h with h | h
  · by_contra h'
    refine ha ((above_congr h fun h'' => h' ⟨h''.1, h''.2.lt_of_ne fun e => ?_⟩).2 hb)
    exact not_above_of_le e.ge hb
  · exact absurd (hb.mono h) ha

/-- A point has only one upper side. -/
theorem above_iff_mem {U : Set L} (hU : IsSide l U) : Above l m ↔ m ∈ U := by
  refine ⟨fun h => h U hU, fun hm V hV => ?_⟩
  suffices h : ∀ w, Relation.ReflTransGen Cmp l w → (w ∈ U ↔ w ∈ V) from
    (h m (IsLeafOrder.joined l m)).1 hm
  intro w hw
  induction hw with
  | refl => exact iff_of_false (hU.notMem l le_rfl) (hV.notMem l le_rfl)
  | @tail v w _ h ih =>
    by_cases h₁ : w ≤ l
    · exact iff_of_false (hU.notMem w h₁) (hV.notMem w h₁)
    by_cases h₂ : l < w
    · exact iff_of_true (hU.mem w h₂) (hV.mem w h₂)
    rcases h with h | h
    · have h' : ¬ (v ≤ l ∧ l ≤ w) := fun h' => h₁ (h'.2.eq_or_lt.resolve_right h₂).ge
      exact (hU.mem_iff v w h h').symm.trans (ih.trans (hV.mem_iff v w h h'))
    · have h' : ¬ (w ≤ l ∧ l ≤ v) := fun h' => h₁ h'.1
      exact (hU.mem_iff w v h h').trans (ih.trans (hV.mem_iff w v h h').symm)

open OrderDual in
theorem isSide_below (l : L) : IsSide (toDual l) {m | Below l (ofDual m)} where
  mem _ h := below_of_lt (L := L) h
  notMem m h h' := by
    rcases (show l ≤ ofDual m from h).eq_or_lt with e | h
    exacts [h'.1 e.symm, h'.2 (above_of_lt h)]
  mem_iff a b h h' := by
    have h₀ : ofDual b ≤ ofDual a := h
    have h₁ : ¬ (l ≤ ofDual a ∧ ofDual b ≤ l) := h'
    refine and_congr (not_congr ⟨fun e => ?_, fun e => ?_⟩)
      (not_congr (above_congr h₀ fun h => h₁ h.symm).symm)
    exacts [absurd ⟨e.ge, h₀.trans e.le⟩ h₁, absurd ⟨e.ge.trans h₀, e.le⟩ h₁]

open OrderDual in
instance : IsLeafOrder Lᵒᵈ where
  exists_strictMono {x y} h := by
    obtain ⟨f, hf, h⟩ := IsLeafOrder.exists_strictMono (L := L) h
    refine ⟨fun t => toDual (f (unitInterval.symm t)),
      fun s t h => hf (unitInterval.strictAnti_symm h), Set.ext fun z => ?_⟩
    rw [Set.mem_Icc, and_comm]
    exact (unitInterval.symm_bijective.surjective.exists (p := fun t => f t = z)).symm.trans
      (Set.ext_iff.1 h z)
  exists_le_le h h' := IsLeafOrder.exists_ge_ge (L := L) h h'
  exists_ge_ge h h' := IsLeafOrder.exists_le_le (L := L) h h'
  joined x y := Relation.ReflTransGen.mono (fun _ _ h => Or.symm h) x y
    (IsLeafOrder.joined (L := L) x y)
  exists_isSide l := ⟨_, isSide_below (L := L) l⟩

open OrderDual in
theorem above_toDual : Above (toDual l) (toDual m) ↔ Below l m :=
  above_iff_mem (isSide_below l)

open OrderDual in
theorem below_toDual : Below (toDual l) (toDual m) ↔ Above l m := by
  unfold Below
  rw [above_toDual]
  refine ⟨fun h => ?_, fun h => ⟨h.ne, fun h' => h'.2 h⟩⟩
  exact ((eq_or_above_or_below l m).resolve_left h.1).resolve_right h.2

/-- The upper side of `x` is connected: if it does not contain `y`, it lies on one side of `y`. -/
theorem above_iff_of_below (hy : Below x y) (hz : Above x z) : Above y z ↔ Above y x := by
  have hle : ∀ v, v = x ∨ Above x v → ¬ v ≤ y := by
    rintro v (rfl | hv) h
    exacts [hy.2 (above_of_lt (h.lt_of_ne hy.1.symm)), hy.2 (hv.mono h)]
  suffices h : ∀ w, Relation.ReflTransGen Cmp x w → w = x ∨ Above x w → (Above y w ↔ Above y x) from
    h z (IsLeafOrder.joined x z) (.inr hz)
  intro w hw
  induction hw with
  | refl => exact fun _ => .rfl
  | @tail v w _ h ih =>
    intro hw
    by_cases hv : v = x ∨ Above x v
    · rw [← ih hv]
      rcases h with h | h
      exacts [(above_congr h fun h' => hle v hv h'.1).symm, above_congr h fun h' => hle w hw h'.1]
    · rcases hw with rfl | hw
      · rfl
      · have h' := le_and_lt_of_cmp h (fun h => hv (.inr h)) hw
        exact (above_congr h'.2.le fun h => hle x (.inl rfl) h.1).symm

/-- The lower side of `x` is connected: if it does not contain `y`, it lies on one side of `y`. -/
theorem below_iff_of_above (hy : Above x y) (hz : Below x z) : Below y z ↔ Below y x := by
  rw [← above_toDual, ← above_toDual]
  exact above_iff_of_below (below_toDual.2 hy) (above_toDual.2 hz)

theorem Nested.above (h : Nested x y) (hz : Above y z) : Above x z :=
  (above_iff_of_below h.2 hz).2 h.1

theorem Nested.below (h : Nested x y) (hz : Below x z) : Below y z :=
  (below_iff_of_above h.1 hz).2 h.2

theorem Nested.trans (h : Nested x y) (h' : Nested y z) : Nested x z :=
  ⟨h.above h'.1, h'.below h.2⟩

theorem nested_of_lt (h : x < y) : Nested x y := ⟨above_of_lt h, below_of_lt h⟩

theorem Nested.ne (h : Nested x y) : x ≠ y := h.1.ne.symm

theorem Nested.asymm (h : Nested x y) : ¬ Nested y x := fun h' => (h.trans h').ne rfl

/-- A point between two nested points is passed by an interval that joins them. -/
theorem Nested.lt_of_le (h : Nested x y) (h' : Nested y z) (hxz : x ≤ z) : x < y ∧ y < z := by
  have h'' := le_and_lt_of_cmp (.inl hxz) h.2.2 h'.1
  exact ⟨h''.1.lt_of_ne h.ne, h''.2⟩

theorem cmp_of_mem_Icc (ha : a ∈ Set.Icc x y) (hb : b ∈ Set.Icc x y) : Cmp a b := by
  rcases (ha.1.trans ha.2).eq_or_lt with rfl | h
  · exact .inl (ha.2.trans hb.1)
  obtain ⟨f, hf, h⟩ := IsLeafOrder.exists_strictMono h
  rw [← h] at ha hb
  obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := And.intro ha hb
  exact (le_total s t).imp (hf.monotone ·) (hf.monotone ·)

instance : DenselyOrdered L where
  dense x y hxy := by
    obtain ⟨f, hf, h⟩ := IsLeafOrder.exists_strictMono hxy
    obtain ⟨s, hs⟩ : x ∈ Set.range f := h ▸ Set.left_mem_Icc.2 hxy.le
    obtain ⟨t, ht⟩ : y ∈ Set.range f := h ▸ Set.right_mem_Icc.2 hxy.le
    obtain ⟨r, hr⟩ := exists_between (hf.lt_iff_lt.1 (hs.trans_lt (hxy.trans_eq ht.symm)))
    exact ⟨f r, hs ▸ hf hr.1, ht ▸ hf hr.2⟩

/-- Intervals are complete. -/
theorem exists_sup {S : Set L} (hne : S.Nonempty) (hS : S ⊆ Set.Icc x y) :
    ∃ s ∈ Set.Icc x y, ∀ t ∈ Set.Icc x y, s ≤ t ↔ ∀ a ∈ S, a ≤ t := by
  obtain ⟨a₀, h₀⟩ := hne
  rcases ((hS h₀).1.trans (hS h₀).2).eq_or_lt with rfl | h
  · exact ⟨x, ⟨le_rfl, le_rfl⟩, fun t ht => iff_of_true ht.1 fun a ha => (hS ha).2.trans ht.1⟩
  obtain ⟨f, hf, h⟩ := IsLeafOrder.exists_strictMono h
  rw [← h] at hS ⊢
  obtain ⟨t₀, rfl⟩ := hS h₀
  have hs := isLUB_sSup (f ⁻¹' S)
  refine ⟨f (sSup (f ⁻¹' S)), ⟨_, rfl⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [hf.le_iff_le, isLUB_le_iff hs]
  constructor
  · intro ht a ha
    obtain ⟨r, rfl⟩ := hS ha
    exact hf.monotone (ht ha)
  · exact fun ht r hr => hf.le_iff_le.1 (ht _ hr)

end LeafOrder

end FurtherProofs.GraphManifold
