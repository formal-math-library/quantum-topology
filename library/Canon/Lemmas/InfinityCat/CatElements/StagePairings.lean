import Canon.Lemmas.InfinityCat.CatElements.NerveToggle
import Canon.Lemmas.InfinityCat.CatLimits.BotStages
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Pairings of the chains of stages at the last vertex

A stage at the vertex `j` is short when its path has no vertex strictly between its ends, and low
when it starts before `j`.  Let `O` be a set of vertices and call a chain of stages proper when
all its paths omit one vertex in `O` or pass through one vertex before `j`.  The proper chains
include by an inner anodyne map into the proper or low ones, and the proper, low or short ones
into all chains.

## Main definitions and results

* `InfinityCat.Stage.addVertex`, `InfinityCat.Stage.short`: stages made from a stage or a start.
* `InfinityCat.Stage.ProperSet`, `InfinityCat.Stage.LowSet`, `InfinityCat.Stage.ShortSet`.
* `InfinityCat.Stage.lowToggle`, `InfinityCat.Stage.shortToggle`: the two pairings.
-/

universe u

open CategoryTheory Simplicial SSet CoherentNerve

namespace InfinityCat.Stage

variable {J : Type u} [LinearOrder J] {j : SimplicialThickening J}

theorem le_iff {a b : Stage j} :
    a ≤ b ↔ a.start.as ≤ b.start.as ∧ ∀ t ∈ a.path.I, b.start.as ≤ t → t ∈ b.path.I :=
  Iff.rfl

theorem start_le (a : Stage j) : a.start.as ≤ j.as :=
  SimplicialThickening.Path.le a.path

/-- Stages that precede each other are equal. -/
instance : PartialOrder (Stage j) :=
  { (inferInstance : Preorder (Stage j)) with
    le_antisymm := fun a b hab hba => by
      have h : a.start.as = b.start.as := le_antisymm hab.1 hba.1
      refine stage_ext h (Set.ext fun t => ⟨fun ht => hab.2 t ht ?_, fun ht => hba.2 t ht ?_⟩)
      · exact h ▸ a.path.left_le t ht
      · exact h.symm ▸ b.path.left_le t ht }

instance [Finite J] : Finite (Stage j) :=
  Finite.of_injective (fun a : Stage j => (a.start.as, a.path.I)) fun _ _ h =>
    stage_ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The stage with one more vertex on its path, if that lies between its ends. -/
def addVertex (a : Stage j) (t : J) : Stage j :=
  ⟨a.start,
    { I := a.path.I ∪ {x | x = t ∧ a.start.as ≤ x ∧ x ≤ j.as}
      left := Or.inl a.path.left
      right := Or.inl a.path.right
      left_le := fun x hx => hx.elim (a.path.left_le x) fun h => h.2.1
      le_right := fun x hx => hx.elim (a.path.le_right x) fun h => h.2.2 }⟩

theorem addVertex_start (a : Stage j) (t : J) : (a.addVertex t).start.as = a.start.as :=
  rfl

theorem mem_addVertex {a : Stage j} {t x : J} :
    x ∈ (a.addVertex t).path.I ↔
      x ∈ a.path.I ∨ (x = t ∧ a.start.as ≤ x ∧ x ≤ j.as) :=
  Iff.rfl

/-- The stage from `r` straight to `j`. -/
def short (r : J) (h : r ≤ j.as) : Stage j :=
  ⟨⟨r⟩, edgePath r j.as h⟩

theorem short_start (r : J) (h : r ≤ j.as) : (short r h : Stage j).start.as = r :=
  rfl

theorem mem_short {r : J} {h : r ≤ j.as} {x : J} :
    x ∈ (short r h : Stage j).path.I ↔ x = r ∨ x = j.as :=
  Iff.rfl

/-- A stage is short when its path consists of its ends. -/
def IsShort (a : Stage j) : Prop :=
  ∀ t ∈ a.path.I, t = a.start.as ∨ t = j.as

theorem isShort_short (r : J) (h : r ≤ j.as) : (short r h : Stage j).IsShort :=
  fun _ ht => ht

theorem eq_short {a : Stage j} (ha : a.IsShort) : a = short a.start.as a.start_le :=
  stage_ext rfl (Set.ext fun _ => ⟨ha _, fun h =>
    h.elim (fun e => e.symm ▸ a.path.left) fun e => e.symm ▸ a.path.right⟩)

variable (O : Set J)

/-- All paths omit one vertex in `O` or pass through one vertex before the last. -/
def ProperSet (A : Set (Stage j)) : Prop :=
  (∃ c ∈ O, ∀ a ∈ A, c ∉ a.path.I) ∨ ∃ c, ∀ a ∈ A, c < j.as ∧ c ∈ a.path.I

/-- All stages start before the last vertex. -/
def LowSet (A : Set (Stage j)) : Prop :=
  ∀ a ∈ A, a.start.as < j.as

/-- All stages are short. -/
def ShortSet (A : Set (Stage j)) : Prop :=
  ∀ a ∈ A, a.IsShort

theorem properSet_mono ⦃A B : Set (Stage j)⦄ (h : A ⊆ B) (hB : ProperSet O B) : ProperSet O A :=
  hB.imp (fun ⟨c, hc, hB⟩ => ⟨c, hc, fun a ha => hB a (h ha)⟩)
    fun ⟨c, hB⟩ => ⟨c, fun a ha => hB a (h ha)⟩

/-- The sets of stages that are proper or low. -/
def ProperOrLow (A : Set (Stage j)) : Prop :=
  ProperSet O A ∨ LowSet A

theorem properOrLow_mono ⦃A B : Set (Stage j)⦄ (h : A ⊆ B) (hB : ProperOrLow O B) :
    ProperOrLow O A :=
  hB.imp (properSet_mono O h) fun hB a ha => hB a (h ha)

/-- The sets of stages that are proper, low or short. -/
def ProperLowOrShort (A : Set (Stage j)) : Prop :=
  ProperOrLow O A ∨ ShortSet A

theorem properLowOrShort_mono ⦃A B : Set (Stage j)⦄ (h : A ⊆ B) (hB : ProperLowOrShort O B) :
    ProperLowOrShort O A :=
  hB.imp (properOrLow_mono O h) fun hB a ha => hB a (h ha)

theorem properSet_empty : ProperSet O (∅ : Set (Stage j)) :=
  Or.inr ⟨j.as, fun _ ha => absurd ha (Set.notMem_empty _)⟩

theorem nonempty_of_not_properSet {s : Finset (Stage j)} (h : ¬ProperSet O (↑s : Set (Stage j))) :
    s.Nonempty :=
  Finset.nonempty_of_ne_empty fun e => h (by rw [e, Finset.coe_empty]; exact properSet_empty O)

/-- A finite non-empty chain has a greatest element. -/
theorem exists_greatest {s : Finset (Stage j)} (hs : IsChain (· ≤ ·) (↑s : Set (Stage j)))
    (hne : s.Nonempty) : ∃ a ∈ s, ∀ b ∈ s, b ≤ a := by
  obtain ⟨a, ha, hmax⟩ := s.exists_maximal hne
  exact ⟨a, ha, fun b hb => (hs.total hb ha).elim id (hmax hb)⟩

/-! ### The pairing of the low chains -/

/-- `b` starts last and `a` is the last stage of `s` that omits the start of `b`. -/
def IsLowBase (s : Finset (Stage j)) (a b : Stage j) : Prop :=
  b ∈ s ∧ (∀ y ∈ s, y.start.as ≤ b.start.as) ∧
    a ∈ s ∧ b.start.as ∉ a.path.I ∧ ∀ y ∈ s, b.start.as ∉ y.path.I → y ≤ a

open scoped Classical in
/-- The vertex toggled in a low chain: the last stage that omits the last start, with that start
added. -/
noncomputable def lowPivot (s : Finset (Stage j)) : Stage j :=
  if h : ∃ a b, IsLowBase s a b then h.choose.addVertex h.choose_spec.choose.start.as
  else short j.as le_rfl

theorem IsLowBase.start_eq {s : Finset (Stage j)} {a b a' b' : Stage j} (h : IsLowBase s a b)
    (h' : IsLowBase s a' b') : b.start.as = b'.start.as :=
  le_antisymm (h'.2.1 b h.1) (h.2.1 b' h'.1)

theorem lowPivot_eq {s : Finset (Stage j)} {a b : Stage j} (h : IsLowBase s a b) :
    lowPivot s = a.addVertex b.start.as := by
  classical
  have h' : ∃ a b, IsLowBase s a b := ⟨a, b, h⟩
  rw [lowPivot, dif_pos h']
  have hs := h'.choose_spec.choose_spec
  have he := hs.start_eq h
  rw [he]
  congr 1
  exact le_antisymm (h.2.2.2.2 _ hs.2.2.1 (he ▸ hs.2.2.2.1))
    (hs.2.2.2.2 _ h.2.2.1 (he.symm ▸ h.2.2.2.1))

theorem exists_isLowBase {s : Finset (Stage j)} (hs : IsChain (· ≤ ·) (↑s : Set (Stage j)))
    (hne : s.Nonempty) (hlow : LowSet (↑s : Set (Stage j)))
    (hQ : ¬ProperSet O (↑s : Set (Stage j))) : ∃ a b, IsLowBase s a b := by
  classical
  obtain ⟨b, hb, hmax⟩ := exists_greatest hs hne
  have hlack : (s.filter fun y => b.start.as ∉ y.path.I).Nonempty := by
    by_contra h
    refine hQ (Or.inr ⟨b.start.as, fun y hy => ⟨hlow b hb, ?_⟩⟩)
    by_contra hy'
    exact h ⟨y, Finset.mem_filter.2 ⟨hy, hy'⟩⟩
  obtain ⟨a, ha, hamax⟩ := exists_greatest
    (hs.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) hlack
  obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
  exact ⟨a, b, hb, fun y hy => (hmax y hy).1, ha, ha',
    fun y hy hy' => hamax y (Finset.mem_filter.2 ⟨hy, hy'⟩)⟩

/-- The rank of a low chain: its last start, then the number of stages omitting it. -/
noncomputable def lowRank (s : Finset (Stage j)) : ℕ :=
  Nat.card {x : J // ∃ y ∈ s, x < y.start.as} * (Nat.card (Stage j) + 1) +
    Nat.card {y : Stage j // y ∈ s ∧ ∃ z ∈ s, (∀ w ∈ s, w.start.as ≤ z.start.as) ∧
      z.start.as ∉ y.path.I}

namespace IsLowBase

variable {s : Finset (Stage j)} {a b : Stage j} (h : IsLowBase s a b)

include h

theorem start_lt : a.start.as < b.start.as :=
  lt_of_le_of_ne (h.2.1 a h.2.2.1) fun e => h.2.2.2.1 (e ▸ a.path.left)

theorem mem_pivot : b.start.as ∈ (a.addVertex b.start.as).path.I :=
  Or.inr ⟨rfl, h.start_lt.le, b.start_le⟩

omit h in
theorem mem_of_mem_pivot {t : J} (ht : t ∈ (a.addVertex b.start.as).path.I) :
    t ∈ a.path.I ∨ t = b.start.as :=
  (mem_addVertex.1 ht).imp_right And.left

theorem lt_pivot : a < a.addVertex b.start.as :=
  lt_of_le_of_ne (le_iff.2 ⟨le_rfl, fun _ ht _ => Or.inl ht⟩) fun e =>
    h.2.2.2.1 (e.symm ▸ h.mem_pivot)

theorem mem_of_not_le {y : Stage j} (hy : y ∈ s) (hya : ¬y ≤ a) : b.start.as ∈ y.path.I :=
  Classical.not_not.1 fun hy' => hya (h.2.2.2.2 y hy hy')

theorem pivot_le {y : Stage j} (hy : y ∈ s) (hay : a ≤ y) (hya : ¬y ≤ a) :
    a.addVertex b.start.as ≤ y :=
  le_iff.2 ⟨hay.1, fun t ht hyt => (IsLowBase.mem_of_mem_pivot ht).elim (fun ht => hay.2 t ht hyt)
    fun e => e ▸ h.mem_of_not_le hy hya⟩

theorem congr {s' : Finset (Stage j)} (hb : b ∈ s') (ha : a ∈ s')
    (hs' : ∀ y ∈ s', y ∈ s ∨ y = a.addVertex b.start.as) : IsLowBase s' a b := by
  refine ⟨hb, fun y hy => ?_, ha, h.2.2.2.1, fun y hy hy' => ?_⟩
  · rcases hs' y hy with hy | rfl
    · exact h.2.1 y hy
    · exact h.start_lt.le
  · rcases hs' y hy with hy | rfl
    · exact h.2.2.2.2 y hy hy'
    · exact absurd h.mem_pivot hy'

end IsLowBase

variable [Finite J]

theorem lowRank_lt {s t : Finset (Stage j)} {a b a' b' : Stage j} (hs : IsLowBase s a' b')
    (ht : IsLowBase t a b) (hsub : ∀ y ∈ s, y ∈ t ∨ y = a.addVertex b.start.as)
    (h : a.addVertex b.start.as ∈ s) (hp : lowPivot s ∉ s) : lowRank s < lowRank t := by
  have hb' : b'.start.as ≤ b.start.as := by
    rcases hsub b' hs.1 with h' | h'
    · exact ht.2.1 b' h'
    · exact (congrArg (fun z : Stage j => z.start.as) h').le.trans ht.start_lt.le
  have hN : Nat.card {y : Stage j // y ∈ s ∧ ∃ z ∈ s, (∀ w ∈ s, w.start.as ≤ z.start.as) ∧
      z.start.as ∉ y.path.I} ≤ Nat.card (Stage j) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have hX : {x : J | ∃ y ∈ s, x < y.start.as} = Set.Iio b'.start.as :=
    Set.ext fun x => ⟨fun ⟨y, hy, hxy⟩ => hxy.trans_le (hs.2.1 y hy), fun hx => ⟨b', hs.1, hx⟩⟩
  have hX' : {x : J | ∃ y ∈ t, x < y.start.as} = Set.Iio b.start.as :=
    Set.ext fun x => ⟨fun ⟨y, hy, hxy⟩ => hxy.trans_le (ht.2.1 y hy), fun hx => ⟨b, ht.1, hx⟩⟩
  rcases hb'.lt_or_eq with hlt | heq
  · have : Nat.card {x : J // ∃ y ∈ s, x < y.start.as} <
        Nat.card {x : J // ∃ y ∈ t, x < y.start.as} := by
      refine Set.Finite.card_lt_card
        (s := {x : J | ∃ y ∈ s, x < y.start.as}) (t := {x : J | ∃ y ∈ t, x < y.start.as})
        (Set.toFinite _) ?_
      rw [hX, hX']
      exact Set.Iio_ssubset_Iio_iff.2 hlt
    rw [lowRank, lowRank]
    have := Nat.mul_le_mul_right (Nat.card (Stage j) + 1) (Nat.succ_le_of_lt this)
    rw [Nat.succ_mul] at this
    omega
  · have ha : a ∉ s := fun ha => hp <| by
      have h' : IsLowBase s a b' := by
        refine ⟨hs.1, hs.2.1, ha, heq ▸ ht.2.2.2.1, fun y hy hy' => ?_⟩
        rcases hsub y hy with h' | rfl
        · exact ht.2.2.2.2 y h' (heq ▸ hy')
        · exact absurd ht.mem_pivot (heq ▸ hy')
      rw [lowPivot_eq h', heq]
      exact h
    have hlack : Nat.card {y : Stage j // y ∈ s ∧ ∃ z ∈ s, (∀ w ∈ s, w.start.as ≤ z.start.as) ∧
          z.start.as ∉ y.path.I} <
        Nat.card {y : Stage j // y ∈ t ∧ ∃ z ∈ t, (∀ w ∈ t, w.start.as ≤ z.start.as) ∧
          z.start.as ∉ y.path.I} := by
      refine Set.Finite.card_lt_card (Set.toFinite _) ⟨?_, fun hh => ha
        (hh (show a ∈ t ∧ _ from ⟨ht.2.2.1, b, ht.1, ht.2.1, ht.2.2.2.1⟩)).1⟩
      rintro y ⟨hy, z, hz, hzmax, hzy⟩
      have hze : z.start.as = b.start.as :=
        (le_antisymm (hs.2.1 z hz) (hzmax b' hs.1)).trans heq
      rw [hze] at hzy
      rcases hsub y hy with h' | rfl
      · exact ⟨h', b, ht.1, ht.2.1, hzy⟩
      · exact absurd ht.mem_pivot hzy
    have : Nat.card {x : J // ∃ y ∈ s, x < y.start.as} =
        Nat.card {x : J // ∃ y ∈ t, x < y.start.as} := by
      change Nat.card {x : J | ∃ y ∈ s, x < y.start.as} = Nat.card {x : J | ∃ y ∈ t, x < y.start.as}
      rw [hX, hX', heq]
    rw [lowRank, lowRank, this]
    omega

/-- The pairing of the low chains that are not proper. -/
noncomputable def lowToggle : NerveToggle (ProperSet O (j := j)) (ProperOrLow O) where
  pivot := lowPivot
  rank := lowRank
  comparable {s} hs hR hQ y hy := by
    obtain ⟨a, b, h⟩ := exists_isLowBase O hs (nonempty_of_not_properSet O hQ)
      (hR.resolve_left hQ) hQ
    rw [lowPivot_eq h]
    by_cases hya : y ≤ a
    · exact Or.inl (hya.trans h.lt_pivot.le)
    · exact Or.inr (h.pivot_le hy ((hs.total hy h.2.2.1).resolve_left hya) hya)
  exists_lt {s} hs hR hQ := by
    obtain ⟨a, b, h⟩ := exists_isLowBase O hs (nonempty_of_not_properSet O hQ)
      (hR.resolve_left hQ) hQ
    rw [lowPivot_eq h]
    exact ⟨a, h.2.2.1, h.lt_pivot⟩
  exists_gt {s} hs hR hQ := by
    obtain ⟨a, b, h⟩ := exists_isLowBase O hs (nonempty_of_not_properSet O hQ)
      (hR.resolve_left hQ) hQ
    rw [lowPivot_eq h]
    have hba : ¬b ≤ a := fun hle => h.start_lt.not_ge hle.1
    exact ⟨b, h.1, lt_of_le_of_ne
      (h.pivot_le h.1 ((hs.total h.1 h.2.2.1).resolve_left hba) hba)
      fun e => h.start_lt.ne
        ((a.addVertex_start b.start.as).symm.trans (congrArg (fun z : Stage j => z.start.as) e))⟩
  insert_mem {s} hs hR hQ _ := by
    classical
    have hlow := hR.resolve_left hQ
    obtain ⟨a, b, h⟩ := exists_isLowBase O hs (nonempty_of_not_properSet O hQ) hlow hQ
    rw [lowPivot_eq h]
    refine ⟨Or.inr fun y hy => ?_, lowPivot_eq (h.congr (Finset.mem_insert_of_mem h.1)
      (Finset.mem_insert_of_mem h.2.2.1) fun y hy => (Finset.mem_insert.1 hy).symm)⟩
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hy) with rfl | hy
    · exact hlow a h.2.2.1
    · exact hlow y hy
  erase_mem {s} hs hR hQ _ := by
    classical
    have hlow := hR.resolve_left hQ
    obtain ⟨a, b, h⟩ := exists_isLowBase O hs (nonempty_of_not_properSet O hQ) hlow hQ
    rw [lowPivot_eq h]
    have ha : a ∈ s.erase (a.addVertex b.start.as) :=
      Finset.mem_erase.2 ⟨h.lt_pivot.ne, h.2.2.1⟩
    have hb : b ∈ s.erase (a.addVertex b.start.as) :=
      Finset.mem_erase.2 ⟨fun e => h.start_lt.ne' ((congrArg (fun z : Stage j => z.start.as) e).trans
        (a.addVertex_start b.start.as)), h.1⟩
    refine ⟨fun hQ' => hQ ?_, lowPivot_eq (h.congr hb ha fun y hy =>
      Or.inl (Finset.mem_of_mem_erase hy))⟩
    rcases hQ' with ⟨c, hc, hc'⟩ | ⟨c, hc⟩
    · refine Or.inl ⟨c, hc, fun y hy hcy => ?_⟩
      by_cases hyp : y = a.addVertex b.start.as
      · subst hyp
        rcases IsLowBase.mem_of_mem_pivot hcy with hca | rfl
        · exact hc' a (Finset.mem_coe.2 ha) hca
        · exact hc' b (Finset.mem_coe.2 hb) b.path.left
      · exact hc' y (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hyp, hy⟩)) hcy
    · refine Or.inr ⟨c, fun y hy => ⟨(hc a (Finset.mem_coe.2 ha)).1, ?_⟩⟩
      by_cases hyp : y = a.addVertex b.start.as
      · subst hyp
        exact Or.inl (hc a (Finset.mem_coe.2 ha)).2
      · exact (hc y (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hyp, hy⟩))).2
  rank_lt {s t} ht htR htQ htp hs hsR hsQ hsp hmem hsub := by
    classical
    obtain ⟨a, b, h⟩ := exists_isLowBase O ht (nonempty_of_not_properSet O htQ)
      (htR.resolve_left htQ) htQ
    obtain ⟨a', b', h'⟩ := exists_isLowBase O hs (nonempty_of_not_properSet O hsQ)
      (hsR.resolve_left hsQ) hsQ
    rw [lowPivot_eq h] at hmem hsub
    exact lowRank_lt h' h (fun y hy => (Finset.mem_insert.1 (hsub hy)).symm) hmem hsp

/-! ### The pairing of the chains that are not short -/

/-- `x` is the last stage of `s` that is not short and `q` the vertex of its path before the
last one. -/
def IsShortBase (s : Finset (Stage j)) (x : Stage j) (q : J) : Prop :=
  x ∈ s ∧ ¬x.IsShort ∧ (∀ y ∈ s, ¬y.IsShort → y ≤ x) ∧
    q ∈ x.path.I ∧ q < j.as ∧ ∀ t ∈ x.path.I, t < j.as → t ≤ q

open scoped Classical in
/-- The vertex toggled in a chain that is not short: the short stage from the last inner vertex
of its last stage that is not short. -/
noncomputable def shortPivot (s : Finset (Stage j)) : Stage j :=
  if h : ∃ q x, IsShortBase s x q then short h.choose h.choose_spec.choose_spec.2.2.2.2.1.le
  else short j.as le_rfl

omit [Finite J] in
theorem shortPivot_eq {s : Finset (Stage j)} {x : Stage j} {q : J} (h : IsShortBase s x q) :
    shortPivot s = short q h.2.2.2.2.1.le := by
  classical
  have h' : ∃ q x, IsShortBase s x q := ⟨q, x, h⟩
  rw [shortPivot, dif_pos h']
  have hs := h'.choose_spec.choose_spec
  have hx : x = h'.choose_spec.choose :=
    le_antisymm (hs.2.2.1 x h.1 h.2.1) (h.2.2.1 _ hs.1 hs.2.1)
  congr 1
  exact le_antisymm (h.2.2.2.2.2 _ (hx.symm ▸ hs.2.2.2.1) hs.2.2.2.2.1)
    (hs.2.2.2.2.2 q (hx ▸ h.2.2.2.1) h.2.2.2.2.1)

theorem exists_isShortBase {s : Finset (Stage j)} (hs : IsChain (· ≤ ·) (↑s : Set (Stage j)))
    (hQ : ¬ProperLowOrShort O (↑s : Set (Stage j))) :
    ∃ x q, IsShortBase s x q := by
  classical
  have hbad : (s.filter fun y => ¬y.IsShort).Nonempty := by
    by_contra h
    refine hQ (Or.inr fun y hy => ?_)
    by_contra hy'
    exact h ⟨y, Finset.mem_filter.2 ⟨hy, hy'⟩⟩
  obtain ⟨x, hx, hmax⟩ := exists_greatest
    (hs.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) hbad
  obtain ⟨hx, hx'⟩ := Finset.mem_filter.1 hx
  obtain ⟨t, ht, ht'⟩ : ∃ t ∈ x.path.I, t < j.as := by
    by_contra h
    refine hx' fun t ht => Or.inr ((x.path.le_right t ht).antisymm ?_)
    exact not_lt.1 fun hlt => h ⟨t, ht, hlt⟩
  obtain ⟨q, hq, hqmax⟩ := Set.exists_max_image {t | t ∈ x.path.I ∧ t < j.as} id
    (Set.toFinite _) ⟨t, ht, ht'⟩
  exact ⟨x, q, hx, hx', fun y hy hy' => hmax y (Finset.mem_filter.2 ⟨hy, hy'⟩), hq.1, hq.2,
    fun t ht ht' => hqmax t ⟨ht, ht'⟩⟩

namespace IsShortBase

variable {s : Finset (Stage j)} {x : Stage j} {q : J} (h : IsShortBase s x q)

include h

omit [Finite J] in
theorem lt_pivot : x < short q h.2.2.2.2.1.le := by
  refine lt_of_le_of_ne (le_iff.2 ⟨x.path.left_le q h.2.2.2.1, fun t ht hqt => ?_⟩)
    fun e => h.2.1 (e.symm ▸ isShort_short _ _)
  rcases (x.path.le_right t ht).lt_or_eq with hlt | rfl
  · exact mem_short.2 (Or.inl (le_antisymm (h.2.2.2.2.2 t ht hlt) hqt))
  · exact mem_short.2 (Or.inr rfl)

omit [Finite J] in
theorem pivot_le {y : Stage j} (hy : y ∈ s) (hxy : x ≤ y) (hne : ¬y ≤ x) :
    short q h.2.2.2.2.1.le ≤ y := by
  have hyS : y.IsShort := Classical.not_not.1 fun hy' => hne (h.2.2.1 y hy hy')
  have hqy : y.start.as ≤ q → q = y.start.as := fun hle =>
    (hyS q (hxy.2 q h.2.2.2.1 hle)).resolve_right h.2.2.2.2.1.ne
  refine le_iff.2 ⟨?_, fun t ht hyt => ?_⟩
  · rcases le_total y.start.as q with hle | hle
    · exact (hqy hle).le
    · exact hle
  · rcases mem_short.1 ht with rfl | rfl
    · exact (hqy hyt).symm ▸ y.path.left
    · exact y.path.right

omit [Finite J] in
theorem congr {s' : Finset (Stage j)} (hx : x ∈ s')
    (hs' : ∀ y ∈ s', y ∈ s ∨ y = short q h.2.2.2.2.1.le) : IsShortBase s' x q :=
  ⟨hx, h.2.1, fun y hy hy' => (hs' y hy).elim (fun hy => h.2.2.1 y hy hy')
    fun e => absurd (e.symm ▸ isShort_short q h.2.2.2.2.1.le) hy', h.2.2.2⟩

end IsShortBase

omit [Finite J] in
theorem exists_trivial_mem {s : Finset (Stage j)}
    (hQ : ¬ProperLowOrShort O (↑s : Set (Stage j))) :
    ∃ b ∈ s, b.start.as = j.as ∧ ∀ t ∈ b.path.I, t = j.as := by
  by_contra h
  refine hQ (Or.inl (Or.inr fun b hb => b.start_le.lt_of_ne fun e => h ⟨b, hb, e, fun t ht => ?_⟩))
  exact le_antisymm (b.path.le_right t ht) (e ▸ b.path.left_le t ht)

/-- The pairing of the chains that are neither proper, low nor short. -/
noncomputable def shortToggle : NerveToggle (ProperLowOrShort O (j := j)) (fun _ => True) where
  pivot := shortPivot
  rank s := Nat.card {y : Stage j // y ∈ s ∧ ¬y.IsShort}
  comparable {s} hs _ hQ y hy := by
    obtain ⟨x, q, h⟩ := exists_isShortBase O hs hQ
    rw [shortPivot_eq h]
    by_cases hyx : y ≤ x
    · exact Or.inl (hyx.trans h.lt_pivot.le)
    · exact Or.inr (h.pivot_le hy ((hs.total hy h.1).resolve_left hyx) hyx)
  exists_lt {s} hs _ hQ := by
    obtain ⟨x, q, h⟩ := exists_isShortBase O hs hQ
    rw [shortPivot_eq h]
    exact ⟨x, h.1, h.lt_pivot⟩
  exists_gt {s} hs _ hQ := by
    obtain ⟨x, q, h⟩ := exists_isShortBase O hs hQ
    rw [shortPivot_eq h]
    obtain ⟨b, hb, hbj, hbI⟩ := exists_trivial_mem O hQ
    have hbx : ¬b ≤ x := fun hle => h.2.1 fun t ht => Or.inr
      (le_antisymm (x.path.le_right t ht) (hbj ▸ hle.1.trans (x.path.left_le t ht)))
    exact ⟨b, hb, lt_of_le_of_ne (h.pivot_le hb ((hs.total hb h.1).resolve_left hbx) hbx)
      fun e => h.2.2.2.2.1.ne ((congrArg (fun z : Stage j => z.start.as) e).trans hbj)⟩
  insert_mem {s} hs _ hQ _ := by
    classical
    obtain ⟨x, q, h⟩ := exists_isShortBase O hs hQ
    rw [shortPivot_eq h]
    exact ⟨trivial, shortPivot_eq (h.congr (Finset.mem_insert_of_mem h.1) fun y hy =>
      (Finset.mem_insert.1 hy).symm)⟩
  erase_mem {s} hs _ hQ _ := by
    classical
    obtain ⟨x, q, h⟩ := exists_isShortBase O hs hQ
    rw [shortPivot_eq h]
    obtain ⟨b, hb, hbj, hbI⟩ := exists_trivial_mem O hQ
    have hx : x ∈ s.erase (short q h.2.2.2.2.1.le) :=
      Finset.mem_erase.2 ⟨h.lt_pivot.ne, h.1⟩
    have hb' : b ∈ s.erase (short q h.2.2.2.2.1.le) := Finset.mem_erase.2
      ⟨fun e => h.2.2.2.2.1.ne' (hbj.symm.trans (congrArg (fun z : Stage j => z.start.as) e)), hb⟩
    refine ⟨fun hQ' => ?_, shortPivot_eq (h.congr hx fun y hy =>
      Or.inl (Finset.mem_of_mem_erase hy))⟩
    rcases hQ' with ((⟨c, hc, hc'⟩ | ⟨c, hc⟩) | hlow) | hshort
    · refine hQ (Or.inl (Or.inl (Or.inl ⟨c, hc, fun y hy hcy => ?_⟩)))
      by_cases hyp : y = short q h.2.2.2.2.1.le
      · subst hyp
        rcases mem_short.1 hcy with rfl | rfl
        · exact hc' x (Finset.mem_coe.2 hx) h.2.2.2.1
        · exact hc' x (Finset.mem_coe.2 hx) x.path.right
      · exact hc' y (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hyp, hy⟩)) hcy
    · exact (hc b (Finset.mem_coe.2 hb')).1.ne (hbI c (hc b (Finset.mem_coe.2 hb')).2)
    · exact (hlow b (Finset.mem_coe.2 hb')).ne hbj
    · exact h.2.1 (hshort x (Finset.mem_coe.2 hx))
  rank_lt {s t} ht _ htQ _ hs _ hsQ hsp hmem hsub := by
    classical
    obtain ⟨x, q, h⟩ := exists_isShortBase O ht htQ
    rw [shortPivot_eq h] at hmem hsub
    have hxs : x ∉ s := fun hxs => hsp <| by
      rw [shortPivot_eq (h.congr hxs fun y hy => (Finset.mem_insert.1 (hsub hy)).symm)]
      exact hmem
    refine Set.Finite.card_lt_card (Set.toFinite _) ⟨?_, fun hh => hxs
      (hh (show x ∈ t ∧ ¬x.IsShort from ⟨h.1, h.2.1⟩)).1⟩
    rintro y ⟨hy, hy'⟩
    rcases Finset.mem_insert.1 (hsub hy) with rfl | hyt
    · exact absurd (isShort_short _ _) hy'
    · exact ⟨hyt, hy'⟩

end InfinityCat.Stage
