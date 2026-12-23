/-
The finite check of the types of layerings under the turns of a disc with four doubled points.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Layering
import Mathlib.Data.Fintype.BigOperators

/-!
# Types of layerings that a turn keeps

Eight marked points lie on the circle in four groups of two, and four strands enter in two of the
groups.  For every pairing of the entering points with the leaving ones and every turn that keeps
or exchanges these two families, some ranks of the strands and some exchanges inside groups give
a type that the turn keeps.  The ranks may be taken in the order of the entering points, and the
exchanges are found by a search through the sixteen sets of groups.

## Main definitions

* `LinkPoly.Mutation.groupSwap`: the exchange of the two points in each of some groups.
* `LinkPoly.Mutation.turnPoint`, `LinkPoly.Mutation.turnRank`: the turns on points and on ranks.

## Main statements

* `LinkPoly.Mutation.exists_sameType_turn`: some ranks and exchanges give a type kept by the turn.
-/

namespace LinkPoly

namespace Mutation

/-- The exchange of the two points in each group of `S`, the group of `p` being `p / 2`. -/
def groupSwap (S : Fin 4 → Bool) (p : ZMod 8) : ZMod 8 :=
  if S ⟨p.val / 2, by have := p.val_lt; omega⟩ then (if p.val % 2 = 0 then p + 1 else p - 1) else p

/-- The three turns of the eight points: the rotation and the two reflections. -/
def turnPoint : Fin 3 → ZMod 8 → ZMod 8 :=
  ![fun p => p + 4, fun p => 3 - p, fun p => 7 - p]

/-- A turn over reverses the order of four ranks. -/
def turnRank (t : Fin 3) (r : ℕ) : ℕ :=
  if t = 0 then r else 3 - r

namespace TurnCheck

/-- The turns on the numbers of the points. -/
def turnNat : ℕ → ℕ → ℕ
  | 0, x => (x + 4) % 8
  | 1, x => (11 - x) % 8
  | _, x => 7 - x

/-- The turns on ranks. -/
def turnRankNat : ℕ → ℕ → ℕ
  | 0, r => r
  | _, r => 3 - r

/-- The exchange of points in the groups with the bits of `S`. -/
def swapNat (S x : ℕ) : ℕ :=
  if S / 2 ^ (x / 2) % 2 = 1 then (if x % 2 = 0 then x + 1 else x - 1) else x

/-- The six choices of the four entering points, the leaving ones being those of `5 - k`. -/
def marks : ℕ → List ℕ
  | 0 => [0, 1, 2, 3]
  | 1 => [0, 1, 4, 5]
  | 2 => [0, 1, 6, 7]
  | 3 => [2, 3, 4, 5]
  | 4 => [2, 3, 6, 7]
  | _ => [4, 5, 6, 7]

/-- The ranks of the points: entering points in their order, leaving ones given by `v`. -/
def ranks (k : ℕ) (v : List ℕ) : List ℕ :=
  (List.range 8).map fun x =>
    if x ∈ marks k then (marks k).idxOf x else v.getD ((marks (5 - k)).idxOf x) 0

/-- The other point of the same rank. -/
def partners (r : List ℕ) : List ℕ :=
  (List.range 8).map fun x =>
    ((List.range 8).find? fun y => y != x && r.getD y 0 == r.getD x 0).getD x

/-- A number strictly between two others. -/
def betweenNat (p q x : ℕ) : Bool :=
  decide (min p q < x) && decide (x < max p q)

/-- The test of a set `S` of groups for ranks `r` with partners `w` under the turn `t`. -/
def check (t : ℕ) (r w : List ℕ) (S : ℕ) : Bool :=
  (List.range 8).all fun p => (List.range 8).all fun q =>
    let a := r.getD (swapNat S p) 0
    let b := r.getD (swapNat S q) 0
    let a' := turnRankNat t (r.getD (swapNat S (turnNat t p)) 0)
    let b' := turnRankNat t (r.getD (swapNat S (turnNat t q)) 0)
    let p' := swapNat S (w.getD (swapNat S p) 0)
    let q' := swapNat S (w.getD (swapNat S q) 0)
    ((a == b) == (a' == b')) && (!(a == b) || p == q || p' == q) &&
      ((betweenNat p p' q == betweenNat p p' q') || (decide (a < b) == decide (a' < b')))

/-- The turn keeps or exchanges the entering and the leaving points. -/
def turnable (t k : ℕ) : Bool :=
  ((List.range 8).all fun x => decide (turnNat t x ∈ marks k) == decide (x ∈ marks k)) ||
    ((List.range 8).all fun x => decide (turnNat t x ∈ marks k) != decide (x ∈ marks k))

/-- The test of all pairings for one choice of the entering points and one turn. -/
def checkAll (k t : ℕ) : Bool :=
  !turnable t k || (List.range 4).all fun a => (List.range 4).all fun b => a == b ||
    (List.range 4).all fun c => c == a || c == b || (List.range 4).all fun d =>
      d == a || d == b || d == c || (List.range 16).any (check t (ranks k [a, b, c, d])
        (partners (ranks k [a, b, c, d])))

/-- All cases pass. -/
theorem checkAll_eq_true : ∀ k < 6, ∀ t < 3, checkAll k t = true := by
  decide +kernel

/-- The four points of a choice are listed in their order. -/
theorem marks_index : ∀ k < 6, ∀ i < 4, (marks k).getD i 0 < 8 ∧
    (marks k).getD i 0 ∈ marks k ∧ (marks k).idxOf ((marks k).getD i 0) = i := by
  decide

/-- A point of a choice stands in its list. -/
theorem marks_mem : ∀ k < 6, ∀ x < 8, x ∈ marks k →
    (marks k).idxOf x < 4 ∧ (marks k).getD ((marks k).idxOf x) 0 = x := by
  decide

/-- A point outside a choice is in the opposite choice. -/
theorem marks_not_mem : ∀ k < 6, ∀ x < 8, x ∉ marks k → x ∈ marks (5 - k) := by
  decide

/-- Opposite choices have no common point. -/
theorem marks_disjoint : ∀ k < 6, ∀ x < 8, x ∈ marks (5 - k) → x ∉ marks k := by
  decide

/-- Two groups of four give one of the six choices. -/
theorem exists_marks : ∀ g : Fin 4 → Bool,
    (Finset.univ.filter fun p : ZMod 8 =>
        g ⟨p.val / 2, by have := p.val_lt; omega⟩ = true).card = 4 →
      ∃ k : Fin 6, ∀ p : ZMod 8,
        g ⟨p.val / 2, by have := p.val_lt; omega⟩ = decide (p.val ∈ marks k) := by
  decide +kernel

/-- The exchanges on numbers and on points agree. -/
theorem val_groupSwap : ∀ S : Fin 16, ∀ p : ZMod 8,
    (groupSwap (fun j => decide ((S : ℕ) / 2 ^ (j : ℕ) % 2 = 1)) p).val = swapNat S p.val := by
  decide

/-- The turns on numbers and on points agree. -/
theorem val_turnPoint : ∀ t : Fin 3, ∀ p : ZMod 8, (turnPoint t p).val = turnNat t p.val := by
  decide

/-- The turns on ranks agree. -/
theorem turnRank_eq (t : Fin 3) (r : ℕ) : turnRank t r = turnRankNat t r := by
  fin_cases t <;> rfl

/-- The test of a set of groups gives one type. -/
theorem sameType_of_check {t : Fin 3} {r w : List ℕ} {S : Fin 16}
    (h : check t r w S = true) :
    SameType ((fun p => r.getD p.val 0) ∘
        groupSwap fun j => decide ((S : ℕ) / 2 ^ (j : ℕ) % 2 = 1))
      fun p => turnRank t (r.getD
        (groupSwap (fun j => decide ((S : ℕ) / 2 ^ (j : ℕ) % 2 = 1)) (turnPoint t p)).val 0) := by
  simp only [check, List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  simp only [Function.comp_def, val_groupSwap, val_turnPoint, turnRank_eq]
  have hlt : ∀ p : ZMod 8, p.val < 8 := fun p => p.val_lt
  have hsame : ∀ p x : ZMod 8, ¬ Between p p x := fun p x hb => by
    obtain ⟨h1, h2⟩ := hb
    omega
  refine ⟨fun p q => ?_, fun p q p' q' e e' hint => ?_⟩
  · have := (h p.val (hlt p) q.val (hlt q)).1.1
    rw [Bool.eq_iff_iff] at this
    simpa only [beq_iff_eq] using this
  · have mate : ∀ {p q : ZMod 8}, r.getD (swapNat S p.val) 0 = r.getD (swapNat S q.val) 0 →
        p = q ∨ swapNat S (w.getD (swapNat S p.val) 0) = q.val := fun {p q} e => by
      rcases (h p.val (hlt p) q.val (hlt q)).1.2 with (h1 | h1) | h1
      · exact absurd e h1
      · exact Or.inl (ZMod.val_injective 8 h1)
      · exact Or.inr h1
    rcases mate e with rfl | hq
    · exact absurd (iff_of_false (hsame _ _) (hsame _ _)) hint
    rcases mate e' with rfl | hq'
    · exact absurd Iff.rfl hint
    have := (h p.val (hlt p) p'.val (hlt p')).2
    rw [hq, hq'] at this
    simp only [betweenNat, ← Bool.decide_and, decide_eq_decide] at this
    exact this.resolve_left hint

end TurnCheck

open TurnCheck in
/-- **Some ranks and exchanges give a type that the turn keeps.**  The directions `dir` are the
same within each group and two groups enter; `κ₀` gives four ranks, each once on the entering
points and once on the leaving ones; the turn `t` keeps or exchanges the two families. -/
theorem exists_sameType_turn {dir : ZMod 8 → Bool}
    (hgroup : ∀ p, dir (groupSwap (fun _ => true) p) = dir p)
    (htwo : (Finset.univ.filter fun p => dir p = true).card = 4) {κ₀ : ZMod 8 → ℕ}
    (hlt : ∀ p, κ₀ p < 4) (hinj : ∀ p q, dir p = dir q → κ₀ p = κ₀ q → p = q) (t : Fin 3)
    (ht : (∀ p, dir (turnPoint t p) = dir p) ∨ ∀ p, dir (turnPoint t p) = !dir p) :
    ∃ κ : ZMod 8 → ℕ, (∀ p, κ p < 4) ∧ (∀ p q, κ p = κ q ↔ κ₀ p = κ₀ q) ∧
      ∃ S : Fin 4 → Bool, SameType (κ ∘ groupSwap S)
        fun p => turnRank t (κ (groupSwap S (turnPoint t p))) := by
  let g : Fin 4 → Bool := fun j => dir ((2 * (j : ℕ) : ℕ) : ZMod 8)
  have hdir : ∀ p, dir p = g ⟨p.val / 2, by have := p.val_lt; omega⟩ := fun p => by
    have e : ∀ p : ZMod 8, ((2 * (p.val / 2) : ℕ) : ZMod 8) = p ∨
        ((2 * (p.val / 2) : ℕ) : ZMod 8) = groupSwap (fun _ => true) p := by decide
    rcases e p with e | e
    · exact congrArg dir e.symm
    · exact (hgroup p).symm.trans (congrArg dir e.symm)
  obtain ⟨⟨k, hk⟩, hmem⟩ := exists_marks g (by simpa only [hdir] using htwo)
  have hd : ∀ p, dir p = decide (p.val ∈ marks k) := fun p => (hdir p).trans (hmem p)
  have hcast : ∀ {x : ℕ}, x < 8 → (x : ZMod 8).val = x := fun hx => ZMod.val_cast_of_lt hx
  let e : Fin 4 → Fin 4 := fun i => ⟨κ₀ ((marks k).getD i 0 : ℕ), hlt _⟩
  have hkk : 5 - k < 6 := by omega
  have hcomp : ∀ i : ℕ, i < 4 →
      dir (((marks k).getD i 0 : ℕ) : ZMod 8) = true ∧
        dir (((marks (5 - k)).getD i 0 : ℕ) : ZMod 8) = false := fun i hi => by
    obtain ⟨h1, h2, -⟩ := marks_index k hk i hi
    obtain ⟨h1', h2', -⟩ := marks_index (5 - k) hkk i hi
    rw [hd, hd, hcast h1, hcast h1']
    exact ⟨decide_eq_true h2, decide_eq_false (marks_disjoint k hk _ h1' h2')⟩
  have hinjMark : ∀ {l : ℕ}, l < 6 → ∀ {i j : ℕ}, i < 4 → j < 4 →
      (((marks l).getD i 0 : ℕ) : ZMod 8) = (((marks l).getD j 0 : ℕ) : ZMod 8) → i = j :=
    fun {l} hl {i j} hi hj h => by
      obtain ⟨h1, -, h3⟩ := marks_index l hl i hi
      obtain ⟨h1', -, h3'⟩ := marks_index l hl j hj
      have := congrArg ZMod.val h
      rw [hcast h1, hcast h1'] at this
      rw [← h3, ← h3', this]
  have einj : Function.Injective e := fun i j h => Fin.ext <| hinjMark hk i.2 j.2 <|
    hinj _ _ ((hcomp i i.2).1.trans (hcomp j j.2).1.symm) (congrArg Fin.val h)
  have hsur : ∀ j : Fin 4, ∃ i, e i = ⟨κ₀ (((marks (5 - k)).getD j 0 : ℕ) : ZMod 8), hlt _⟩ :=
    fun j => Finite.injective_iff_surjective.1 einj _
  choose π hπ using hsur
  have hπinj : ∀ i j : Fin 4, i ≠ j → (π i : ℕ) ≠ π j := fun i j hij h => hij <| Fin.ext <|
    hinjMark hkk i.2 j.2 <| hinj _ _ ((hcomp i i.2).2.trans (hcomp j j.2).2.symm) <| by
      have := congrArg e (Fin.ext h)
      rw [hπ, hπ] at this
      exact congrArg Fin.val this
  have hv : ∀ j (hj : j < 4),
      [(π 0 : ℕ), π 1, π 2, π 3].getD j 0 = π ⟨j, hj⟩ := fun j hj => by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hturn : turnable t k = true := by
    have hx : ∀ x < 8, decide (turnNat t x ∈ marks k) = dir (turnPoint t (x : ZMod 8)) ∧
        decide (x ∈ marks k) = dir (x : ZMod 8) := fun x hx => by
      rw [hd, hd, val_turnPoint, hcast hx]
      exact ⟨rfl, rfl⟩
    simp only [turnable, Bool.or_eq_true, List.all_eq_true, List.mem_range]
    rcases ht with h | h
    · refine Or.inl fun x hx' => ?_
      rw [(hx x hx').1, (hx x hx').2, h, beq_self_eq_true]
    · refine Or.inr fun x hx' => ?_
      rw [(hx x hx').1, (hx x hx').2, h]
      cases dir (x : ZMod 8) <;> rfl
  have hall := checkAll_eq_true k hk t t.2
  simp only [checkAll, hturn, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hall
  have h4 := (((hall _ (π 0).2 _ (π 1).2).resolve_left (hπinj 0 1 (by decide))) _ (π 2).2)
  have h5 := (h4.resolve_left (by
    simp only [not_or]
    exact ⟨hπinj 2 0 (by decide), hπinj 2 1 (by decide)⟩)) _ (π 3).2
  obtain ⟨S, hS, hcheck⟩ := h5.resolve_left (by
    simp only [not_or]
    exact ⟨⟨hπinj 3 0 (by decide), hπinj 3 1 (by decide)⟩, hπinj 3 2 (by decide)⟩)
  set r := ranks k [(π 0 : ℕ), π 1, π 2, π 3]
  have hr : ∀ p : ZMod 8, ∃ h : r.getD p.val 0 < 4, κ₀ p = e ⟨r.getD p.val 0, h⟩ := fun p => by
    have hval : r.getD p.val 0 = if p.val ∈ marks k then (marks k).idxOf p.val
        else [(π 0 : ℕ), π 1, π 2, π 3].getD ((marks (5 - k)).idxOf p.val) 0 := by
      simp [r, ranks, List.getD_eq_getElem?_getD, p.val_lt]
    by_cases hm : p.val ∈ marks k
    · rw [if_pos hm] at hval
      obtain ⟨h1, h2⟩ := marks_mem k hk _ p.val_lt hm
      refine ⟨hval ▸ h1, ?_⟩
      simp only [e, hval, h2, ZMod.natCast_zmod_val]
    · rw [if_neg hm] at hval
      obtain ⟨h1, h2⟩ := marks_mem (5 - k) hkk _ p.val_lt (marks_not_mem k hk _ p.val_lt hm)
      rw [hv _ h1] at hval
      refine ⟨hval ▸ (π _).2, ?_⟩
      have : (⟨r.getD p.val 0, hval ▸ (π _).2⟩ : Fin 4) = π ⟨_, h1⟩ := Fin.ext hval
      rw [this, hπ]
      simp only [h2, ZMod.natCast_zmod_val]
  refine ⟨fun p => r.getD p.val 0, fun p => (hr p).1, fun p q => ?_, _,
    sameType_of_check (S := ⟨S, hS⟩) hcheck⟩
  obtain ⟨hp, hp'⟩ := hr p
  obtain ⟨hq, hq'⟩ := hr q
  rw [hp', hq', Fin.val_inj, einj.eq_iff, Fin.mk.injEq]

end Mutation

end LinkPoly
