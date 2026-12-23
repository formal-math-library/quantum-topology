/-
The colourings of brick webs are families of heights.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWeb
import Canon.LinkPoly.MOYEvaluation
import Mathlib.Data.Fintype.EquivFin

/-!
# Colourings of brick webs

A colouring of the web of a height `H` by `N` pigments is the same as a family of `N` heights with
sum `H`, each of which changes by `0` or by the sign of the change of `H` across every segment: the
height of a pigment is the potential of the flow of that pigment.

## Main definitions

* `GlFoam.Brick.IsHeightFamily`, `GlFoam.Brick.HeightFamily`: the families.
* `GlFoam.Brick.familyColouring`: the colouring of a family.
* `GlFoam.Brick.colouringEquiv`: families correspond to colourings.

## Main results

* `GlFoam.Brick.exists_jump_eq`: a balanced flow on the grid is the jump of a height.
* `GlFoam.Brick.jump_injective`: a height is determined by its jumps.
-/

namespace GlFoam

namespace Brick

/-- The height zero has no jumps. -/
@[simp]
theorem jump_zero (s : Segment) : jump 0 s = 0 := by simp [jump]

/-- Jumps are additive. -/
@[simp]
theorem jump_add (g h : ℤ × ℤ →₀ ℤ) (s : Segment) : jump (g + h) s = jump g s + jump h s := by
  simp [jump]; ring

/-- Jumps of a difference are differences. -/
@[simp]
theorem jump_sub (g h : ℤ × ℤ →₀ ℤ) (s : Segment) : jump (g - h) s = jump g s - jump h s := by
  simp [jump]; ring

/-- Jumps of a sum are sums. -/
@[simp]
theorem jump_sum {ι : Type*} (S : Finset ι) (h : ι → ℤ × ℤ →₀ ℤ) (s : Segment) :
    jump (∑ a ∈ S, h a) s = ∑ a ∈ S, jump (h a) s := by
  simp [jump, Finset.sum_sub_distrib]

/-- A height is determined by its jumps. -/
theorem jump_injective {g h : ℤ × ℤ →₀ ℤ} (e : ∀ s, jump g s = jump h s) : g = h := by
  rw [← sub_eq_zero]
  ext ⟨i, j⟩
  set d := g - h
  have hd : ∀ j : ℤ, d (i, j) = d (i, j - 1) := fun j => by
    have : jump d ((i, j), 0) = 0 := by rw [jump_sub, e, sub_self]
    simp only [jump, leftBrick, rightBrick] at this
    linarith
  have hdn : ∀ n : ℕ, d (i, j - n) = d (i, j) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, hd (j - n)]
      push_cast
      rw [show j - ((n : ℤ) + 1) = j - n - 1 by ring]
  by_contra hne
  refine Set.infinite_univ (α := ℕ) (Set.Finite.subset
    (d.support.finite_toSet.preimage (f := fun n : ℕ => (i, j - (n : ℤ)))
      (fun a _ b _ hab => by simpa using hab)) fun n _ => ?_)
  simp [hdn n]
  exact hne

/-- The balance of a flow at the corner at the bottom left of a brick. -/
theorem sum_at_bottom (ψ : Segment → ℤ) (i j : ℤ) :
    ∑ s ∈ segmentsAt (i, i + 2 * j - 1), ψ s * ((if finish s = (i, i + 2 * j - 1) then 1 else 0) -
        if start s = (i, i + 2 * j - 1) then 1 else 0) =
      ψ ((i, j - 1), 2) - ψ ((i, j), 0) - ψ ((i, j), 1) := by
  have h : ¬ 2 ∣ i + 2 * j - 1 - i := by omega
  have h' : (i + 2 * j - 1 - i + 1) / 2 = j := by omega
  simp only [segmentsAt, h, if_false, h', Finset.sum_insert, Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false, or_false,
    not_false_iff]
  simp [start, finish]
  grind

/-- The balance of a flow at the middle of the left side of a brick. -/
theorem sum_at_middle (ψ : Segment → ℤ) (i j : ℤ) :
    ∑ s ∈ segmentsAt (i, i + 2 * j), ψ s * ((if finish s = (i, i + 2 * j) then 1 else 0) -
        if start s = (i, i + 2 * j) then 1 else 0) =
      ψ ((i, j), 1) + ψ ((i - 1, j + 1), 0) - ψ ((i, j), 2) := by
  have h : 2 ∣ i + 2 * j - i := ⟨j, by ring⟩
  have h' : (i + 2 * j - i) / 2 = j := by omega
  simp only [segmentsAt, h, if_true, h', Finset.sum_insert, Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false, or_false,
    not_false_iff]
  simp [start, finish]
  grind

/-- A flow of finite support that balances at every grid point is the jump of a height. -/
theorem exists_jump_eq (ψ : Segment → ℤ) (S : Finset Segment) (hS : ∀ s, ψ s ≠ 0 → s ∈ S)
    (hbal : ∀ c, ∑ s ∈ segmentsAt c,
      ψ s * ((if finish s = c then 1 else 0) - if start s = c then 1 else 0) = 0) :
    ∃ h : ℤ × ℤ →₀ ℤ, ∀ s, jump h s = ψ s := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ s ∈ S, |s.1.1| ≤ n ∧ |s.1.2| ≤ n :=
    ⟨S.sup fun s => s.1.1.natAbs + s.1.2.natAbs, fun s hs => by
      have := Finset.le_sup (f := fun s : Segment => s.1.1.natAbs + s.1.2.natAbs) hs
      simp only [Int.abs_eq_natAbs]
      omega⟩
  have hzero : ∀ i j : ℤ, ∀ k, ((n : ℤ) < |i| ∨ (n : ℤ) < |j|) → ψ ((i, j), k) = 0 :=
    fun i j k h => by
      by_contra hc
      have := hn _ (hS _ hc)
      simp only at this
      omega
  set f : ℤ × ℤ → ℤ := fun p => ∑ t ∈ Finset.Icc (-(n : ℤ)) p.2, ψ ((p.1, t), 0) with hf
  have hlow : ∀ i j : ℤ, j < -(n : ℤ) → f (i, j) = 0 := fun i j h => by
    simp [hf, Finset.Icc_eq_empty_of_lt h]
  have h0 : ∀ i j : ℤ, f (i, j) - f (i, j - 1) = ψ ((i, j), 0) := fun i j => by
    by_cases hj : -(n : ℤ) ≤ j
    · have : Finset.Icc (-(n : ℤ)) j = insert j (Finset.Icc (-(n : ℤ)) (j - 1)) := by
        ext t; simp; omega
      simp only [hf, this, Finset.sum_insert (show j ∉ Finset.Icc (-(n : ℤ)) (j - 1) by simp)]
      ring
    · rw [hlow i j (by omega), hlow i (j - 1) (by omega), hzero i j 0 (Or.inr ?_), sub_zero]
      exact lt_of_lt_of_le (by omega) (neg_le_abs j)
  set D : ℤ → ℤ → ℤ := fun i j => ψ ((i, j), 1) - f (i - 1, j) + f (i, j) with hD
  have hD' : ∀ i j : ℤ, ψ ((i, j), 2) - f (i - 1, j + 1) + f (i, j) = D i j := fun i j => by
    have h := hbal (i, i + 2 * j)
    rw [sum_at_middle] at h
    have := h0 (i - 1) (j + 1)
    rw [add_sub_cancel_right] at this
    simp only [hD]
    linarith
  have hstep : ∀ i j : ℤ, D i (j - 1) = D i j := fun i j => by
    rw [← hD' i (j - 1), sub_add_cancel]
    have h := hbal (i, i + 2 * j - 1)
    rw [sum_at_bottom] at h
    have := h0 i j
    simp only [hD]
    linarith
  have hD0 : ∀ i j : ℤ, D i j = 0 := fun i j => by
    have hk : ∀ k : ℕ, D i (j - k) = D i j := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [← ih, ← hstep i (j - k)]
        push_cast
        rw [show j - ((k : ℤ) + 1) = j - k - 1 by ring]
    obtain ⟨k, hk'⟩ : ∃ k : ℕ, j - k < -(n : ℤ) := ⟨(j + n + 1).natAbs, by omega⟩
    rw [← hk k]
    have hk'' : (n : ℤ) < |j - k| := lt_of_lt_of_le (by omega) (neg_le_abs _)
    simp only [hD, hlow _ _ hk', hzero i _ 1 (Or.inr hk'')]
    ring
  have hleft : ∀ i j : ℤ, (n : ℤ) < |i| → f (i, j) = 0 := fun i j h =>
    Finset.sum_eq_zero fun t _ => hzero i t 0 (Or.inl h)
  have hhigh : ∀ j : ℤ, (n : ℤ) < j → ∀ i, f (i, j) = 0 := fun j hj i => by
    by_cases hi : i < -(n : ℤ)
    · exact hleft i j (lt_of_lt_of_le (by omega) (neg_le_abs i))
    · have hk : ∀ k : ℕ, f (-(n : ℤ) - 1 + k, j) = 0 := fun k => by
        induction k with
        | zero => exact hleft _ j (lt_of_lt_of_le (by omega) (neg_le_abs _))
        | succ k ih =>
          have := hD0 (-(n : ℤ) - 1 + (k + 1 : ℕ)) j
          simp only [hD, hzero _ j 1 (Or.inr (lt_of_lt_of_le hj (le_abs_self j)))] at this
          push_cast at this ⊢
          rw [show -(n : ℤ) - 1 + (k + 1) - 1 = -(n : ℤ) - 1 + k by ring, ih] at this
          linarith
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = -(n : ℤ) - 1 + k := ⟨(i + n + 1).natAbs, by omega⟩
      exact hk k
  refine ⟨Finsupp.onFinset (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n) f
    fun p hp => ?_, fun s => ?_⟩
  · obtain ⟨i, j⟩ := p
    simp only [Finset.mem_product, Finset.mem_Icc]
    by_contra hc
    rcases lt_or_ge (n : ℤ) |i| with h | h
    · exact hp (hleft i j h)
    · rw [abs_le] at h
      rcases lt_or_ge j (-(n : ℤ)) with h' | h'
      · exact hp (hlow i j h')
      · exact hp (hhigh j (by omega) i)
  · obtain ⟨⟨i, j⟩, k⟩ := s
    match k with
    | 0 =>
      simp only [jump, leftBrick, rightBrick, Finsupp.onFinset_apply]
      exact h0 i j
    | 1 =>
      have := hD0 i j
      simp only [hD] at this
      simp only [jump, leftBrick, rightBrick, Finsupp.onFinset_apply]
      linarith
    | 2 =>
      have := hD' i j
      rw [hD0] at this
      simp only [jump, leftBrick, rightBrick, Finsupp.onFinset_apply]
      linarith

/-- A family of heights with sum `H`, each changing by `0` or by the sign of the change of `H`. -/
def IsHeightFamily {N : ℕ} (H : ℤ × ℤ →₀ ℤ) (h : Fin N → ℤ × ℤ →₀ ℤ) : Prop :=
  (∑ a, h a = H) ∧ ∀ a s, jump (h a) s = 0 ∨ jump (h a) s = (jump H s).sign

/-- The families of heights of a height. -/
abbrev HeightFamily (H : ℤ × ℤ →₀ ℤ) (N : ℕ) : Type :=
  {h : Fin N → ℤ × ℤ →₀ ℤ // IsHeightFamily H h}

/-- The colouring of a family: a segment carries the pigments whose height changes across it. -/
noncomputable def familyColouring {N : ℕ} (H : ℤ × ℤ →₀ ℤ) (h : Fin N → ℤ × ℤ →₀ ℤ)
    (e : Fin (segments H).card) : Finset (Fin N) :=
  Finset.univ.filter fun a => jump (h a) (segmentOf H e) ≠ 0

variable {H : ℤ × ℤ →₀ ℤ} {N : ℕ}

/-- Where a pigment changes, it changes as the height does. -/
theorem IsHeightFamily.jump_eq {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) {a : Fin N}
    {s : Segment} (hs : jump (h a) s ≠ 0) :
    jump (h a) s = (jump H s).sign ∧ jump H s ≠ 0 := by
  have h1 := (hh.2 a s).resolve_left hs
  exact ⟨h1, fun h0 => hs (by rw [h1, h0, Int.sign_zero])⟩

/-- Where a pigment changes, it is directed as the web is. -/
theorem IsHeightFamily.source_eq {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) {a : Fin N}
    {s : Segment} (hs : jump (h a) s ≠ 0) :
    source (h a) s = source H s ∧ target (h a) s = target H s ∧ (jump (h a) s).natAbs = 1 := by
  obtain ⟨h1, h2⟩ := hh.jump_eq hs
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · rw [Int.sign_eq_neg_one_of_neg h3] at h1
    simp [source, target, h1, h3.not_gt]
  · rw [Int.sign_eq_one_of_pos h3] at h1
    simp [source, target, h1, h3]

/-- A count over the numbers of segments is a count over the segments. -/
theorem card_filter_segmentOf (P : Segment → Prop) [DecidablePred P] :
    (Finset.univ.filter fun e => P (segmentOf H e)).card = ((segments H).filter P).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact sum_segmentOf H fun s => if P s then 1 else 0

/-- A pigment comes in at a grid point as often as it goes out. -/
theorem IsHeightFamily.card_in_eq_out {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h)
    (a : Fin N) (c : ℤ × ℤ) :
    (Finset.univ.filter fun e => target H (segmentOf H e) = c ∧ a ∈ familyColouring H h e).card =
      (Finset.univ.filter fun e =>
        source H (segmentOf H e) = c ∧ a ∈ familyColouring H h e).card := by
  have key := sum_natAbs_jump (h a) c
  simp only [familyColouring, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [card_filter_segmentOf fun s => target H s = c ∧ jump (h a) s ≠ 0,
    card_filter_segmentOf fun s => source H s = c ∧ jump (h a) s ≠ 0,
    Finset.card_filter, Finset.card_filter]
  have hsub : segments (h a) ⊆ segments H := fun s hs =>
    mem_segments.2 (hh.jump_eq (mem_segments.1 hs)).2
  refine Eq.trans (Eq.trans ?_ key) ?_ <;>
    [rw [← Finset.sum_subset hsub]; rw [← Finset.sum_subset hsub]]
  · refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨h1, h2, h3⟩ := hh.source_eq (mem_segments.1 hs)
    simp [h2, h3, mem_segments.1 hs]
  · intro s _ hs
    simp [not_not.1 (mt mem_segments.2 hs)]
  · refine Finset.sum_congr rfl fun s hs => ?_
    obtain ⟨h1, h2, h3⟩ := hh.source_eq (mem_segments.1 hs)
    simp [h1, h3, mem_segments.1 hs]
  · intro s _ hs
    simp [not_not.1 (mt mem_segments.2 hs)]

/-- Of equally many segments into and out of a grid point there is at most one each way. -/
theorem card_le_one_of_in_eq_out {c : ℤ × ℤ} {A B : Finset (Fin (segments H).card)}
    (hA : ∀ e ∈ A, target H (segmentOf H e) = c) (hB : ∀ e ∈ B, source H (segmentOf H e) = c)
    (hcard : A.card = B.card) : A.card ≤ 1 := by
  have hd : Disjoint A B := Finset.disjoint_left.2 fun e h₁ h₂ => by
    have h := (hB e h₂).trans (hA e h₁).symm
    have := start_ne_finish (segmentOf H e)
    unfold source target at h
    split_ifs at h <;> simp_all
  have hle : ((A ∪ B).image (segmentOf H)).card ≤ (segmentsAt c).card :=
    Finset.card_le_card fun s hs => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hs
      rcases Finset.mem_union.1 he with h | h
      exacts [source_or_target.1 (Or.inr (hA e h)), source_or_target.1 (Or.inl (hB e h))]
  rw [Finset.card_image_of_injective _ (segmentOf_injective H),
    Finset.card_union_of_disjoint hd] at hle
  have : (segmentsAt c).card ≤ 3 := by
    unfold segmentsAt
    split_ifs <;> exact Finset.card_le_three
  omega

/-- The colouring of a family is a colouring of the web. -/
theorem IsHeightFamily.isColouring {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) :
    (web H).IsColouring (familyColouring H h) := by
  have hone : ∀ (a : Fin N) c, (Finset.univ.filter fun e =>
      target H (segmentOf H e) = c ∧ a ∈ familyColouring H h e).card ≤ 1 := fun a c =>
    card_le_one_of_in_eq_out (fun e he => (Finset.mem_filter.1 he).2.1)
      (fun e he => (Finset.mem_filter.1 he).2.1) (hh.card_in_eq_out a c)
  refine ⟨fun e => ?_, fun e e' hne he => ?_, fun e e' hne he => ?_, fun p a => ?_⟩
  · show (familyColouring H h e).card = (jump H (segmentOf H e)).natAbs
    have hs := jump_segmentOf_ne H e
    generalize hse : segmentOf H e = s at hs ⊢
    have hsum : jump H s = ((familyColouring H h e).card : ℤ) * (jump H s).sign := by
      calc jump H s = ∑ a, jump (h a) s := by rw [← jump_sum, hh.1]
        _ = ∑ a, if a ∈ familyColouring H h e then (jump H s).sign else 0 :=
          Finset.sum_congr rfl fun a _ => by
            simp only [familyColouring, Finset.mem_filter, Finset.mem_univ, true_and, hse]
            split_ifs with ha
            exacts [(hh.jump_eq ha).1, not_not.1 ha]
        _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have h' := congrArg Int.natAbs hsum
    rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hs, mul_one, Int.natAbs_natCast] at h'
    exact h'.symm
  · rw [Finset.disjoint_left]
    intro a h1 h2
    exact hne (Finset.card_le_one.1 (hone a _) e
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, point_injective he, h1⟩) e'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, h2⟩))
  · rw [Finset.disjoint_left]
    intro a h1 h2
    have h3 := hone a (source H (segmentOf H e'))
    rw [hh.card_in_eq_out] at h3
    exact hne (Finset.card_le_one.1 h3 e
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, point_injective he, h1⟩) e'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, h2⟩))
  · constructor <;> rintro ⟨e, rfl, ha⟩
    · have hp : 0 < (Finset.univ.filter fun x =>
          target H (segmentOf H x) = target H (segmentOf H e) ∧
            a ∈ familyColouring H h x).card :=
        Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ha⟩⟩
      rw [hh.card_in_eq_out] at hp
      obtain ⟨e', he'⟩ := Finset.card_pos.1 hp
      exact ⟨e', congrArg point (Finset.mem_filter.1 he').2.1, (Finset.mem_filter.1 he').2.2⟩
    · have hp : 0 < (Finset.univ.filter fun x =>
          source H (segmentOf H x) = source H (segmentOf H e) ∧
            a ∈ familyColouring H h x).card :=
        Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ha⟩⟩
      rw [← hh.card_in_eq_out] at hp
      obtain ⟨e', he'⟩ := Finset.card_pos.1 hp
      exact ⟨e', congrArg point (Finset.mem_filter.1 he').2.1, (Finset.mem_filter.1 he').2.2⟩

/-- Families with the same colouring are equal. -/
theorem familyColouring_injective {h h' : HeightFamily H N}
    (e : familyColouring H h.1 = familyColouring H h'.1) : h = h' := by
  refine Subtype.ext (funext fun a => jump_injective fun s => ?_)
  have hiff : jump (h.1 a) s ≠ 0 ↔ jump (h'.1 a) s ≠ 0 := by
    constructor <;> intro hs
    · obtain ⟨x, rfl⟩ := exists_segmentOf_eq (h.2.jump_eq hs).2
      have := congrArg (fun c => a ∈ c x) e
      simp [familyColouring, hs] at this
      exact this
    · obtain ⟨x, rfl⟩ := exists_segmentOf_eq (h'.2.jump_eq hs).2
      have := congrArg (fun c => a ∈ c x) e
      simp [familyColouring, hs] at this
      exact this
  by_cases hs : jump (h.1 a) s = 0
  · rw [hs]
    exact (not_not.1 fun h' => hiff.2 h' hs).symm
  · rw [(h.2.jump_eq hs).1, (h'.2.jump_eq (hiff.1 hs)).1]

/-- Every colouring is that of a family. -/
theorem exists_familyColouring_eq {c : Fin (segments H).card → Finset (Fin N)}
    (hc : (web H).IsColouring c) : ∃ h : HeightFamily H N, familyColouring H h.1 = c := by
  classical
  set ψ : Fin N → Segment → ℤ := fun a s =>
    if ∃ e, segmentOf H e = s ∧ a ∈ c e then (jump H s).sign else 0 with hψ
  have hψe : ∀ a e, ψ a (segmentOf H e) =
      if a ∈ c e then (jump H (segmentOf H e)).sign else 0 := fun a e => by
    simp only [hψ, (segmentOf_injective H).eq_iff, exists_eq_left]
  have hS : ∀ a s, ψ a s ≠ 0 → s ∈ segments H := fun a s hs => by
    refine mem_segments.2 fun h0 => hs ?_
    simp [hψ, h0]
  have hbal : ∀ a x, ∑ s ∈ segmentsAt x,
      ψ a s * ((if finish s = x then 1 else 0) - if start s = x then 1 else 0) = (0 : ℤ) := by
    intro a x
    have h1 : ∑ s ∈ segmentsAt x,
        ψ a s * ((if finish s = x then 1 else 0) - if start s = x then 1 else 0) =
        ∑ s ∈ segments H,
          ψ a s * ((if finish s = x then 1 else 0) - if start s = x then 1 else 0) := by
      refine Finset.sum_congr_of_eq_on_inter (fun s _ hs => ?_) (fun s _ hs => ?_) fun _ _ _ => rfl
      · rw [not_not.1 (mt (hS a s) hs), zero_mul]
      · have := mt mem_segmentsAt.2 hs
        simp only [not_or] at this
        simp [this.1, this.2]
    have h2 : ∀ e, ψ a (segmentOf H e) * ((if finish (segmentOf H e) = x then (1 : ℤ) else 0) -
        if start (segmentOf H e) = x then 1 else 0) =
        (if target H (segmentOf H e) = x ∧ a ∈ c e then 1 else 0) -
          if source H (segmentOf H e) = x ∧ a ∈ c e then 1 else 0 := fun e => by
      rw [hψe]
      by_cases ha : a ∈ c e
      · rcases lt_or_gt_of_ne (jump_segmentOf_ne H e) with h | h
        · simp [ha, source, target, h.not_gt, Int.sign_eq_neg_one_of_neg h]
        · simp [ha, source, target, h, Int.sign_eq_one_of_pos h]
      · simp [ha]
    rw [h1, ← sum_segmentOf H, Finset.sum_congr rfl fun e _ => h2 e, Finset.sum_sub_distrib,
      Finset.sum_boole, Finset.sum_boole, sub_eq_zero, Nat.cast_inj]
    have hin : ∀ e e', (target H (segmentOf H e) = x ∧ a ∈ c e) →
        (target H (segmentOf H e') = x ∧ a ∈ c e') → e = e' := fun e e' he he' => by
      by_contra hne
      exact Finset.disjoint_left.1 (hc.2.1 e e' hne (congrArg point (he.1.trans he'.1.symm)))
        he.2 he'.2
    have hout : ∀ e e', (source H (segmentOf H e) = x ∧ a ∈ c e) →
        (source H (segmentOf H e') = x ∧ a ∈ c e') → e = e' := fun e e' he he' => by
      by_contra hne
      exact Finset.disjoint_left.1 (hc.2.2.1 e e' hne (congrArg point (he.1.trans he'.1.symm)))
        he.2 he'.2
    have hle₁ : (Finset.univ.filter fun e => target H (segmentOf H e) = x ∧ a ∈ c e).card ≤ 1 :=
      Finset.card_le_one.2 fun e he e' he' =>
        hin e e' (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 he').2
    have hle₂ : (Finset.univ.filter fun e => source H (segmentOf H e) = x ∧ a ∈ c e).card ≤ 1 :=
      Finset.card_le_one.2 fun e he e' he' =>
        hout e e' (Finset.mem_filter.1 he).2 (Finset.mem_filter.1 he').2
    have hiff : 0 < (Finset.univ.filter fun e => target H (segmentOf H e) = x ∧ a ∈ c e).card ↔
        0 < (Finset.univ.filter fun e => source H (segmentOf H e) = x ∧ a ∈ c e).card := by
      simp only [Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_univ, true_and,
        ← point_injective.eq_iff (b := x)]
      exact hc.2.2.2 (point x) a
    omega
  choose h hh using fun a => exists_jump_eq (ψ a) (segments H) (hS a) (hbal a)
  refine ⟨⟨h, jump_injective fun s => ?_, fun a s => ?_⟩, funext fun e => ?_⟩
  · rw [jump_sum, Finset.sum_congr rfl fun a _ => hh a s]
    by_cases hs : jump H s = 0
    · simp [hψ, hs]
    · obtain ⟨e, rfl⟩ := exists_segmentOf_eq hs
      rw [Finset.sum_congr rfl fun a _ => hψe a e, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, hc.1 e, nsmul_eq_mul, mul_comm]
      exact Int.sign_mul_natAbs _
  · rw [hh]
    simp only [hψ]
    split_ifs <;> simp
  · ext a
    simp only [familyColouring, Finset.mem_filter, Finset.mem_univ, true_and, hh, hψe]
    simp [jump_segmentOf_ne H e]

/-- Families of heights correspond to colourings. -/
noncomputable def colouringEquiv (H : ℤ × ℤ →₀ ℤ) (N : ℕ) :
    HeightFamily H N ≃ {c : Fin (segments H).card → Finset (Fin N) // (web H).IsColouring c} :=
  Equiv.ofBijective (fun h => ⟨familyColouring H h.1, h.2.isColouring⟩)
    ⟨fun _ _ e => familyColouring_injective (congrArg Subtype.val e), fun c => by
      obtain ⟨h, hh⟩ := exists_familyColouring_eq c.2
      exact ⟨h, Subtype.ext hh⟩⟩

/-- The colouring of a family under the correspondence. -/
@[simp]
theorem colouringEquiv_apply (h : HeightFamily H N) :
    ((colouringEquiv H N) h).1 = familyColouring H h.1 := rfl

/-- There are finitely many families. -/
noncomputable instance (H : ℤ × ℤ →₀ ℤ) (N : ℕ) : Fintype (HeightFamily H N) :=
  haveI : Finite {c : Fin (segments H).card → Finset (Fin N) // (web H).IsColouring c} :=
    Subtype.finite
  haveI := Finite.of_equiv _ (colouringEquiv H N).symm
  Fintype.ofFinite _

/-- A jump larger than the number of pigments leaves no family. -/
theorem natAbs_jump_le (h : HeightFamily H N) (s : Segment) : (jump H s).natAbs ≤ N := by
  by_cases hs : jump H s = 0
  · simp [hs]
  · obtain ⟨e, rfl⟩ := exists_segmentOf_eq hs
    have := h.2.isColouring.1 e
    show (jump H (segmentOf H e)).natAbs ≤ N
    rw [← show (familyColouring H h.1 e).card = (jump H (segmentOf H e)).natAbs from this]
    simpa using Finset.card_le_univ (familyColouring H h.1 e)

end Brick

end GlFoam
