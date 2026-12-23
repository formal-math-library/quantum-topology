import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.StabilisationMotions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Mirror.Symmetric

/-!
# Motions near a small pair are motions of distinct points

The motions of the second Markov move, with and without the small pair, are smooth, their points
stay distinct, and they end at one configuration.

## Main results

* `SeidelSmith.injective_withPoint`, `SeidelSmith.injective_insertPair`: distinct points.
* `SeidelSmith.strictMono_insertPair`, `SeidelSmith.insertPair_rev`: the symmetric points with a
  small pair.
* `SeidelSmith.range_insertPair_withPoint`: the three middle points may be exchanged.
-/

open Set Function SymplecticKhovanov FurtherTheory.SymplecticKhovanov
open scoped ContDiff

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {i : Fin n}

section WithPoint

variable {k : Fin (2 * n)} {w : ℂ}

theorem withPoint_of_eq (h : k.val = i.val) : withPoint i w k = w := by
  rw [withPoint, show k = ⟨i.val, by omega⟩ from Fin.ext h, update_self]

theorem withPoint_of_ne (h : k.val ≠ i.val) : withPoint i w k = symmetricPoints n k :=
  update_of_ne (fun h' => h (congrArg Fin.val h')) ..

theorem contDiff_withPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun s => withPoint i (f s) :=
  contDiff_pi.2 fun k => by
    by_cases hk : k.val = i.val
    · simpa only [withPoint_of_eq hk] using hf
    · simp only [withPoint_of_ne hk]
      exact contDiff_const

theorem range_withPoint (i : Fin n) (w : ℂ) : range (withPoint i w) =
    {w} ∪ (fun k => (symmetricPoints n k : ℂ)) '' {k | k.val ≠ i.val} := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    by_cases hk : k.val = i.val
    · exact Or.inl (withPoint_of_eq hk)
    · exact Or.inr ⟨k, hk, (withPoint_of_ne hk).symm⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨⟨i.val, by omega⟩, withPoint_of_eq rfl⟩
    · exact ⟨k, withPoint_of_ne hk⟩

/-- The symmetric points are not between `-1` and `1`. -/
theorem one_le_sq_symmetricPoints (k : Fin (2 * n)) : 1 ≤ symmetricPoints n k ^ 2 := by
  unfold symmetricPoints
  split_ifs with h
  · have : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast h
    nlinarith
  · have : (n : ℝ) ≤ k.val := by exact_mod_cast not_lt.1 h
    nlinarith

variable (hi : i.val + 1 = n)
include hi

theorem withPoint_neg_one : withPoint i (-1) = fun k => (symmetricPoints n k : ℂ) := by
  refine update_eq_self_iff.2 ?_
  have h : (n : ℝ) = i.val + 1 := by exact_mod_cast hi.symm
  simp only [symmetricPoints, i.2, if_true, h]
  push_cast
  ring

/-- The other points do not meet a point between `-2` and `1`. -/
theorem withPoint_ne {u : ℂ} (hu : u.re ∈ Ioo (-2 : ℝ) 1) (h : w ≠ u) (k : Fin (2 * n)) :
    withPoint i w k ≠ u := by
  by_cases hk : k.val = i.val
  · rwa [withPoint_of_eq hk]
  · rw [withPoint_of_ne hk]
    rintro rfl
    rw [Complex.ofReal_re] at hu
    rcases symmetricPoints_of_ne hi hk with h1 | h1 <;> linarith [hu.1, hu.2]

/-- **A point between `-2` and `1` does not meet the others.** -/
theorem injective_withPoint (hw : w.re ∈ Ioo (-2 : ℝ) 1) : Injective (withPoint i w) := by
  have key : ∀ {k l : Fin (2 * n)}, k.val = i.val → l.val ≠ i.val →
      withPoint i w k ≠ withPoint i w l := fun hk hl h => by
    rw [withPoint_of_eq hk, withPoint_of_ne hl] at h
    rw [h, Complex.ofReal_re] at hw
    rcases symmetricPoints_of_ne hi hl with h1 | h1 <;> linarith [hw.1, hw.2]
  intro k l hkl
  by_cases hk : k.val = i.val <;> by_cases hl : l.val = i.val
  · exact Fin.ext (hk.trans hl.symm)
  · exact (key hk hl hkl).elim
  · exact (key hl hk hkl.symm).elim
  · rw [withPoint_of_ne hk, withPoint_of_ne hl] at hkl
    exact (strictMono_symmetricPoints n).injective (by exact_mod_cast hkl)

end WithPoint

section InsertPair

variable {α : Type*} {z : Fin (2 * n) → α} {p q : α}

/-- The values of a tuple with two more points. -/
theorem insertPair_cases {P : Fin (2 * (n + 1)) → α → Prop}
    (h : ∀ (l : Fin (2 * n)) (k : Fin (2 * (n + 1))),
      (k.val = if l.val < n then l.val else l.val + 2) → P k (z l))
    (hp : ∀ k, k.val = n → P k p) (hq : ∀ k, k.val = n + 1 → P k q) (k) :
    P k (insertPair z p q k) := by
  unfold insertPair
  split_ifs with h1 h2 h3
  · exact h _ _ (by simp [h1])
  · exact hp _ h2
  · exact hq _ h3
  · refine h _ _ ?_
    have h4 : ¬ (k.val - 2 < n) := by omega
    simp only [h4, if_false]
    omega

/-- **A pair that does not meet the other points.** -/
theorem injective_insertPair (hz : Injective z) (hpq : p ≠ q) (hp : ∀ k, z k ≠ p)
    (hq : ∀ k, z k ≠ q) : Injective (insertPair z p q) := by
  intro k l
  refine insertPair_cases (P := fun k x => x = insertPair z p q l → k = l) (fun a k hk => ?_)
    (fun k hk => ?_) (fun k hk => ?_) k
  · refine insertPair_cases (P := fun l x => z a = x → k = l) (fun b l hl h => ?_)
      (fun l hl h => (hp _ h).elim) (fun l hl h => (hq _ h).elim) l
    rw [hz h] at hk
    exact Fin.ext (hk.trans hl.symm)
  · exact insertPair_cases (P := fun l x => p = x → k = l) (fun b l hl h => (hp _ h.symm).elim)
      (fun l hl h => Fin.ext (hk.trans hl.symm)) (fun l hl h => (hpq h).elim) l
  · exact insertPair_cases (P := fun l x => q = x → k = l) (fun b l hl h => (hq _ h.symm).elim)
      (fun l hl h => (hpq h.symm).elim) (fun l hl h => Fin.ext (hk.trans hl.symm)) l

theorem range_insertPair (z : Fin (2 * n) → α) (p q : α) :
    range (insertPair z p q) = {p, q} ∪ range z := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    exact insertPair_cases (P := fun _ x => x ∈ {p, q} ∪ range z) (fun l _ _ => Or.inr ⟨l, rfl⟩)
      (fun _ _ => Or.inl (Or.inl rfl)) (fun _ _ => Or.inl (Or.inr rfl)) k
  · rintro ((rfl | rfl) | ⟨k, rfl⟩)
    · exact ⟨⟨n, by omega⟩, by simp [insertPair]⟩
    · exact ⟨⟨n + 1, by omega⟩, by simp [insertPair]⟩
    · by_cases hk : k.val < n
      · exact ⟨⟨k.val, by omega⟩, by simp [insertPair, hk]⟩
      · refine ⟨⟨k.val + 2, by omega⟩, ?_⟩
        have h1 : ¬ (k.val + 2 < n) := by omega
        have h2 : ¬ (k.val + 2 = n) := by omega
        have h3 : ¬ (k.val + 2 = n + 1) := by omega
        simp [insertPair, h1, h2, h3]

/-- **The three middle points may be exchanged.** -/
theorem range_insertPair_withPoint (i : Fin n) (u v w : ℂ) :
    range (insertPair (withPoint i w) u v) = range (insertPair (withPoint i u) v w) := by
  simp only [range_insertPair, range_withPoint]
  ext x
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

theorem contDiff_insertPair {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {z : X → Fin (2 * n) → ℂ} {p q : X → ℂ} (hz : ContDiff ℝ ∞ z) (hp : ContDiff ℝ ∞ p)
    (hq : ContDiff ℝ ∞ q) : ContDiff ℝ ∞ fun s => insertPair (z s) (p s) (q s) := by
  refine contDiff_pi.2 fun k => ?_
  unfold insertPair
  split_ifs
  exacts [contDiff_pi.1 hz _, hp, hq, contDiff_pi.1 hz _]

/-- The left points move in a tuple with two more points. -/
theorem putIn_insertPair (z : Fin (2 * n) → ℝ) (p q : ℝ) (w : Fin n → ℂ) :
    putIn (insertPair z p q) w = insertPair (putIn z w) (p : ℂ) q := by
  funext k
  unfold putIn insertPair
  by_cases h1 : k.val < n
  · simp [h1]
  · by_cases h2 : k.val = n
    · simp [h2]
    · by_cases h3 : k.val = n + 1
      · simp [h3]
      · have h4 : ¬ (k.val - 2 < n) := by omega
        simp [h1, h2, h3, h4]

/-- **Distinct points near a small pair.** -/
theorem injective_insertPair_withPoint (hi : i.val + 1 = n) {w p q : ℂ}
    (hw : w.re ∈ Ioo (-2 : ℝ) 1) (hp : p.re ∈ Ioo (-2 : ℝ) 1) (hq : q.re ∈ Ioo (-2 : ℝ) 1)
    (hpq : p ≠ q) (hwp : w ≠ p) (hwq : w ≠ q) : Injective (insertPair (withPoint i w) p q) :=
  injective_insertPair (injective_withPoint hi hw) hpq (withPoint_ne hi hp hwp)
    (withPoint_ne hi hq hwq)

end InsertPair

section Symmetric

/-- The coordinates of the symmetric points with a small pair. -/
theorem insertPair_symmetricPoints_apply (η : ℝ) (k : Fin (2 * (n + 1))) :
    insertPair (symmetricPoints n) (-η) η k = if k.val < n then (k.val : ℝ) - n
      else if k.val = n then -η else if k.val = n + 1 then η else k.val - n - 1 := by
  unfold insertPair symmetricPoints
  by_cases h1 : k.val < n
  · simp [h1]
  · by_cases h2 : k.val = n
    · simp [h2]
    · by_cases h3 : k.val = n + 1
      · simp [h3]
      · have h4 : ¬ (k.val - 2 < n) := by omega
        simp only [h1, h2, h3, h4, dif_neg, if_neg, not_false_eq_true]
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring

theorem strictMono_insertPair {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    StrictMono (insertPair (symmetricPoints n) (-η) η) := by
  obtain ⟨h1, h2⟩ := hη
  intro k l hkl
  rw [Fin.lt_def] at hkl
  simp only [insertPair_symmetricPoints_apply]
  have c : ∀ a b : ℕ, a < b → (a : ℝ) + 1 ≤ b := fun a b h => by exact_mod_cast h
  have ckl := c _ _ hkl
  split_ifs with a1 a2 a3 a4 a5 a6 a7 a8 a9 <;> first
    | omega
    | linarith
    | (have := c _ _ a1; linarith)
    | (have := c (n + 1) l.val (by omega); push_cast at this; linarith)
    | (have := c _ _ a1; have := c (n + 1) l.val (by omega); push_cast at this; linarith)

theorem insertPair_rev (η : ℝ) (k : Fin (2 * (n + 1))) :
    insertPair (symmetricPoints n) (-η) η k.rev = -insertPair (symmetricPoints n) (-η) η k := by
  simp only [insertPair_symmetricPoints_apply, Fin.val_rev]
  have hk := k.2
  rw [Nat.cast_sub (by omega)]
  split_ifs <;> first
    | omega
    | (push_cast; ring)

end Symmetric

section Passage

theorem passage_ne_zero (b : Bool) (s : ℝ) : passage b s ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [passage, Complex.zero_re, Complex.zero_im] at h1 h2
  obtain rfl : s = 2 / 3 := by linarith
  cases b <;> norm_num at h2

theorem contDiff_passage (b : Bool) : ContDiff ℝ ∞ (passage b) := by
  have h : passage b = fun s : ℝ => (-1 + 3 / 2 * s) • (1 : ℂ) +
      ((if b then 1 else -1) * (s * (1 - s))) • Complex.I := funext fun s => by
    apply Complex.ext <;> cases b <;> simp [passage]
  rw [h]
  fun_prop

theorem re_passage_mem {b : Bool} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (passage b s).re ∈ Ioo (-2 : ℝ) 1 := by
  simp only [passage]
  constructor <;> linarith [hs.1, hs.2]

end Passage

end SeidelSmith
