/-
Brick webs depend on their heights only modulo the number of pigments.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSlide
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebDegree

/-!
# Heights modulo the number of pigments

A brick that is not above any of its neighbours can be lifted by `N`: every height of a family
goes up by one there, which is a bijection of families of the same degree.  Two heights with jumps
of at most `N` that are congruent modulo `N` are connected by such steps, so that a property that
the steps preserve is the same for both.

## Main definitions

* `GlFoam.Brick.IsBounded`, `GlFoam.Brick.IsLow`: heights with jumps of at most `N`, and bricks
  that are not above a neighbour.
* `GlFoam.Brick.liftEquiv`: the bijection of families of a step.

## Main results

* `GlFoam.Brick.iff_of_modEq`: a property preserved by the steps depends only on residues.
* `GlFoam.Brick.moyEvaluation_web_lift`: a step keeps the evaluation of the web.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)

variable {H H' : ℤ × ℤ →₀ ℤ} {N : ℕ} {p : ℤ × ℤ}

/-- No jump of a height exceeds `N`. -/
def IsBounded (N : ℕ) (H : ℤ × ℤ →₀ ℤ) : Prop := ∀ s, (jump H s).natAbs ≤ N

/-- A brick is not above any of its neighbours. -/
def IsLow (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) : Prop :=
  ∀ s, (rightBrick s = p → 0 ≤ jump H s) ∧ (leftBrick s = p → jump H s ≤ 0)

/-- The two sides of a segment are different bricks. -/
theorem leftBrick_ne_rightBrick (s : Segment) : leftBrick s ≠ rightBrick s := by
  obtain ⟨q, k⟩ := s
  fin_cases k <;> simp [leftBrick, rightBrick, Prod.ext_iff]
  omega

/-- The jump of a change at one brick across a segment at that brick. -/
theorem jump_single_self (m : ℤ) (s : Segment) :
    (leftBrick s = p → jump (single p m) s = m) ∧
      (rightBrick s = p → jump (single p m) s = -m) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : rightBrick s ≠ p := fun e => leftBrick_ne_rightBrick s (h.trans e.symm)
    simp [jump, h, Finsupp.single_eq_of_ne h']
  · have h' : leftBrick s ≠ p := fun e => leftBrick_ne_rightBrick s (e.trans h.symm)
    simp [jump, h, Finsupp.single_eq_of_ne h']

/-- Lifting a low brick by `N` keeps the jumps within `N`. -/
theorem IsBounded.add_single (hb : IsBounded N H) (hp : IsLow H p) :
    IsBounded N (H + single p (N : ℤ)) := fun s => by
  have := hb s
  rw [jump_add]
  by_cases hl : leftBrick s = p
  · have := (hp s).2 hl
    rw [(jump_single_self _ s).1 hl]
    omega
  · by_cases hr : rightBrick s = p
    · have := (hp s).1 hr
      rw [(jump_single_self _ s).2 hr]
      omega
    · rw [jump_single_of_ne hl hr, add_zero]
      exact hb s

/-- At a positive difference of congruent bounded heights of least height, the brick is low. -/
theorem exists_isLow (hb' : IsBounded N H') (hd : ∀ q, (N : ℤ) ∣ H' q - H q)
    (hp : H p < H' p) : ∃ q, H q + N ≤ H' q ∧ IsLow H q := by
  have hstep : ∀ {q}, H q < H' q → H q + N ≤ H' q := fun {q} hq => by
    have := Int.le_of_dvd (sub_pos.2 hq) (hd q)
    exact le_sub_iff_add_le'.1 this
  obtain ⟨q, hq, hmin⟩ :=
    ((H' - H).support.filter fun q => H q < H' q).exists_min_image H
      ⟨p, Finset.mem_filter.2 ⟨by simp; omega, hp⟩⟩
  have hq' := hstep (Finset.mem_filter.1 hq).2
  have key : ∀ r, H' q - N ≤ H' r → H q ≤ H r := fun r hr => by
    by_cases h : H r < H' r
    · exact hmin r (Finset.mem_filter.2 ⟨by simp; omega, h⟩)
    · omega
  refine ⟨q, hq', fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩ <;> subst hs <;>
    have h' := hb' s <;> simp only [jump] at h' ⊢
  · have := key (leftBrick s) (by omega)
    exact sub_nonneg.2 this
  · have := key (rightBrick s) (by omega)
    exact sub_nonpos.2 this

/-- A property that the steps preserve depends only on residues, on heights with jumps of at most
`N`. -/
theorem iff_of_modEq (P : (ℤ × ℤ →₀ ℤ) → Prop)
    (step : ∀ H p, IsBounded N H → IsLow H p → (P H ↔ P (H + single p (N : ℤ))))
    (hb : IsBounded N H) (hb' : IsBounded N H') (hd : ∀ q, (N : ℤ) ∣ H' q - H q) :
    P H ↔ P H' := by
  induction hn : ∑ q ∈ (H' - H).support, ((H' - H) q).natAbs using Nat.strong_induction_on
    generalizing H H' with
  | _ n ih =>
    have up : ∀ {G G' : ℤ × ℤ →₀ ℤ}, IsBounded N G → IsBounded N G' →
        (∀ q, (N : ℤ) ∣ G' q - G q) → (∃ q, G q < G' q) →
        ∑ q ∈ (G' - G).support, ((G' - G) q).natAbs = n → (P G ↔ P G') := by
      rintro G G' hG hG' hdG ⟨q₀, hq₀⟩ hn'
      obtain ⟨q, hq, hlow⟩ := exists_isLow hG' hdG hq₀
      have hN : 0 < (N : ℤ) := by
        rcases Nat.eq_zero_or_pos N with h | h
        · have := hdG q₀
          simp [h] at this
          omega
        · exact_mod_cast h
      have hval : ∀ r, (G + single q (N : ℤ)) r = G r + if r = q then (N : ℤ) else 0 := fun r => by
        simp [Finsupp.single_apply, eq_comm]
      refine (step G q hG hlow).trans (ih _ ?_ (hG.add_single hlow) hG' (fun r => ?_) rfl)
      · rw [← hn']
        refine (Finset.sum_le_sum_of_subset fun r hr => ?_).trans_lt
          (Finset.sum_lt_sum (fun r _ => ?_) ⟨q, by simp; omega, ?_⟩)
        · simp only [Finsupp.mem_support_iff, Finsupp.sub_apply, hval] at hr ⊢
          split_ifs at hr with h <;> [(subst h; omega); simpa using hr]
        · simp only [Finsupp.sub_apply, hval]
          split_ifs with h <;> [(subst h; omega); simp]
        · simp only [Finsupp.sub_apply, hval, if_true]
          omega
      · rw [hval]
        split_ifs
        · rw [← sub_sub]
          exact (hdG r).sub (dvd_refl _)
        · simpa using hdG r
    by_cases h : ∃ q, H q < H' q
    · exact up hb hb' hd h hn
    · simp only [not_exists, not_lt] at h
      by_cases h' : ∃ q, H' q < H q
      · refine (up hb' hb (fun q => ?_) h' ?_).symm
        · have := (hd q).neg_right
          rwa [neg_sub] at this
        · rw [← hn, ← neg_sub H', Finsupp.support_neg]
          simp only [Finsupp.neg_apply, Int.natAbs_neg]
      · simp only [not_exists, not_lt] at h'
        rw [show H = H' from Finsupp.ext fun q => le_antisymm (h' q) (h q)]

/-- The sum of a family across a segment is the jump of its height. -/
theorem IsHeightFamily.sum_jump {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) (s : Segment) :
    ∑ a, jump (h a) s = jump H s := by rw [← jump_sum, hh.1]

/-- At a low brick every pigment of a family can go up by one, with the height going up by `N`. -/
theorem IsHeightFamily.lift {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) (hp : IsLow H p) :
    IsHeightFamily (H + single p (N : ℤ)) fun a => h a + single p 1 := by
  refine hh.add_single (by simp) fun a s hs => ?_
  have hcount := hh.sum_jump s
  have hle := natAbs_jump_le ⟨h, hh⟩ s
  rw [jump_add, jump_add]
  rcases hs with hs | hs
  · have hj := (hp s).2 hs
    rw [(jump_single_self _ s).1 hs, (jump_single_self _ s).1 hs]
    rcases hh.2 a s with ha | ha
    · right
      rw [ha, Int.sign_eq_one_of_pos, zero_add]
      by_contra hc
      have hlt : ∑ b, -1 < ∑ b, jump (h b) s := Finset.sum_lt_sum (fun b _ => by
        rcases hh.2 b s with hb | hb <;> rcases Int.sign_trichotomy (jump H s) with e | e | e <;>
          omega) ⟨a, Finset.mem_univ _, lt_of_lt_of_eq (by norm_num) ha.symm⟩
      simp at hlt
      exact hlt.not_ge (hcount.trans_le (le_neg_iff_add_nonpos_right.2 (not_lt.1 hc)))
    · rcases hj.eq_or_lt with e | e
      · right
        rw [ha, e, Int.sign_zero, zero_add, zero_add, Int.sign_natCast_of_ne_zero]
        exact fun h0 => (h0 ▸ a : Fin 0).elim0
      · left
        rw [ha, Int.sign_eq_neg_one_of_neg e, neg_add_cancel]
  · have hj := (hp s).1 hs
    rw [(jump_single_self _ s).2 hs, (jump_single_self _ s).2 hs]
    rcases hh.2 a s with ha | ha
    · right
      rw [ha, Int.sign_eq_neg_one_of_neg, zero_add]
      by_contra hc
      have hlt : ∑ b, jump (h b) s < ∑ b, 1 := Finset.sum_lt_sum (fun b _ => by
        rcases hh.2 b s with hb | hb <;> rcases Int.sign_trichotomy (jump H s) with e | e | e <;>
          omega) ⟨a, Finset.mem_univ _, ha.trans_lt zero_lt_one⟩
      simp at hlt
      omega
    · rcases hj.eq_or_lt with e | e
      · right
        rw [ha, ← e, Int.sign_zero, zero_add, zero_add, Int.sign_neg,
          Int.sign_natCast_of_ne_zero]
        exact fun h0 => (h0 ▸ a : Fin 0).elim0
      · left
        rw [ha, Int.sign_eq_one_of_pos e, add_neg_cancel]

/-- Lowering every pigment by one at a brick that was lifted by `N` gives a family again. -/
theorem IsHeightFamily.of_lift {h : Fin N → ℤ × ℤ →₀ ℤ}
    (hh : IsHeightFamily (H + single p (N : ℤ)) h) (hp : IsLow H p) (hb : IsBounded N H) :
    IsHeightFamily H fun a => h a + single p (-1) := by
  have := hh.add_single (m := -(N : ℤ)) (p := p) (d := fun _ => -1) (by simp) fun a s hs => ?_
  · simpa using this
  have hcount := hh.sum_jump s
  have hbs := hb s
  rw [show H + single p (N : ℤ) + single p (-(N : ℤ)) = H by simp, jump_add]
  rcases hs with hs | hs
  · have hj := (hp s).2 hs
    rw [jump_add, (jump_single_self _ s).1 hs] at hcount
    have hs' : ∀ b, 0 ≤ jump (h b) s ∧ jump (h b) s ≤ 1 := fun b => by
      have hb' := hh.2 b s
      rw [jump_add, (jump_single_self _ s).1 hs] at hb'
      rcases hb' with e | e <;> rcases Int.sign_trichotomy (jump H s + (N : ℤ)) with f | f | f <;>
        first
        | omega
        | (rw [Int.sign_eq_neg_one_iff_neg] at f; omega)
    rw [(jump_single_self _ s).1 hs]
    rcases eq_or_ne (jump (h a) s) 1 with ha | ha
    · simp [ha]
    · right
      rw [Int.sign_eq_neg_one_of_neg]
      · have := hs' a
        omega
      · have hlt : ∑ b, jump (h b) s < ∑ b, 1 := Finset.sum_lt_sum (fun b _ => (hs' b).2)
          ⟨a, Finset.mem_univ _, by have := hs' a; exact lt_of_le_of_ne this.2 ha⟩
        simp at hlt
        omega
  · have hj := (hp s).1 hs
    rw [jump_add, (jump_single_self _ s).2 hs] at hcount
    have hs' : ∀ b, -1 ≤ jump (h b) s ∧ jump (h b) s ≤ 0 := fun b => by
      have hb' := hh.2 b s
      rw [jump_add, (jump_single_self _ s).2 hs] at hb'
      rcases hb' with e | e <;> rcases Int.sign_trichotomy (jump H s + -(N : ℤ)) with f | f | f <;>
        first
        | omega
        | (rw [Int.sign_eq_one_iff_pos] at f; omega)
    rw [(jump_single_self _ s).2 hs, neg_neg]
    rcases eq_or_ne (jump (h a) s) (-1) with ha | ha
    · simp [ha]
    · right
      rw [Int.sign_eq_one_of_pos]
      · have := hs' a
        omega
      · have hlt : ∑ b, -1 < ∑ b, jump (h b) s := Finset.sum_lt_sum (fun b _ => (hs' b).1)
          ⟨a, Finset.mem_univ _, by have := hs' a; exact lt_of_le_of_ne this.1 ha.symm⟩
        simp at hlt
        omega

/-- The families before and after lifting a low brick by `N`. -/
noncomputable def liftEquiv (hp : IsLow H p) (hb : IsBounded N H) :
    HeightFamily H N ≃ HeightFamily (H + single p (N : ℤ)) N where
  toFun h := ⟨fun a => h.1 a + single p 1, h.2.lift hp⟩
  invFun h := ⟨fun a => h.1 a + single p (-1), h.2.of_lift hp hb⟩
  left_inv h := Subtype.ext (funext fun a => by simp)
  right_inv h := Subtype.ext (funext fun a => by simp)

/-- The differences of pigments, and so the degree, do not change when all of them are lifted. -/
theorem familyDegree_liftEquiv (hp : IsLow H p) (hb : IsBounded N H) (h : HeightFamily H N) :
    familyDegree (liftEquiv hp hb h).1 = familyDegree h.1 := by
  simp [familyDegree, liftEquiv]

/-- Lifting a low brick by `N` keeps the evaluation of the web. -/
theorem moyEvaluation_web_lift (hp : IsLow H p) (hb : IsBounded N H) :
    (web (H + single p (N : ℤ))).moyEvaluation N = (web H).moyEvaluation N := by
  rw [moyEvaluation_web, moyEvaluation_web, ← (liftEquiv hp hb).sum_comp]
  simp only [familyDegree_liftEquiv]

end Brick

end GlFoam
