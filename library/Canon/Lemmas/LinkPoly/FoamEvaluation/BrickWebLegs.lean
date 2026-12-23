/-
The strands that leave the hexagon of a brick.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsDigon
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebStep

/-!
# The legs of a brick

At each corner of a brick one segment leads away from it, between the bricks across the two sides
at that corner.  For two pigments it carries exactly one of them when the difference of their
heights changes along the ring of the six neighbours.  In a slide these changes are two for every
pair of which one pigment moves; in a digon they are two, or none if both pigments change across
it.

## Main definitions

* `GlFoam.Brick.hexLeg`: the segment that leads away from a corner.
* `GlFoam.Brick.hexNeighbour`: the brick across a side.
* `GlFoam.Brick.legCount`: the number of changes round a brick.

## Main results

* `GlFoam.Brick.HeightFamily.legCount_slide`: the count in a slide.
* `GlFoam.Brick.HeightFamily.legCount_merged`, `GlFoam.Brick.sum_legCount_merged`: the count in a
  digon, and the degree of the membrane that merges it.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)

variable {H : ℤ × ℤ →₀ ℤ} {N : ℕ}

/-- The bricks across the sides of a brick, anticlockwise from the one below. -/
def hexNeighbour (p : ℤ × ℤ) : Fin 6 → ℤ × ℤ :=
  ![(p.1, p.2 - 1), (p.1 + 1, p.2 - 1), (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 - 1, p.2 + 1),
    (p.1 - 1, p.2)]

/-- The segments that lead away from the corners of a brick. -/
def hexLeg (p : ℤ × ℤ) : Fin 6 → Segment :=
  ![((p.1, p.2 - 1), 2), ((p.1 + 1, p.2 - 1), 1), ((p.1 + 1, p.2), 0), ((p.1 + 1, p.2), 2),
    ((p.1, p.2 + 1), 1), ((p.1 - 1, p.2 + 1), 0)]

/-- The segments at a corner of a brick: the two sides there and the leg. -/
theorem segmentsAt_hexCorner (p : ℤ × ℤ) (k : Fin 6) :
    segmentsAt (hexCorner p k) = {hexSide p (k - 1), hexSide p k, hexLeg p k} := by
  obtain ⟨i, j⟩ := p
  ext ⟨⟨i', j'⟩, l⟩
  rw [mem_segmentsAt]
  fin_cases k <;> fin_cases l <;>
    simp [start, finish, hexCorner, hexSide, hexLeg, Prod.ext_iff] <;> omega

/-- A leg carries a change exactly when the neighbours on its two sides differ. -/
theorem jump_hexLeg_ne_zero (g : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (k : Fin 6) :
    jump g (hexLeg p k) ≠ 0 ↔ g (hexNeighbour p (k - 1)) ≠ g (hexNeighbour p k) := by
  obtain ⟨i, j⟩ := p
  fin_cases k <;>
    simp [jump, leftBrick, rightBrick, hexLeg, hexNeighbour,
      show j - 1 + 1 = j by ring, show i + 1 - 1 = i by ring] <;>
    omega

/-- The number of legs of a brick across which a height changes. -/
def legCount (g : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) : ℕ :=
  (Finset.univ.filter fun k => jump g (hexLeg p k) ≠ 0).card

/-- The count is that of the changes round the ring of neighbours. -/
theorem legCount_eq (g : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) :
    legCount g p = ∑ k, if g (hexNeighbour p (k - 1)) ≠ g (hexNeighbour p k) then 1 else 0 := by
  rw [legCount, Finset.card_filter]
  exact Finset.sum_congr rfl fun k _ => if_congr (jump_hexLeg_ne_zero g p k) rfl rfl

/-- Two values round the ring, the lower one at the bottom and the other at the top, changing once
on each side. -/
theorem legCount_eq_two {g : ℤ × ℤ →₀ ℤ} {i j : ℤ} (hne : g (i, j) ≠ g (i, j + 2))
    (hl : (g (i - 1, j + 1) = g (i, j) ∨ g (i - 1, j + 1) = g (i, j + 2)) ∧
      (g (i - 1, j + 2) = g (i, j) ∨ g (i - 1, j + 2) = g (i, j + 2)) ∧
      (g (i - 1, j + 1) = g (i, j + 2) → g (i - 1, j + 2) = g (i, j + 2)))
    (hr : (g (i + 1, j) = g (i, j) ∨ g (i + 1, j) = g (i, j + 2)) ∧
      (g (i + 1, j + 1) = g (i, j) ∨ g (i + 1, j + 1) = g (i, j + 2)) ∧
      (g (i + 1, j) = g (i, j + 2) → g (i + 1, j + 1) = g (i, j + 2))) :
    legCount g (i, j + 1) = 2 := by
  simp only [legCount_eq, hexNeighbour, Fin.sum_univ_six, show (0 : Fin 6) - 1 = 5 by decide,
    show (1 : Fin 6) - 1 = 0 by decide, show (2 : Fin 6) - 1 = 1 by decide,
    show (3 : Fin 6) - 1 = 2 by decide, show (4 : Fin 6) - 1 = 3 by decide,
    show (5 : Fin 6) - 1 = 4 by decide, Matrix.cons_val, show j + 1 - 1 = j by ring,
    show j + 1 + 1 = j + 2 by ring]
  obtain ⟨l₁ | l₁, l₂ | l₂, l₃⟩ := hl <;> obtain ⟨r₁ | r₁, r₂ | r₂, r₃⟩ := hr <;>
    simp_all [eq_comm]

/-- **The legs of a slide**: two, for a pair of pigments of which one moves. -/
theorem HeightFamily.legCount_slide {i j : ℤ} (hc : CanSlide H i j) (h : HeightFamily H N)
    {a b : Fin N}
    (hab : ¬ (h.1 a (i, j) = h.1 a (i, j + 1) ↔ h.1 b (i, j) = h.1 b (i, j + 1))) :
    legCount (h.1 a - h.1 b) (i, j + 1) = 2 := by
  have htop : ∀ a, h.1 a (i, j + 2) = h.1 a (i, j + 1) := fun a => by
    have := h.2.jump_eq_zero a (s := ((i, j + 2), 0)) (by
      simp [jump, leftBrick, rightBrick, hc.top, show j + 2 - 1 = j + 1 by ring])
    simp only [jump, leftBrick, rightBrick, show j + 2 - 1 = j + 1 by ring] at this
    linarith
  have h' : IsHeightFamily (slid H i j) fun a => slid (h.1 a) i j := h.2.slide hc
  have nb : ∀ x : ℤ, x.natAbs ≤ 1 → -1 ≤ x ∧ x ≤ 1 := fun x hx => by omega
  have hA := fun s => nb _ (h.2.natAbs_jump_sub_le a b s)
  have hB := fun s => nb _ (h'.natAbs_jump_sub_le a b s)
  have hy := h.2.2 a ((i, j + 1), 0)
  have hy' := h.2.2 b ((i, j + 1), 0)
  simp only [jump, leftBrick, rightBrick, show j + 1 - 1 = j by ring] at hy hy'
  have hne : (h.1 a (i, j) - h.1 b (i, j)) - (h.1 a (i, j + 1) - h.1 b (i, j + 1)) = 1 ∨
      (h.1 a (i, j) - h.1 b (i, j)) - (h.1 a (i, j + 1) - h.1 b (i, j + 1)) = -1 := by
    rcases (H (i, j + 1) - H (i, j)).sign_trichotomy with e | e | e <;> rw [e] at hy hy' <;>
      rcases hy with u | u <;> rcases hy' with v | v <;> omega
  clear hy hy'
  have a1 := hA ((i, j), 2)
  have a2 := hA ((i, j + 1), 1)
  have a3 := hA ((i, j + 1), 2)
  have a4 := hB ((i, j + 1), 2)
  have a5 := hA ((i + 1, j), 1)
  have a6 := hA ((i + 1, j), 2)
  have a7 := hA ((i + 1, j + 1), 1)
  have a8 := hB ((i + 1, j + 1), 1)
  simp only [jump, leftBrick, rightBrick, Finsupp.sub_apply, copyValue_apply, Prod.mk.injEq,
    show j + 1 + 1 = j + 2 by ring, add_sub_cancel_right,
    show i - 1 ≠ i by omega, show i + 1 ≠ i by omega, false_and, if_true,
    if_false] at a1 a2 a3 a4 a5 a6 a7 a8
  obtain ⟨hl, hr⟩ := h.slideSides hc a b
  simp only [SlideSide] at hl hr
  refine legCount_eq_two ?_ ?_ ?_ <;> simp only [Finsupp.sub_apply, htop]
  · omega
  · clear hr a5 a6 a7 a8
    exact ⟨by omega, by omega, fun e => by omega⟩
  · clear hl a1 a2 a3 a4
    exact ⟨by omega, by omega, fun e => by omega⟩

/-- **The legs of a digon**: with a pigment that changes across it, none for a second one that
does and two for one that does not. -/
theorem HeightFamily.legCount_merged {i j δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m)
    (h : HeightFamily (merged H i j) N) (a : Fin N) {b : Fin N}
    (hbS : b ∈ changing h.1 (i, j + 1) (i, j)) :
    legCount (h.1 a - h.1 b) (i, j + 1) =
      if a ∈ changing h.1 (i, j + 1) (i, j) then 0 else 2 := by
  have hsum : H (i, j + 2) - H (i, j) = δ * ((m : ℤ) + 1) := by linarith [hc.first, hc.second]
  have hA : ∀ b, h.1 b (i, j + 1) - h.1 b (i, j) = 0 ∨ h.1 b (i, j + 1) - h.1 b (i, j) = δ :=
    fun b => by
      have := h.2.2 b ((i, j + 1), 0)
      simp only [jump, leftBrick, rightBrick, copyValue_apply, show j + 1 - 1 = j by ring,
        Prod.mk.injEq, show j ≠ j + 1 by omega, and_false, if_true, if_false, hsum,
        sign_mul_succ hc.sign] at this
      exact this
  have hlevel : ∀ b, h.1 b (i - 1, j + 2) = h.1 b (i - 1, j + 1) ∧
      h.1 b (i + 1, j + 1) = h.1 b (i + 1, j) := fun b => by
    have h1 := h.2.jump_eq_zero b (s := ((i - 1, j + 2), 0)) (by
      simp [jump, leftBrick, rightBrick, copyValue_apply, hc.left,
        show j + 2 - 1 = j + 1 by ring])
    have h2 := h.2.jump_eq_zero b (s := ((i + 1, j + 1), 0)) (by
      simp [jump, leftBrick, rightBrick, copyValue_apply, hc.right])
    simp only [jump, leftBrick, rightBrick, show j + 2 - 1 = j + 1 by ring,
      add_sub_cancel_right] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hsd := hc.sign
  have ha := hA a
  have hb := hA b
  obtain ⟨⟨⟨la, la'⟩, la₁, la₁'⟩, ⟨ra, ra'⟩, ra₁, ra₁'⟩ := h.merged_bounds hc a
  obtain ⟨⟨⟨lb, lb'⟩, lb₁, lb₁'⟩, ⟨rb, rb'⟩, rb₁, rb₁'⟩ := h.merged_bounds hc b
  rw [mem_changing] at hbS
  simp only [mem_changing]
  split_ifs with hiff
  · simp only [legCount_eq, hexNeighbour, Fin.sum_univ_six, show (0 : Fin 6) - 1 = 5 by decide,
      show (1 : Fin 6) - 1 = 0 by decide, show (2 : Fin 6) - 1 = 1 by decide,
      show (3 : Fin 6) - 1 = 2 by decide, show (4 : Fin 6) - 1 = 3 by decide,
      show (5 : Fin 6) - 1 = 4 by decide, Matrix.cons_val, show j + 1 - 1 = j by ring,
      show j + 1 + 1 = j + 2 by ring, Finsupp.sub_apply, hlevel, h.merged_level]
    split_ifs <;> omega
  · refine legCount_eq_two ?_ ?_ ?_ <;> simp only [Finsupp.sub_apply, hlevel, h.merged_level] <;>
      omega

/-- **The membrane of a digon**: over the pairs that hold `c` and not both, one less half the legs
adds up to `m`. -/
theorem sum_legCount_merged {i j δ : ℤ} {m : ℕ} (hc : CanMerge H i j δ m)
    (h : HeightFamily (merged H i j) N) {c : Fin N}
    (hcS : c ∈ changing h.1 (i, j + 1) (i, j)) :
    ∑ a ∈ Finset.univ.erase c, (1 - (legCount (h.1 a - h.1 c) (i, j + 1) / 2 : ℕ) : ℤ) = m := by
  have h1 : ∀ a, (1 - (legCount (h.1 a - h.1 c) (i, j + 1) / 2 : ℕ) : ℤ) =
      if a ∈ changing h.1 (i, j + 1) (i, j) then 1 else 0 := fun a => by
    rw [h.legCount_merged hc a hcS]
    split_ifs <;> rfl
  have h2 : (Finset.univ.erase c).filter (· ∈ changing h.1 (i, j + 1) (i, j)) =
      (changing h.1 (i, j + 1) (i, j)).erase c := by
    ext
    simp
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_boole, h2,
    Finset.card_erase_of_mem hcS, h.2.card_changing hc]
  simp

end Brick

end GlFoam
