/-
The steps into the raised square of a switch and their characteristics on a pair.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepWeights

/-!
# Steps into a raised square

A family of the raised square has two rungs, `c` below and `d` above.  A family of the lowered
square one step below it loses both, and one of the height itself loses `c`, which is then `d`.

## Main definitions

* `FloerLinks.ClassCyclic.IsRungs`.

## Main results

* `FloerLinks.ClassCyclic.IsRungs.mem_moved`, `FloerLinks.ClassCyclic.eq_of_flat_step`.
* `FloerLinks.ClassCyclic.IsRungs.stepEuler_two`,
  `FloerLinks.ClassCyclic.IsRungs.stepEuler_one`: characteristics.
-/

open GlFoam GlFoam.Brick

noncomputable section

namespace FloerLinks.ClassCyclic

variable {N : ℕ} {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- The pigment `c` is the rung below `p` and `d` the one above. -/
def IsRungs (p : ℤ × ℤ) (g : Fin N → ℤ × ℤ →₀ ℤ) (c d : Fin N) : Prop :=
  ∀ x, g x p = g x (below p) + (if x = c then 1 else 0) ∧
    g x p = g x (above p) + if x = d then 1 else 0

/-- A family of the raised square has rungs, which are on the left strand and not on the right. -/
theorem exists_isRungs (hw : IsSwitchWindow N H p)
    (g : HeightFamily (H + Finsupp.single p 1) N) :
    ∃ c d, IsRungs p g.1 c d ∧
      (g.1 c (lowerLeft p) = g.1 c (below p) + 1 ∧ g.1 c (lowerRight p) = g.1 c (below p)) ∧
      g.1 d (lowerLeft p) = g.1 d (above p) + 1 ∧ g.1 d (lowerRight p) = g.1 d (above p) :=
  hw.exists_raised g.2

/-- The rungs are unique. -/
theorem IsRungs.unique {g : Fin N → ℤ × ℤ →₀ ℤ} {c d c' d' : Fin N} (h : IsRungs p g c d)
    (h' : IsRungs p g c' d') : c = c' ∧ d = d' := by
  constructor <;> by_contra hne
  · have h1 := (h c).1
    have h2 := (h' c).1
    rw [if_pos rfl] at h1
    rw [if_neg hne] at h2
    omega
  · have h1 := (h d).2
    have h2 := (h' d).2
    rw [if_pos rfl] at h1
    rw [if_neg hne] at h2
    omega

/-- A step upwards moves as many pigments as units. -/
theorem card_step_moved {H' : ℤ × ℤ →₀ ℤ} {m : ℕ} (e : H' = H + Finsupp.single p (m : ℤ))
    {h : HeightFamily H N} {g : HeightFamily H' N} (hs : IsStep p h.1 g.1) :
    (Finset.univ.filter fun x => g.1 x p ≠ h.1 x p).card = m := by
  subst e
  exact card_moved_raise h g hs

/-- The lowered square is two units below the raised one. -/
theorem raised_eq_lowered_add (p : ℤ × ℤ) :
    H + Finsupp.single p 1 = H + Finsupp.single p (-1) + Finsupp.single p ((2 : ℕ) : ℤ) := by
  rw [add_assoc, ← Finsupp.single_add]
  norm_num

/-- A step from a family of the height lowers the lower rung, and both rungs agree. -/
theorem eq_of_flat_step (hw : IsSwitchWindow N H p) {h : HeightFamily H N}
    {g : HeightFamily (H + Finsupp.single p 1) N} {c d : Fin N} (hg : IsRungs p g.1 c d)
    (hs : IsStep p h.1 g.1) (x : Fin N) :
    h.1 x p = g.1 x (below p) ∧ h.1 x = g.1 x + Finsupp.single p (-if x = c then 1 else 0) := by
  obtain ⟨hb, -⟩ := hw.flat h.2 x
  have hne : below p ≠ p := by simp [below, Prod.ext_iff]
  have hp : h.1 x p = g.1 x (below p) := by rw [(hs x).1 _ hne, hb]
  refine ⟨hp, Finsupp.ext fun q => ?_⟩
  rcases eq_or_ne q p with rfl | hq
  · rw [Finsupp.add_apply, Finsupp.single_eq_same, hp, (hg x).1]
    ring
  · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hq, add_zero, (hs x).1 q hq]

/-- Both rungs move in a step from a family of the lowered square. -/
theorem IsRungs.mem_moved (hw : IsSwitchWindow N H p)
    {h : HeightFamily (H + Finsupp.single p (-1)) N}
    {g : HeightFamily (H + Finsupp.single p 1) N} {c d : Fin N} (hg : IsRungs p g.1 c d)
    (hs : IsStep p h.1 g.1) : g.1 c p = h.1 c p + 1 ∧ g.1 d p = h.1 d p + 1 := by
  have hc := (hg c).1
  have hd := (hg d).2
  rw [if_pos rfl] at hc hd
  have h1 := hs c
  have h2 := hs d
  obtain ⟨he₁, he₂, -⟩ := hw
  obtain ⟨i, j⟩ := p
  have k₁ := (isHeightFamily_iff.1 h.2).2 c ((i, j), 0)
  have k₂ := (isHeightFamily_iff.1 h.2).2 d ((i, j + 1), 0)
  have o₁ := h1.1 (i, j - 1) (by simp)
  have o₂ := h2.1 (i, j + 1) (by simp)
  simp only [jump, leftBrick, rightBrick, below, above, Finsupp.add_apply, Finsupp.single_apply,
    Prod.mk.injEq, true_and, add_sub_cancel_right] at *
  simp at k₁ k₂
  constructor <;> omega

/-- Both rungs move in a step from a family of the lowered square, seen from that family when they
differ. -/
theorem IsRungs.mem_moved_of_step (hw : IsSwitchWindow N H p)
    {g g' : HeightFamily (H + Finsupp.single p 1) N} {h : HeightFamily (H + Finsupp.single p (-1)) N}
    {c d : Fin N} (hg : IsRungs p g.1 c d) (hcd : c ≠ d) (hs : IsStep p h.1 g.1)
    (hs' : IsStep p h.1 g'.1) : g'.1 c p = h.1 c p + 1 ∧ g'.1 d p = h.1 d p + 1 := by
  have hc := (hg c).2
  have hd := (hg d).1
  rw [if_neg hcd] at hc
  rw [if_neg hcd.symm] at hd
  obtain ⟨hm₁, hm₂⟩ := hg.mem_moved hw hs
  obtain ⟨he₁, he₂, -⟩ := hw
  obtain ⟨i, j⟩ := p
  have k₁ := (isHeightFamily_iff.1 g'.2).2 c ((i, j + 1), 0)
  have k₂ := (isHeightFamily_iff.1 g'.2).2 d ((i, j), 0)
  have o₁ := (hs' c).1 (i, j + 1) (by simp)
  have o₂ := (hs' d).1 (i, j - 1) (by simp)
  have o₃ := (hs c).1 (i, j + 1) (by simp)
  have o₄ := (hs d).1 (i, j - 1) (by simp)
  have s₁ := (hs' c).2
  have s₂ := (hs' d).2
  simp only [jump, leftBrick, rightBrick, below, above, Finsupp.add_apply, Finsupp.single_apply,
    Prod.mk.injEq, true_and, add_sub_cancel_right] at *
  simp at k₁ k₂
  constructor <;> omega

/-- The characteristic of two pigments in a step is symmetric. -/
theorem stepEuler_symm (p : ℤ × ℤ) (h g : Fin N → ℤ × ℤ →₀ ℤ) (x y : Fin N) :
    stepEuler p h g x y = stepEuler p h g y x := by
  simp only [stepEuler, legCount_sub_comm (h x) (h y), iff_comm (a := g x p = h x p)]

/-- In a step of two units that moves a rung and no other pigment of the pair, the pair has
characteristic zero. -/
theorem IsRungs.stepEuler_two (hw : IsSwitchWindow N H p)
    {g : HeightFamily (H + Finsupp.single p 1) N} {c d : Fin N} (hg : IsRungs p g.1 c d)
    (hcd : c ≠ d) {h : Fin N → ℤ × ℤ →₀ ℤ} (hs : IsStep p h g.1) {x y : Fin N}
    (hx : x = c ∨ x = d) (hy : y ≠ c ∧ y ≠ d) (hxm : g.1 x p ≠ h x p) (hym : g.1 y p = h y p) :
    stepEuler p h g.1 x y = 0 := by
  obtain ⟨c', d', hg', hc, hd⟩ := exists_isRungs hw g
  obtain ⟨rfl, rfl⟩ := hg.unique hg'
  obtain ⟨⟨hu, hv⟩, ⟨a₁, a₂⟩, ⟨a₃, a₄⟩, ⟨a₅, a₆⟩, a₇, a₈⟩ := hw.around g.2 x
  obtain ⟨⟨hu', hv'⟩, ⟨b₁, b₂⟩, ⟨b₃, b₄⟩, ⟨b₅, b₆⟩, b₇, b₈⟩ := hw.around g.2 y
  obtain ⟨hx₁, hx₂⟩ := hg x
  obtain ⟨hy₁, hy₂⟩ := hg y
  rw [if_neg hy.1] at hy₁
  rw [if_neg hy.2] at hy₂
  rw [stepEuler, if_neg (by simp [hxm, hym]),
    legCount_congr (g' := g.1 x - g.1 y) fun q hq => by simp [(hs x).1 q hq, (hs y).1 q hq]]
  obtain ⟨i, j⟩ := p
  simp only [below, above, lowerLeft, upperLeft, lowerRight, upperRight] at *
  simp only [legCount_eq, hexNeighbour, Fin.sum_univ_six, show (0 : Fin 6) - 1 = 5 by decide,
    show (1 : Fin 6) - 1 = 0 by decide, show (2 : Fin 6) - 1 = 1 by decide,
    show (3 : Fin 6) - 1 = 2 by decide, show (4 : Fin 6) - 1 = 3 by decide,
    show (5 : Fin 6) - 1 = 4 by decide, Matrix.cons_val, Finsupp.sub_apply]
  rcases hx with rfl | rfl
  · rw [if_pos rfl] at hx₁
    rw [if_neg hcd] at hx₂
    push_cast
    omega
  · rw [if_neg hcd.symm] at hx₁
    rw [if_pos rfl] at hx₂
    push_cast
    omega

/-- In a step of one unit the rung and another pigment have the characteristic of its strands. -/
theorem IsRungs.stepEuler_one (hw : IsSwitchWindow N H p)
    {g : HeightFamily (H + Finsupp.single p 1) N} {c : Fin N} (hg : IsRungs p g.1 c c)
    {h : HeightFamily H N} (hs : IsStep p h.1 g.1) {y : Fin N} (hy : y ≠ c) :
    stepEuler p h.1 g.1 c y = (g.1 y (lowerLeft p) - g.1 y (below p)) -
      (g.1 y (below p) - g.1 y (lowerRight p)) := by
  obtain ⟨c', d', hg', hc, hd⟩ := exists_isRungs hw g
  obtain ⟨rfl, rfl⟩ := hg.unique hg'
  obtain ⟨⟨hu, hv⟩, ⟨a₁, a₂⟩, ⟨a₃, a₄⟩, ⟨a₅, a₆⟩, a₇, a₈⟩ := hw.around g.2 c
  obtain ⟨⟨hu', hv'⟩, ⟨b₁, b₂⟩, ⟨b₃, b₄⟩, ⟨b₅, b₆⟩, b₇, b₈⟩ := hw.around g.2 y
  obtain ⟨hx₁, hx₂⟩ := hg c
  obtain ⟨hy₁, hy₂⟩ := hg y
  rw [if_neg hy] at hy₁ hy₂
  rw [if_pos rfl] at hx₁ hx₂
  have e₁ := (eq_of_flat_step hw hg hs c).1
  have e₂ := (eq_of_flat_step hw hg hs y).1
  rw [stepEuler, if_neg (by intro hh; have := hh.2 (by omega); omega),
    legCount_congr (g' := g.1 c - g.1 y) fun q hq => by simp [(hs c).1 q hq, (hs y).1 q hq]]
  obtain ⟨i, j⟩ := p
  simp only [below, above, lowerLeft, upperLeft, lowerRight, upperRight] at *
  simp only [legCount_eq, hexNeighbour, Fin.sum_univ_six, show (0 : Fin 6) - 1 = 5 by decide,
    show (1 : Fin 6) - 1 = 0 by decide, show (2 : Fin 6) - 1 = 1 by decide,
    show (3 : Fin 6) - 1 = 2 by decide, show (4 : Fin 6) - 1 = 3 by decide,
    show (5 : Fin 6) - 1 = 4 by decide, Matrix.cons_val, Finsupp.sub_apply]
  push_cast
  omega

end FloerLinks.ClassCyclic
