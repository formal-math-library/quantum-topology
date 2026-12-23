/-
The colourings at a switch window of a brick web.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSlide
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Indicator

/-!
# The switch window

At a brick `p` of a column the height `H` is that of the bricks above and below, and the two bricks
on either side have one height.  So two strands pass `p` upwards, of thicknesses `k` on the left and
`l` on the right.  Raising `p` gives the square in which the left strand first lends one unit to the
right one, lowering `p` the opposite square.

The families of the raised height are those of `H` with a pigment raised that is on the left strand
and not on the right one, and others, for which the heights below and above `p` differ; the latter
are the same as those of the lowered height.

* `GlFoam.Brick.raise`: a family with the brick `p` changed at some pigments.
* `GlFoam.Brick.IsHeightFamily.raise`: when it is a family.
* `GlFoam.Brick.IsSwitchWindow`, `GlFoam.Brick.rightMovers`, `GlFoam.Brick.leftMovers`.
* `GlFoam.Brick.IsSwitchWindow.exists_raised`: the families of the raised height, with
  `GlFoam.Brick.IsSwitchWindow.lower_raised_of_eq` and
  `GlFoam.Brick.IsSwitchWindow.lower_raised_of_ne` for the two kinds and
  `GlFoam.Brick.IsSwitchWindow.eq_of_raised` for their uniqueness.
-/

namespace GlFoam

namespace Brick

/-- A pigment's bound: where it changes it goes with the height, and a height that does not change
leaves all of them unchanged. -/
theorem isHeightFamily_iff {N : ℕ} {H : ℤ × ℤ →₀ ℤ} {h : Fin N → ℤ × ℤ →₀ ℤ} :
    IsHeightFamily H h ↔ (∑ a, h a = H) ∧ ∀ a s,
      (0 ≤ jump H s → 0 ≤ jump (h a) s ∧ jump (h a) s ≤ 1) ∧
        (jump H s ≤ 0 → -1 ≤ jump (h a) s ∧ jump (h a) s ≤ 0) := by
  refine ⟨fun hh => ⟨hh.1, fun a s => ?_⟩, fun hh => ⟨hh.1, fun a s => ?_⟩⟩
  · rcases hh.2 a s with h0 | h0
    · omega
    · rcases lt_trichotomy (jump H s) 0 with h1 | h1 | h1
      · rw [Int.sign_eq_neg_one_of_neg h1] at h0; omega
      · rw [h1, Int.sign_zero] at h0; omega
      · rw [Int.sign_eq_one_of_pos h1] at h0; omega
  · obtain ⟨h₁, h₂⟩ := hh.2 a s
    rcases lt_trichotomy (jump H s) 0 with h0 | h0 | h0
    · rw [Int.sign_eq_neg_one_of_neg h0]; have := h₂ h0.le; omega
    · have := h₁ h0.ge; have := h₂ h0.le; omega
    · rw [Int.sign_eq_one_of_pos h0]; have := h₁ h0.le; omega

/-- The brick below. -/
def below (p : ℤ × ℤ) : ℤ × ℤ := (p.1, p.2 - 1)

/-- The brick above. -/
def above (p : ℤ × ℤ) : ℤ × ℤ := (p.1, p.2 + 1)

/-- The lower brick on the left. -/
def lowerLeft (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - 1, p.2)

/-- The upper brick on the left. -/
def upperLeft (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - 1, p.2 + 1)

/-- The lower brick on the right. -/
def lowerRight (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 1, p.2 - 1)

/-- The upper brick on the right. -/
def upperRight (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 1, p.2)

/-- A family changed at one brick, at each pigment by an amount of its own. -/
noncomputable def raise {N : ℕ} (h : Fin N → ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (δ : Fin N → ℤ) :
    Fin N → ℤ × ℤ →₀ ℤ :=
  fun a => h a + Finsupp.single p (δ a)

/-- At the brick, a changed family is changed by the amount. -/
@[simp]
theorem raise_apply_self {N : ℕ} (h : Fin N → ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) (δ : Fin N → ℤ)
    (a : Fin N) : raise h p δ a p = h a p + δ a := by
  simp [raise]

/-- Away from the brick a changed family is unchanged. -/
theorem raise_apply_of_ne {N : ℕ} (h : Fin N → ℤ × ℤ →₀ ℤ) {p q : ℤ × ℤ} (δ : Fin N → ℤ)
    (a : Fin N) (hq : q ≠ p) : raise h p δ a q = h a q := by
  simp [raise, Finsupp.single_eq_of_ne hq]

/-- A family changed at one brick is a family of the changed height if the sides of that brick
allow it. -/
theorem IsHeightFamily.raise {N : ℕ} {H : ℤ × ℤ →₀ ℤ} {h : Fin N → ℤ × ℤ →₀ ℤ}
    (hh : IsHeightFamily H h) {p : ℤ × ℤ} {δ : Fin N → ℤ} {m : ℤ} (hm : ∑ a, δ a = m)
    (hside : ∀ s, leftBrick s = p ∨ rightBrick s = p →
      (0 ≤ jump (H + Finsupp.single p m) s ∧
        ∀ a, 0 ≤ jump (Brick.raise h p δ a) s ∧ jump (Brick.raise h p δ a) s ≤ 1) ∨
      (jump (H + Finsupp.single p m) s ≤ 0 ∧
        ∀ a, -1 ≤ jump (Brick.raise h p δ a) s ∧ jump (Brick.raise h p δ a) s ≤ 0)) :
    IsHeightFamily (H + Finsupp.single p m) (Brick.raise h p δ) := by
  have hsum : ∑ a, Brick.raise h p δ a = H + Finsupp.single p m := by
    simp only [Brick.raise, Finset.sum_add_distrib, hh.1]
    congr 1
    rw [← hm]
    exact (Finsupp.single_finsetSum _ _ _).symm
  refine isHeightFamily_iff.2 ⟨hsum, fun a s => ?_⟩
  by_cases hs : leftBrick s = p ∨ rightBrick s = p
  · have htot : ∑ x, jump (Brick.raise h p δ x) s = jump (H + Finsupp.single p m) s := by
      rw [← jump_sum, hsum]
    rcases hside s hs with ⟨hJ, hx⟩ | ⟨hJ, hx⟩
    · refine ⟨fun _ => hx a, fun hJ' => ?_⟩
      have := Finset.single_le_sum (fun x _ => (hx x).1) (Finset.mem_univ a)
      rw [htot] at this
      have := hx a
      omega
    · refine ⟨fun hJ' => ?_, fun _ => hx a⟩
      have := Finset.single_le_sum
        (f := fun x => -jump (Brick.raise h p δ x) s) (fun x _ => neg_nonneg.2 (hx x).2)
        (Finset.mem_univ a)
      rw [Finset.sum_neg_distrib, htot] at this
      have := hx a
      omega
  · simp only [not_or] at hs
    simpa [Brick.raise, jump_single_of_ne hs.1 hs.2] using (isHeightFamily_iff.1 hh).2 a s

/-- The window of a switch: at the brick `p` of a column the height is that of the bricks above and
below, each neighbouring column has one height at the two bricks beside `p`, the strand on the left
is upward and not empty and that on the right upward and not full. -/
structure IsSwitchWindow (N : ℕ) (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) : Prop where
  /-- The brick below has the height of `p`. -/
  below_eq : H (below p) = H p
  /-- The brick above has the height of `p`. -/
  above_eq : H (above p) = H p
  /-- The two bricks on the left have one height. -/
  upperLeft_eq : H (upperLeft p) = H (lowerLeft p)
  /-- The two bricks on the right have one height. -/
  upperRight_eq : H (upperRight p) = H (lowerRight p)
  /-- The left strand is upward and not empty. -/
  pos : H p < H (lowerLeft p)
  /-- The right strand is upward. -/
  nonneg : H (lowerRight p) ≤ H p
  /-- The right strand is not full. -/
  lt : H p - H (lowerRight p) < N

/-- The pigments on the left strand and not on the right one. -/
def rightMovers {N : ℕ} (p : ℤ × ℤ) (γ : Fin N → ℤ × ℤ →₀ ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun a => γ a (lowerLeft p) = γ a p + 1 ∧ γ a (lowerRight p) = γ a p

/-- The pigments on the right strand and not on the left one. -/
def leftMovers {N : ℕ} (p : ℤ × ℤ) (γ : Fin N → ℤ × ℤ →₀ ℤ) : Finset (Fin N) :=
  Finset.univ.filter fun a => γ a (lowerLeft p) = γ a p ∧ γ a (lowerRight p) = γ a p - 1

/-- No pigment is of both kinds. -/
theorem disjoint_movers {N : ℕ} (p : ℤ × ℤ) (γ : Fin N → ℤ × ℤ →₀ ℤ) :
    Disjoint (rightMovers p γ) (leftMovers p γ) :=
  Finset.disjoint_filter.2 fun _ _ h h' => by omega

namespace IsSwitchWindow

variable {N : ℕ} {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- What a family of a height changed at most at `p` does around `p`: along a neighbouring column
it is constant, and the four strands leaving the window carry it at most once. -/
theorem around (hw : IsSwitchWindow N H p) {m : ℤ} {h : Fin N → ℤ × ℤ →₀ ℤ}
    (hh : IsHeightFamily (H + Finsupp.single p m) h) (a : Fin N) :
    (h a (upperLeft p) = h a (lowerLeft p) ∧ h a (upperRight p) = h a (lowerRight p)) ∧
      (h a (below p) ≤ h a (lowerLeft p) ∧ h a (lowerLeft p) ≤ h a (below p) + 1) ∧
      (h a (above p) ≤ h a (lowerLeft p) ∧ h a (lowerLeft p) ≤ h a (above p) + 1) ∧
      (h a (lowerRight p) ≤ h a (below p) ∧ h a (below p) ≤ h a (lowerRight p) + 1) ∧
      h a (lowerRight p) ≤ h a (above p) ∧ h a (above p) ≤ h a (lowerRight p) + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hw
  obtain ⟨i, j⟩ := p
  have key := (isHeightFamily_iff.1 hh).2 a
  have k₁ := key ((i - 1, j + 1), 0)
  have k₂ := key ((i + 1, j), 0)
  have k₃ := key ((i, j - 1), 2)
  have k₄ := key ((i, j + 1), 1)
  have k₅ := key ((i + 1, j - 1), 1)
  have k₆ := key ((i + 1, j), 2)
  simp only [jump, leftBrick, rightBrick, below, above, lowerLeft, upperLeft, lowerRight,
    upperRight, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq,
    true_and, and_true, sub_add_cancel, add_sub_cancel_right] at *
  simp [show i ≠ i - 1 by omega, show j ≠ j - 1 by omega] at k₁ k₂ k₃ k₄ k₅ k₆
  have e₁ := le_antisymm (k₁.2 h3.le).2 (k₁.1 h3.ge).1
  have e₂ := le_antisymm (k₂.2 h4.le).2 (k₂.1 h4.ge).1
  obtain ⟨a₃, b₃⟩ := k₃.1 (h1.trans_le h5.le)
  obtain ⟨a₄, b₄⟩ := k₄.1 ((h2.trans_le h5.le).trans h3.ge)
  obtain ⟨a₅, b₅⟩ := k₅.1 (h6.trans h1.ge)
  obtain ⟨a₆, b₆⟩ := k₆.1 ((h4.trans_le h6).trans h2.ge)
  rw [add_comm (1 : ℤ)] at b₃ b₄ b₅ b₆
  rw [e₁] at a₄ b₄
  rw [e₂] at a₆ b₆
  exact ⟨⟨e₁, e₂⟩, ⟨a₃, b₃⟩, ⟨a₄, b₄⟩, ⟨a₅, b₅⟩, a₆, b₆⟩

/-- A family of the height itself is constant along each column of the window. -/
theorem flat (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ} (hγ : IsHeightFamily H γ)
    (a : Fin N) : γ a (below p) = γ a p ∧ γ a (above p) = γ a p := by
  obtain ⟨h1, h2, -⟩ := hw
  obtain ⟨i, j⟩ := p
  have k₁ := (isHeightFamily_iff.1 hγ).2 a ((i, j), 0)
  have k₂ := (isHeightFamily_iff.1 hγ).2 a ((i, j + 1), 0)
  simp only [jump, leftBrick, rightBrick, below, above, lowerRight,
    add_sub_cancel_right] at *
  omega

/-- The two kinds of movers differ in number as the two strands do in thickness. -/
theorem card_movers (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ}
    (hγ : IsHeightFamily H γ) :
    ((rightMovers p γ).card : ℤ) - (leftMovers p γ).card =
      (H (lowerLeft p) - H p) - (H p - H (lowerRight p)) := by
  have hsum : ∀ q, ∑ a, γ a q = H q := fun q => by rw [← hγ.1, Finsupp.finsetSum_apply]
  simp only [rightMovers, leftMovers, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, ← hsum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h' : IsHeightFamily (H + Finsupp.single p 0) γ := by simpa using hγ
  obtain ⟨-, ⟨ha, hb⟩, -, ⟨hc, hd⟩, -⟩ := hw.around h' a
  obtain ⟨he, -⟩ := hw.flat hγ a
  split_ifs <;> omega

/-- A left mover is on the right strand, which is then not empty. -/
theorem lt_of_leftMover (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ}
    (hγ : IsHeightFamily H γ) {q : Fin N} (hq : q ∈ leftMovers p γ) : H (lowerRight p) < H p := by
  have hsum : ∀ r, ∑ x, γ x r = H r := fun r => by rw [← hγ.1, Finsupp.finsetSum_apply]
  have := Finset.single_le_sum (f := fun x => γ x p - γ x (lowerRight p))
    (fun x _ => by
      obtain ⟨-, -, -, ⟨h3, h4⟩, -⟩ := hw.around (m := 0) (by simpa using hγ) x
      obtain ⟨h5, -⟩ := hw.flat hγ x
      omega) (Finset.mem_univ q)
  rw [Finset.sum_sub_distrib, hsum, hsum] at this
  have := (Finset.mem_filter.1 hq).2
  omega

/-- Families of the raised height: one pigment `c` is raised at the bottom of `p` and one pigment
`d` is lowered at the top; below, `c` is a right mover, and above, `d` is. -/
theorem exists_raised (hw : IsSwitchWindow N H p) {h : Fin N → ℤ × ℤ →₀ ℤ}
    (hh : IsHeightFamily (H + Finsupp.single p 1) h) :
    ∃ c d, (∀ a, h a p = h a (below p) + (if a = c then 1 else 0) ∧
        h a p = h a (above p) + if a = d then 1 else 0) ∧
      (h c (lowerLeft p) = h c (below p) + 1 ∧ h c (lowerRight p) = h c (below p)) ∧
      (h d (lowerLeft p) = h d (above p) + 1 ∧ h d (lowerRight p) = h d (above p)) := by
  classical
  have hsum : ∀ q, ∑ a, h a q = H q + Finsupp.single p (1 : ℤ) q := fun q => by
    rw [← Finsupp.finsetSum_apply, hh.1, Finsupp.add_apply]
  have hb : ∀ a, (h a p - h a (below p) = 0 ∨ h a p - h a (below p) = 1) ∧
      (h a p - h a (above p) = 0 ∨ h a p - h a (above p) = 1) ∧
      (h a p ≤ h a (lowerLeft p) ∧ h a (lowerRight p) ≤ h a p) ∧
      h a (lowerLeft p) ≤ h a p + 1 ∧ h a p ≤ h a (lowerRight p) + 1 := fun a => by
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := id hw
    obtain ⟨i, j⟩ := p
    have key := (isHeightFamily_iff.1 hh).2 a
    have k₁ := key ((i, j), 0)
    have k₂ := key ((i, j + 1), 0)
    have k₃ := key ((i, j), 1)
    have k₄ := key ((i + 1, j - 1), 2)
    simp only [jump, leftBrick, rightBrick, below, above, lowerLeft, upperLeft, lowerRight,
      upperRight, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq,
      true_and, and_true, sub_add_cancel, add_sub_cancel_right] at *
    simp [show i ≠ i - 1 by omega, show j ≠ j - 1 by omega] at k₁ k₂ k₃ k₄
    have b₁ := k₁.1 (h1.le.trans (Int.le_add_one le_rfl))
    have b₂ := k₂.2 (h2.le.trans (Int.le_add_one le_rfl))
    have b₃ := k₃.1 h5
    have b₄ := k₄.1 (h6.trans (Int.le_add_one le_rfl))
    clear k₁ k₂ k₃ k₄ h1 h2 h3 h4 h5 h6
    omega
  have one : ∀ q, q ≠ p → H q = H p → (∀ a, h a p - h a q = 0 ∨ h a p - h a q = 1) →
      ∃ c, ∀ a, h a p = h a q + if a = c then 1 else 0 := fun q hq hHq hq' => by
    have htot : ∑ a, (h a p - h a q) = 1 := by
      rw [Finset.sum_sub_distrib, hsum, hsum, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hq, hHq]
      ring
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (htot.trans_ne one_ne_zero)
    refine ⟨c, fun a => ?_⟩
    split_ifs with ha
    · subst ha; have := hq' a; omega
    · have hnn : ∀ x, 0 ≤ h x p - h x q := fun x => by have := hq' x; omega
      have := Finset.sum_le_univ_sum_of_nonneg hnn (s := {a, c})
      rw [Finset.sum_pair ha, htot] at this
      have := hq' c; have := hq' a
      omega
  obtain ⟨c, hc⟩ := one (below p) (by simp [below, Prod.ext_iff]) hw.below_eq fun a => (hb a).1
  obtain ⟨d, hd⟩ := one (above p) (by simp [above, Prod.ext_iff]) hw.above_eq fun a => (hb a).2.1
  refine ⟨c, d, fun a => ⟨hc a, hd a⟩, ?_, ?_⟩
  · obtain ⟨-, ⟨h1, h2⟩, -, ⟨h3, h4⟩, -⟩ := hw.around hh c
    obtain ⟨-, -, ⟨h5, h6⟩, h7, h8⟩ := hb c
    have := hc c
    rw [if_pos rfl] at this
    omega
  · obtain ⟨-, -, ⟨h1, h2⟩, -, h3, h4⟩ := hw.around hh d
    obtain ⟨-, -, ⟨h5, h6⟩, h7, h8⟩ := hb d
    have := hd d
    rw [if_pos rfl] at this
    omega

/-- A right mover of a family of the height gives a family of the raised height. -/
theorem raise_rightMover (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ}
    (hγ : IsHeightFamily H γ) {c : Fin N} (hc : c ∈ rightMovers p γ) :
    IsHeightFamily (H + Finsupp.single p 1) (Brick.raise γ p (Pi.single c 1)) := by
  refine hγ.raise (by simp) fun s hs => ?_
  have hfacts : ∀ a : Fin N, ∃ δ : ℤ, (Pi.single c 1 : Fin N → ℤ) a = δ ∧
      (δ = 0 ∨ δ = 1 ∧ γ a (lowerLeft p) = γ a p + 1 ∧ γ a (lowerRight p) = γ a p) ∧
      γ a (upperLeft p) = γ a (lowerLeft p) ∧ γ a (upperRight p) = γ a (lowerRight p) ∧
      γ a (below p) = γ a p ∧ γ a (above p) = γ a p ∧
      (γ a p ≤ γ a (lowerLeft p) ∧ γ a (lowerLeft p) ≤ γ a p + 1) ∧
      γ a (lowerRight p) ≤ γ a p ∧ γ a p ≤ γ a (lowerRight p) + 1 := fun a => by
    obtain ⟨⟨hu, hv⟩, ⟨ha, hb⟩, -, ⟨hx, hy⟩, -⟩ := hw.around (m := 0) (by simpa using hγ) a
    obtain ⟨he, hf⟩ := hw.flat hγ a
    refine ⟨_, rfl, ?_, hu, hv, he, hf, by omega⟩
    rcases eq_or_ne a c with rfl | hne
    · exact Or.inr ⟨by simp, by simpa [rightMovers] using hc⟩
    · exact Or.inl (by simp [hne])
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hw
  obtain ⟨i, j⟩ := p
  rcases segment_at_brick hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [jump, leftBrick, rightBrick, below, above, lowerLeft, upperLeft, lowerRight,
      upperRight, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, Brick.raise,
      true_and, and_true, sub_add_cancel, add_sub_cancel_right] at * <;> simp <;>
    first
      | (refine Or.inl ⟨by omega, fun a => ?_⟩
         obtain ⟨δ, hδ, hδ'⟩ := hfacts a
         rw [hδ]
         omega)
      | (refine Or.inr ⟨by omega, fun a => ?_⟩
         obtain ⟨δ, hδ, hδ'⟩ := hfacts a
         rw [hδ]
         omega)

/-- A left mover of a family of the height gives a family of the lowered height, the left strand
not being full. -/
theorem lower_leftMover (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ}
    (hγ : IsHeightFamily H γ) (hl : H (lowerRight p) < H p) {c : Fin N}
    (hc : c ∈ leftMovers p γ) :
    IsHeightFamily (H + Finsupp.single p (-1)) (Brick.raise γ p (Pi.single c (-1))) := by
  refine hγ.raise (by simp) fun s hs => ?_
  have hfacts : ∀ a : Fin N, ∃ δ : ℤ, (Pi.single c (-1) : Fin N → ℤ) a = δ ∧
      (δ = 0 ∨ δ = (-1) ∧ γ a (lowerLeft p) = γ a p ∧ γ a (lowerRight p) = γ a p - 1) ∧
      γ a (upperLeft p) = γ a (lowerLeft p) ∧ γ a (upperRight p) = γ a (lowerRight p) ∧
      γ a (below p) = γ a p ∧ γ a (above p) = γ a p ∧
      (γ a p ≤ γ a (lowerLeft p) ∧ γ a (lowerLeft p) ≤ γ a p + 1) ∧
      γ a (lowerRight p) ≤ γ a p ∧ γ a p ≤ γ a (lowerRight p) + 1 := fun a => by
    obtain ⟨⟨hu, hv⟩, ⟨ha, hb⟩, -, ⟨hx, hy⟩, -⟩ := hw.around (m := 0) (by simpa using hγ) a
    obtain ⟨he, hf⟩ := hw.flat hγ a
    refine ⟨_, rfl, ?_, hu, hv, he, hf, by omega⟩
    rcases eq_or_ne a c with rfl | hne
    · exact Or.inr ⟨by simp, by simpa [leftMovers] using hc⟩
    · exact Or.inl (by simp [hne])
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hw
  obtain ⟨i, j⟩ := p
  rcases segment_at_brick hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [jump, leftBrick, rightBrick, below, above, lowerLeft, upperLeft, lowerRight,
      upperRight, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, Brick.raise,
      true_and, and_true, sub_add_cancel, add_sub_cancel_right] at * <;> simp <;>
    first
      | (refine Or.inl ⟨by omega, fun a => ?_⟩
         obtain ⟨δ, hδ, hδ'⟩ := hfacts a
         rw [hδ]
         omega)
      | (refine Or.inr ⟨by omega, fun a => ?_⟩
         obtain ⟨δ, hδ, hδ'⟩ := hfacts a
         rw [hδ]
         omega)

/-- A family of the raised height with the same heights below and above is a family of the height
with a right mover raised. -/
theorem lower_raised_of_eq (hw : IsSwitchWindow N H p) {h : Fin N → ℤ × ℤ →₀ ℤ}
    (hh : IsHeightFamily (H + Finsupp.single p 1) h) {c : Fin N}
    (hc : ∀ a, h a p = h a (below p) + (if a = c then 1 else 0) ∧
      h a p = h a (above p) + if a = c then 1 else 0)
    (hc' : h c (lowerLeft p) = h c (below p) + 1 ∧ h c (lowerRight p) = h c (below p)) :
    IsHeightFamily H (Brick.raise h p (-Pi.single c 1)) ∧
      c ∈ rightMovers p (Brick.raise h p (-Pi.single c 1)) ∧
      Brick.raise (Brick.raise h p (-Pi.single c 1)) p (Pi.single c 1) = h := by
  have hH : H + Finsupp.single p 1 + Finsupp.single p (-1 : ℤ) = H := by simp
  refine ⟨?_, ?_, funext fun a => by simp [Brick.raise, add_assoc]⟩
  · nth_rw 1 [← hH]
    refine hh.raise (by simp) fun s hs => ?_
    have hfacts : ∀ a : Fin N, ∃ δ : ℤ, (-Pi.single c 1 : Fin N → ℤ) a = δ ∧
        h a p + δ = h a (below p) ∧ h a p + δ = h a (above p) ∧
        h a (upperLeft p) = h a (lowerLeft p) ∧ h a (upperRight p) = h a (lowerRight p) ∧
        (h a (below p) ≤ h a (lowerLeft p) ∧ h a (lowerLeft p) ≤ h a (below p) + 1) ∧
        h a (lowerRight p) ≤ h a (below p) ∧ h a (below p) ≤ h a (lowerRight p) + 1 := fun a => by
      obtain ⟨⟨hu, hv⟩, ha, -, hx, -⟩ := hw.around hh a
      obtain ⟨he, hf⟩ := hc a
      refine ⟨_, rfl, ?_, ?_, hu, hv, ha, hx⟩ <;> rcases eq_or_ne a c with rfl | hne <;>
        simp_all
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hw
    obtain ⟨i, j⟩ := p
    rcases segment_at_brick hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [jump, leftBrick, rightBrick, below, above, lowerLeft, upperLeft, lowerRight,
        upperRight, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, Brick.raise,
        true_and, and_true, sub_add_cancel, add_sub_cancel_right] at * <;> simp <;>
      (refine Or.inl ⟨by omega, fun a => ?_⟩
       obtain ⟨δ, hδ, hδ'⟩ := hfacts a
       simp only [Pi.neg_apply] at hδ
       omega)
  · have hl : lowerLeft p ≠ p := by simp [lowerLeft, Prod.ext_iff]
    have hr : lowerRight p ≠ p := by simp [lowerRight, Prod.ext_iff]
    have h0 := (hc c).1
    simp only [if_pos] at h0
    simp only [rightMovers, Finset.mem_filter, Finset.mem_univ, true_and, raise_apply_self,
      raise_apply_of_ne h _ c hl, raise_apply_of_ne h _ c hr, Pi.neg_apply, Pi.single_eq_same]
    omega

/-- A family of the raised height whose pigments `c` and `d` differ gives, on lowering both at `p`,
a family of the lowered height; the right strand is then not empty. -/
theorem lower_raised_of_ne (hw : IsSwitchWindow N H p) {h : Fin N → ℤ × ℤ →₀ ℤ}
    (hh : IsHeightFamily (H + Finsupp.single p 1) h) {c d : Fin N} (hcd : c ≠ d)
    (hc : ∀ a, h a p = h a (below p) + (if a = c then 1 else 0) ∧
      h a p = h a (above p) + if a = d then 1 else 0)
    (hd : h d (lowerLeft p) = h d (above p) + 1 ∧ h d (lowerRight p) = h d (above p)) :
    H (lowerRight p) < H p ∧
      IsHeightFamily (H + Finsupp.single p (-1))
        (Brick.raise h p (-Pi.single c 1 - Pi.single d 1)) := by
  have hH : H + Finsupp.single p 1 + Finsupp.single p (-2 : ℤ) = H + Finsupp.single p (-1) := by
    rw [add_assoc, ← Finsupp.single_add]
    norm_num
  have hfacts : ∀ a : Fin N, ∃ δ : ℤ, (-Pi.single c 1 - Pi.single d 1 : Fin N → ℤ) a = δ ∧
      (δ = 0 ∧ h a p = h a (below p) ∧ h a p = h a (above p) ∨
        δ = -1 ∧ h a p = h a (below p) + 1 ∧ h a p = h a (above p) ∨
        δ = -1 ∧ h a p = h a (below p) ∧ h a p = h a (above p) + 1) ∧
      h a (upperLeft p) = h a (lowerLeft p) ∧ h a (upperRight p) = h a (lowerRight p) ∧
      ((h a (below p) ≤ h a (lowerLeft p) ∧ h a (lowerLeft p) ≤ h a (below p) + 1) ∧
      (h a (above p) ≤ h a (lowerLeft p) ∧ h a (lowerLeft p) ≤ h a (above p) + 1) ∧
      (h a (lowerRight p) ≤ h a (below p) ∧ h a (below p) ≤ h a (lowerRight p) + 1) ∧
      h a (lowerRight p) ≤ h a (above p) ∧ h a (above p) ≤ h a (lowerRight p) + 1) := fun a => by
    obtain ⟨⟨hu, hv⟩, hr⟩ := hw.around hh a
    obtain ⟨he, hf⟩ := hc a
    refine ⟨_, rfl, ?_, hu, hv, hr⟩
    rcases eq_or_ne a c with rfl | hne
    · simp_all
    · rcases eq_or_ne a d with rfl | hne' <;> simp_all
  have hpos : H (lowerRight p) < H p := by
    have hsum : ∀ q, ∑ a, h a q = H q + Finsupp.single p (1 : ℤ) q := fun q => by
      rw [← Finsupp.finsetSum_apply, hh.1, Finsupp.add_apply]
    have := Finset.single_le_sum (f := fun a => h a (below p) - h a (lowerRight p))
      (fun a _ => by obtain ⟨δ, -, -, -, -, hr⟩ := hfacts a; omega) (Finset.mem_univ d)
    rw [Finset.sum_sub_distrib, hsum, hsum,
      Finsupp.single_eq_of_ne (show below p ≠ p by simp [below, Prod.ext_iff]),
      Finsupp.single_eq_of_ne (show lowerRight p ≠ p by simp [lowerRight, Prod.ext_iff]),
      hw.below_eq] at this
    have h1 := (hc d).1
    have h2 := (hc d).2
    rw [if_neg (Ne.symm hcd)] at h1
    rw [if_pos rfl] at h2
    omega
  refine ⟨hpos, ?_⟩
  rw [← hH]
  refine hh.raise (by simp [Finset.sum_sub_distrib]) fun s hs => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hw
  obtain ⟨i, j⟩ := p
  rcases segment_at_brick hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [jump, leftBrick, rightBrick, below, above, lowerLeft, upperLeft, lowerRight,
      upperRight, Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq, Brick.raise,
      true_and, and_true, sub_add_cancel, add_sub_cancel_right] at * <;> simp <;>
    first
      | (refine Or.inl ⟨by omega, fun a => ?_⟩
         obtain ⟨δ, hδ, hδ'⟩ := hfacts a
         simp only [Pi.sub_apply, Pi.neg_apply] at hδ
         omega)
      | (refine Or.inr ⟨by omega, fun a => ?_⟩
         obtain ⟨δ, hδ, hδ'⟩ := hfacts a
         simp only [Pi.sub_apply, Pi.neg_apply] at hδ
         omega)

/-- A family of the raised height whose heights below and above differ is determined by its heights
away from `p`. -/
theorem eq_of_raised (hw : IsSwitchWindow N H p) {h h' : Fin N → ℤ × ℤ →₀ ℤ}
    (hh : IsHeightFamily (H + Finsupp.single p 1) h)
    (hh' : IsHeightFamily (H + Finsupp.single p 1) h') (e : ∀ a q, q ≠ p → h a q = h' a q)
    (hne : ∃ a, h a (below p) ≠ h a (above p)) : h = h' := by
  obtain ⟨c, d, hc, -⟩ := hw.exists_raised hh
  obtain ⟨c', d', hc', -⟩ := hw.exists_raised hh'
  have hcd : c ≠ d := fun he => by
    subst he
    obtain ⟨a, ha⟩ := hne
    have := hc a
    omega
  have hcc : c = c' := by
    have h1 := hc c
    have h2 := hc' c
    rw [← e c _ (by simp [below, Prod.ext_iff] : below p ≠ p),
      ← e c _ (by simp [above, Prod.ext_iff] : above p ≠ p)] at h2
    rw [if_pos rfl, if_neg hcd] at h1
    by_contra hcc
    rw [if_neg hcc] at h2
    split_ifs at h2 <;> omega
  funext a
  ext q
  rcases eq_or_ne q p with rfl | hq
  · rw [(hc a).1, (hc' a).1, e a _ (by simp [below, Prod.ext_iff] : below q ≠ q), hcc]
  · exact e a q hq

end IsSwitchWindow

end Brick

end GlFoam
