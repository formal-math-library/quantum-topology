/-
Relative 2-handlebodies whose 2-handles are attached along a framed tangle above standing 1-handles.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Basic
import Canon.Lemmas.Tangle.FramedEnds
import Canon.Lemmas.Tangle.TransversalEnds
import Canon.Tangle.Category
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Relative 2-handlebodies in standard form

A relative 2-handlebody in standard form is built from a framed tangle `S`.  Its 1-handles stand in
a row at the height `1 / 2`, to the right of the handles on the floor.  The framed link consists of
the tangle `S`, drawn between the height `1` and the height `1` below the ceiling, and of vertical
legs: `k i` of them stand on each foot of the 1-handle `i`, and one stands on each foot of the
handles on the floor and hangs from each foot of the handles on the ceiling.  Near a foot the legs
run radially, so that they run straight through the handle.

## Main definitions

* `FurtherNotions.RelativeHandlebody.legs`: the legs on the feet of a standard handle.
* `FurtherNotions.RelativeHandlebody.ribbon ε S`: the ribbon of half width `ε` of a framed tangle.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom`: relative 2-handlebodies in standard form.
-/

open Set Function
open scoped Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A smooth function that is `8 z / 3` for `z ≤ 1 / 4` and `1` for `3 / 8 ≤ z`. -/
def spread (z : ℝ) : ℝ :=
  (1 - Real.smoothTransition (8 * z - 2)) * (8 * z / 3) + Real.smoothTransition (8 * z - 2)

/-- The place of the strand `j` of `n` strands on a foot, measured from the middle of the foot. -/
def offset (n j : ℕ) : ℝ :=
  3 / 8 * ((j + 1) / (n + 1) - 1 / 2)

/-- The places of the legs on a foot, from left to right. -/
theorem strictMono_offset (n : ℕ) : StrictMono (offset n) := fun i j hij => by
  have h1 : (0 : ℝ) < n + 1 := by positivity
  have h2 : (i : ℝ) < j := by exact_mod_cast hij
  have h3 : ((i : ℝ) + 1) / (n + 1) < (j + 1) / (n + 1) := div_lt_div_of_pos_right (by linarith) h1
  rw [offset, offset]
  linarith

/-- The legs on the two feet of the standard handle `i` at the height `0`, `n` on each foot: strips
of half width `ε`, vertical above the height `3 / 8` and radial near the feet. -/
def legs (i n : ℕ) (ε : ℝ) : Set Space :=
  {p | 0 < p 2 ∧ |p 1| ≤ ε * spread (p 2) ∧ ∃ j < n,
    p 0 = 2 * i + 1 / 2 + offset n j * spread (p 2) ∨
    p 0 = 2 * i + 3 / 2 + offset n j * spread (p 2)}

/-- The legs up to the height `1`: one on each foot of the first `s` standard handles, which lie on
the floor, and `k i` on each foot of the standard handle `s + i` at the height `1 / 2`, for
`i < m`. -/
def lowerLegs (s m : ℕ) (k : ℕ → ℕ) (ε : ℝ) : Set Space :=
  {p | p 2 ≤ 1 ∧ ((∃ i < s, p ∈ legs i 1 ε) ∨ ∃ i < m, raise (-1 / 2) p ∈ legs (s + i) (k i) ε)}

/-- The legs that hang from the `t` standard handles on the ceiling of height `h`, down to the
height `h - 1`. -/
def upperLegs (t : ℕ) (h ε : ℝ) : Set Space :=
  {p | h - 1 ≤ p 2 ∧ ∃ i < t, !₂[p 0, p 1, h - p 2] ∈ legs i 1 ε}

/-- The points of a framed tangle are the points with a framing vector. -/
theorem mem_carrier_iff_exists_framing {a c : ℕ} (S : FramedTangleB a c) {p : ℝ × ℝ × ℝ} :
    p ∈ S.carrier ↔ ∃ ν, (p, ν) ∈ S.framing := by
  constructor
  · rintro (h | h)
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
      exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
      exact ⟨_, Or.inr ⟨j, t, rfl⟩⟩
  · rintro ⟨ν, ⟨i, t, ht, e⟩ | ⟨j, t, e⟩⟩
    · exact Or.inl (mem_iUnion.2 ⟨i, t, ht, (congrArg Prod.fst e).symm⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, t, (congrArg Prod.fst e).symm⟩)

/-- The ribbon of half width `ε` of a framed tangle: the segments along its framing vectors. -/
def ribbon {a c : ℕ} (ε : ℝ) (S : FramedTangleB a c) : Set Space :=
  {p | ∃ q ∈ S.framing, ∃ r, |r| ≤ ε ∧ (p 0, p 1, p 2) = q.1 + r • q.2}

/-- The ribbon of half width `ε` of the framed tangle `S` is an embedded strip in the box. -/
structure IsThin {a c : ℕ} (ε : ℝ) (S : FramedTangleB a c) : Prop where
  pos : 0 < ε
  mem_box : ∀ p ∈ ribbon ε S, 0 < p 0 ∧ p 0 < S.width ∧ |p 1| < 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ S.height
  injective : ∀ q ∈ S.framing, ∀ q' ∈ S.framing, ∀ r r', |r| ≤ ε → |r'| ≤ ε →
    q.1 + r • q.2 = q'.1 + r' • q'.2 → q = q' ∧ r = r'
  arc_immersed : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, |r| ≤ ε → ∀ x : ℝ,
    deriv (S.arc i) t + r • deriv (S.arcFrame i) t ≠ x • S.arcFrame i t
  circle_immersed : ∀ j t r, |r| ≤ ε → ∀ x : ℝ,
    deriv (S.circle j) t + r • deriv (S.circleFrame j) t ≠ x • S.circleFrame j t

/-- The ends of the framed tangle `S` are the ends of the legs, and near its ends `S` is vertical
with the framing `(0, -1, 0)`. -/
structure IsPlaced {a c : ℕ} (s t m : ℕ) (k : ℕ → ℕ) (S : FramedTangleB a c) : Prop where
  hasVerticalEnds : S.toTangleB.HasVerticalEnds
  hasBlackboardEnds : S.HasBlackboardEnds
  bottom : ∀ x : ℝ, (x, 0, 0) ∈ S.carrier ↔ !₂[x, 0, 1] ∈ lowerLegs s m k 1
  top : ∀ x : ℝ, (x, 0, S.height) ∈ S.carrier ↔
    !₂[x, 0, S.height + 1] ∈ upperLegs t (S.height + 2) 1

/-- The relative 2-handlebody `W` is **built from** the framed tangle `S`, with `m` standing
1-handles and `k i` legs on each foot of the handle `i`. -/
structure Handlebody.IsBuiltFrom {s t a c : ℕ} (W : Handlebody s t) (m : ℕ) (k : ℕ → ℕ)
    (S : FramedTangleB a c) : Prop where
  isPlaced : IsPlaced s t m k S
  height_eq : W.height = S.height + 2
  handles_eq : W.handles = {φ | ∃ i < m, φ = standardFoot (s + i) (1 / 2)}
  exists_width : ∃ ε, IsThin ε S ∧ W.trace = (W.region.outside : Set Space) ∩
    (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε)

end FurtherNotions.RelativeHandlebody

end
