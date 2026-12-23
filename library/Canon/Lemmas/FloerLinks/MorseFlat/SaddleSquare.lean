/-
The two insides of a saddle: four chords and two sides of a square.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleModel
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Pieces
import Canon.Lemmas.FloerLinks.FlatMap.Data
import Canon.Lemmas.FloerLinks.MorseFlat.RimBounds

/-!
# The insides of a saddle

Four chords join the points of the rim to the corners of the square.  Two sides join the corners in
pairs, the upper and the lower one before the saddle and the two others after it, all run through
in agreement with the two points at which the chords enter.

## Main definitions

* `FloerLinks.MorseFlat.SquareInDisc.inside`: the pieces of diagrams.

## Main results

* `FloerLinks.MorseFlat.SquareInDisc.support_inside`: their points.
* `FloerLinks.MorseFlat.SquareInDisc.segment_inter`: their segments meet in common ends.
-/

open Set FoamCat GlFoam
open FloerLinks.MovePlacement (Piece)

noncomputable section

namespace FloerLinks.MorseFlat

/-- Whether the chord at a point of the rim runs inwards, `b` saying it of the first one. -/
def enters (b : Bool) : Fin 4 → Bool := ![b, !b, b, !b]

/-- The two points at which the chords run inwards. -/
def source (b : Bool) : Fin 2 → Fin 4 := if b then ![0, 2] else ![1, 3]

/-- The corner joined to a corner by a side. -/
def partner (upright : Bool) : Fin 4 → Fin 4 := if upright then ![3, 2, 1, 0] else ![1, 0, 3, 2]

/-- The point of the rim (`true`) or the corner (`false`) at which a segment starts. -/
def tailIndex (b : Bool) : Fin 4 ⊕ Fin 2 → Fin 4 × Bool :=
  Sum.elim (fun j => (j, enters b j)) fun m => (source b m, false)

/-- The point at which a segment ends. -/
def headIndex (b upright : Bool) : Fin 4 ⊕ Fin 2 → Fin 4 × Bool :=
  Sum.elim (fun j => (j, !enters b j)) fun m => (partner upright (source b m), false)

/-- The ends of a chord or of one of the four sides. -/
def kindEnds : Fin 4 ⊕ Bool × Fin 2 → (Fin 4 × Bool) × (Fin 4 × Bool)
  | .inl j => ((j, true), (j, false))
  | .inr (u, m) => ((![0, 2] m, false), (partner u (![0, 2] m), false))

/-- The chord or side that a segment is. -/
def kindOf (b upright : Bool) : Fin 4 ⊕ Fin 2 → Fin 4 ⊕ Bool × Fin 2 :=
  Sum.elim Sum.inl fun m =>
    .inr (upright, if b then m else if upright then ![1, 0] m else m)

theorem kindEnds_kindOf : ∀ b upright e,
    kindEnds (kindOf b upright e) = (tailIndex b e, headIndex b upright e) ∨
      kindEnds (kindOf b upright e) = (headIndex b upright e, tailIndex b e) := by
  decide

namespace SquareInDisc

variable (S : SquareInDisc)

/-- The point with an index. -/
def point (i : Fin 4 × Bool) : ℝ × ℝ := if i.2 then S.rimPoint i.1 else S.squareCorner i.1

theorem point_injective : Function.Injective S.point := by
  obtain ⟨hu, hv, hlu, hlv, -, -⟩ := S.bounds
  have hl := S.lam_pos
  rintro ⟨i, a⟩ ⟨j, c⟩ h
  fin_cases i <;> fin_cases j <;> cases a <;> cases c <;>
    simp [point, rimPoint, squareCorner] at h ⊢ <;>
    (try obtain ⟨h₁, h₂⟩ := h) <;> linarith

theorem squareCorner_mem (j : Fin 4) :
    |(S.squareCorner j).1| = S.lam ∧ |(S.squareCorner j).2| = S.lam := by
  fin_cases j <;> simp [squareCorner, abs_of_pos S.lam_pos]

theorem rimPoint_mem (j : Fin 4) :
    (S.rimPoint j).1 ^ 2 + (S.rimPoint j).2 ^ 2 = S.r ^ 2 := by
  fin_cases j <;> simp [rimPoint, S.sq_add_sq]

theorem corner_mem_interior (j : Fin 4) : S.squareCorner j ∈ interior (roundDisc 0 S.r) := by
  obtain ⟨-, -, -, -, h5, -⟩ := S.bounds
  refine lt_mem_interior ?_
  obtain ⟨h₁, h₂⟩ := S.squareCorner_mem j
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
  rw [← sq_abs, h₁, ← sq_abs (S.squareCorner j).2, h₂]
  nlinarith [S.lam_pos]

theorem point_mem_disc (i : Fin 4 × Bool) : S.point i ∈ roundDisc 0 S.r := by
  obtain ⟨j, a⟩ := i
  cases a
  · exact interior_subset (S.corner_mem_interior j)
  · show ((S.rimPoint j).1 - 0) ^ 2 + ((S.rimPoint j).2 - 0) ^ 2 ≤ S.r ^ 2
    simp [S.rimPoint_mem]

/-- The points of the rim are on the rim. -/
theorem rimPoint_notMem_interior (j : Fin 4) : S.rimPoint j ∉ interior (roundDisc 0 S.r) :=
  fun h => by simpa [discFun, S.rimPoint_mem] using (mem_interior_iff_discFun S.r_pos.ne').1 h

theorem point_mem_interior_iff (i : Fin 4 × Bool) :
    S.point i ∈ interior (roundDisc 0 S.r) ↔ i.2 = false := by
  obtain ⟨j, a⟩ := i
  cases a
  · exact iff_of_true (S.corner_mem_interior j) rfl
  · exact iff_of_false (S.rimPoint_notMem_interior j) (by simp)

/-- The segment of a chord or side. -/
def kindSegment (k : Fin 4 ⊕ Bool × Fin 2) : Set (ℝ × ℝ) :=
  segment ℝ (S.point (kindEnds k).1) (S.point (kindEnds k).2)

theorem segment_pair {x y x' y' : ℝ × ℝ} (h : (x, y) = (x', y') ∨ (x, y) = (y', x')) :
    segment ℝ x y = segment ℝ x' y' := by
  rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h
  · rfl
  · exact segment_symm ℝ _ _

theorem segment_eq_kindSegment (b upright : Bool) (e : Fin 4 ⊕ Fin 2) :
    segment ℝ (S.point (tailIndex b e)) (S.point (headIndex b upright e)) =
      S.kindSegment (kindOf b upright e) := by
  rcases kindEnds_kindOf b upright e with h | h <;> rw [kindSegment, h]
  exact segment_symm ℝ _ _

theorem kindSegment_chord (j : Fin 4) :
    S.kindSegment (.inl j) = segment ℝ (S.rimPoint j) (S.squareCorner j) := by
  simp [kindSegment, kindEnds, point]

/-- The signs of the coordinates of a corner. -/
def cornerSign : Fin 4 → ℝ × ℝ := ![(1, 1), (-1, 1), (-1, -1), (1, -1)]

theorem squareCorner_eq (j : Fin 4) :
    S.squareCorner j = ((cornerSign j).1 * S.lam, (cornerSign j).2 * S.lam) := by
  fin_cases j <;> simp [squareCorner, cornerSign]

/-- A point of a chord is beyond the corner. -/
theorem mem_chord {j : Fin 4} {x : ℝ × ℝ} (h : x ∈ S.kindSegment (.inl j)) :
    S.lam ≤ (cornerSign j).1 * x.1 ∧ S.lam ≤ (cornerSign j).2 * x.2 ∧
      ((cornerSign j).1 * x.1 = S.lam → x = S.squareCorner j) := by
  obtain ⟨hu, hv, hlu, hlv, -, -⟩ := S.bounds
  rw [kindSegment_chord] at h
  obtain ⟨a, c, ha, hc, hac, rfl⟩ := h
  have e : (cornerSign j).1 * (a • S.rimPoint j + c • S.squareCorner j).1 = a * S.u + c * S.lam ∧
      (cornerSign j).2 * (a • S.rimPoint j + c • S.squareCorner j).2 = a * S.v + c * S.lam := by
    fin_cases j <;> simp [rimPoint, squareCorner, cornerSign] <;> (try constructor) <;> exact
        add_comm _ _
  rw [e.1, e.2]
  refine ⟨by nlinarith, by nlinarith, fun h => ?_⟩
  obtain rfl : a = 0 := by nlinarith
  simp [show c = 1 by linarith]

/-- A point of a side is on the square. -/
theorem mem_side {u : Bool} {m : Fin 2} {x : ℝ × ℝ} (h : x ∈ S.kindSegment (.inr (u, m))) :
    |x.1| ≤ S.lam ∧ |x.2| ≤ S.lam ∧
      if u then x.1 = (![1, -1] m) * S.lam else x.2 = (![1, -1] m) * S.lam := by
  have hl := S.lam_pos
  obtain ⟨a, c, ha, hc, hac, rfl⟩ := h
  fin_cases m <;> cases u <;>
    simp [kindEnds, partner, point, squareCorner] <;>
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> nlinarith

/-- A point of the square on a chord is its corner. -/
theorem eq_corner_of_mem_square {j : Fin 4} {x : ℝ × ℝ} (h : x ∈ S.kindSegment (.inl j))
    (h₁ : |x.1| ≤ S.lam) : x = S.squareCorner j := by
  obtain ⟨a, -, c⟩ := S.mem_chord h
  refine c (le_antisymm ?_ a)
  have := abs_le.1 h₁
  fin_cases j <;> simp [cornerSign] <;> linarith

/-- **Chords and sides meet at most in common ends.** -/
theorem kindSegment_inter {k k' : Fin 4 ⊕ Bool × Fin 2} (hne : k ≠ k') {x : ℝ × ℝ}
    (h : x ∈ S.kindSegment k) (h' : x ∈ S.kindSegment k') :
    ∃ i, x = S.point i ∧ (i = (kindEnds k).1 ∨ i = (kindEnds k).2) ∧
      (i = (kindEnds k').1 ∨ i = (kindEnds k').2) := by
  have hl := S.lam_pos
  have corner_side : ∀ {j u m}, x ∈ S.kindSegment (.inl j) →
      x ∈ S.kindSegment (.inr (u, m)) → x = S.point (j, false) ∧
        ((j, false) = (kindEnds (.inr (u, m))).1 ∨ (j, false) = (kindEnds (.inr (u, m))).2) := by
    intro j u m hj hm
    obtain ⟨h₁, -, h₃⟩ := S.mem_side hm
    obtain rfl := S.eq_corner_of_mem_square hj h₁
    refine ⟨rfl, ?_⟩
    fin_cases j <;> fin_cases m <;> cases u <;>
      simp [squareCorner, kindEnds, partner] at h₃ ⊢ <;> linarith
  rcases k with j | ⟨u, m⟩ <;> rcases k' with j' | ⟨u', m'⟩
  · exfalso
    obtain ⟨a₁, a₂, -⟩ := S.mem_chord h
    obtain ⟨b₁, b₂, -⟩ := S.mem_chord h'
    fin_cases j <;> fin_cases j' <;> simp [cornerSign] at hne a₁ a₂ b₁ b₂ <;> linarith
  · obtain ⟨e, he⟩ := corner_side h h'
    exact ⟨_, e, .inr rfl, he⟩
  · obtain ⟨e, he⟩ := corner_side h' h
    exact ⟨_, e, he, .inr rfl⟩
  · obtain ⟨-, -, h₃⟩ := S.mem_side h
    obtain ⟨-, -, h₃'⟩ := S.mem_side h'
    have key : ∀ (p q : Fin 2), x = (![1, -1] p * S.lam, ![1, -1] q * S.lam) →
        x = S.point (![![0, 3], ![1, 2]] p q, false) := fun p q e => by
      rw [e]
      fin_cases p <;> fin_cases q <;> simp [point, squareCorner]
    cases u <;> cases u' <;> simp only [Bool.false_eq_true, if_false, if_true] at h₃ h₃'
    · exfalso
      rw [h₃] at h₃'
      fin_cases m <;> fin_cases m' <;> simp at hne h₃' <;> linarith
    · refine ⟨_, key m' m (Prod.ext h₃' h₃), ?_⟩
      fin_cases m <;> fin_cases m' <;> simp [kindEnds, partner]
    · refine ⟨_, key m m' (Prod.ext h₃ h₃'), ?_⟩
      fin_cases m <;> fin_cases m' <;> simp [kindEnds, partner]
    · exfalso
      rw [h₃] at h₃'
      fin_cases m <;> fin_cases m' <;> simp at hne h₃' <;> linarith

/-- **Segments of the two insides coincide or meet in common ends.** -/
theorem segment_inter (b : Bool) (u u' : Bool) (e e' : Fin 4 ⊕ Fin 2) :
    kindOf b u e = kindOf b u' e' ∨
      segment ℝ (S.point (tailIndex b e)) (S.point (headIndex b u e)) ∩
          segment ℝ (S.point (tailIndex b e')) (S.point (headIndex b u' e')) ⊆
        ({S.point (tailIndex b e), S.point (headIndex b u e)} : Set (ℝ × ℝ)) ∩
          {S.point (tailIndex b e'), S.point (headIndex b u' e')} := by
  refine or_iff_not_imp_left.2 fun hne x hx => ?_
  rw [S.segment_eq_kindSegment, S.segment_eq_kindSegment] at hx
  obtain ⟨i, rfl, h₁, h₂⟩ := S.kindSegment_inter hne hx.1 hx.2
  constructor
  · rcases kindEnds_kindOf b u e with k | k <;> rw [k] at h₁ <;> rcases h₁ with rfl | rfl <;> simp
  · rcases kindEnds_kindOf b u' e' with k | k <;> rw [k] at h₂ <;> rcases h₂ with rfl | rfl <;>
      simp

/-- **An inside.**  The four chords and two sides, `b` saying whether the first chord runs
inwards and `upright` which sides. -/
def inside (b upright : Bool) : Piece (Fin 4 ⊕ Fin 2) Empty where
  tail e := S.point (tailIndex b e)
  head e := S.point (headIndex b upright e)
  overEdge := Empty.elim
  underEdge := Empty.elim
  tail_ne_head e := S.point_injective.ne (by revert b upright e; decide)
  tail_injective := S.point_injective.comp (by
    intro x y
    revert b x y
    decide)
  head_injective := S.point_injective.comp (by
    intro x y
    revert b upright x y
    decide)
  crossing_injective x := by rcases x with x | x <;> exact x.elim
  crosses c := c.elim
  meet e e' hne _ := (S.segment_inter b upright upright e e').resolve_left fun h => hne (by
    revert b upright e e'
    decide)
  quad_edge c := c.elim
  quad_quad c := c.elim

theorem inside_tail (b upright : Bool) (e : Fin 4 ⊕ Fin 2) :
    (S.inside b upright).tail e = S.point (tailIndex b e) := rfl

theorem inside_head (b upright : Bool) (e : Fin 4 ⊕ Fin 2) :
    (S.inside b upright).head e = S.point (headIndex b upright e) := rfl

theorem inside_inside (b upright : Bool) : (S.inside b upright).Inside (roundDisc 0 S.r) :=
  fun _ => ⟨S.point_mem_disc _, S.point_mem_disc _⟩

theorem side_mem_iff (x : ℝ × ℝ) (u : Bool) :
    (∃ m, x ∈ S.kindSegment (.inr (u, m))) ↔
      x ∈ if u then S.uprightSides else S.levelSides := by
  have hl := S.lam_pos
  constructor
  · rintro ⟨m, h⟩
    obtain ⟨h₁, h₂, h₃⟩ := S.mem_side h
    fin_cases m <;> cases u <;>
      simp [levelSides, uprightSides] at h₃ ⊢ <;> simp [h₁, h₂, h₃, abs_of_pos hl]
  · cases u <;> rintro ⟨h₁, h₂⟩
    · rcases abs_choice x.2 with e | e <;> rw [e] at h₂
      · refine ⟨0, ?_⟩
        rw [show x = (x.1, S.lam) from Prod.ext rfl h₂]
        simpa [kindSegment, kindEnds, partner, point, squareCorner] using
          mem_segment_horizontal ((min_le_right _ _).trans (abs_le.1 h₁).1)
            ((abs_le.1 h₁).2.trans (le_max_left _ _))
      · refine ⟨1, ?_⟩
        rw [show x = (x.1, -S.lam) from Prod.ext rfl
            (le_antisymm (le_neg.2 h₂.ge) (neg_le.2 h₂.le))]
        simpa [kindSegment, kindEnds, partner, point, squareCorner] using
          mem_segment_horizontal ((min_le_left _ _).trans (abs_le.1 h₁).1)
            ((abs_le.1 h₁).2.trans (le_max_right _ _))
    · rcases abs_choice x.1 with e | e <;> rw [e] at h₂
      · refine ⟨0, ?_⟩
        rw [show x = (S.lam, x.2) from Prod.ext h₂ rfl]
        simpa [kindSegment, kindEnds, partner, point, squareCorner] using
          mem_segment_vertical ((min_le_right _ _).trans (abs_le.1 h₁).1)
            ((abs_le.1 h₁).2.trans (le_max_left _ _))
      · refine ⟨1, ?_⟩
        rw [show x = (-S.lam, x.2) from Prod.ext (by linarith) rfl]
        simpa [kindSegment, kindEnds, partner, point, squareCorner] using
          mem_segment_vertical ((min_le_left _ _).trans (abs_le.1 h₁).1)
            ((abs_le.1 h₁).2.trans (le_max_right _ _))

/-- **The points of an inside.** -/
theorem support_inside (b upright : Bool) :
    ⋃ e, segment ℝ ((S.inside b upright).tail e) ((S.inside b upright).head e) =
      S.chords ∪ if upright then S.uprightSides else S.levelSides := by
  ext x
  simp only [mem_iUnion, inside_tail, inside_head, S.segment_eq_kindSegment, mem_union, chords,
    ← S.kindSegment_chord, ← S.side_mem_iff]
  constructor
  · rintro ⟨j | m, hx⟩
    exacts [.inl ⟨j, hx⟩, .inr ⟨_, hx⟩]
  · rintro (⟨j, hx⟩ | ⟨m, hx⟩)
    · exact ⟨.inl j, hx⟩
    · have key : ∀ (b u : Bool) (m : Fin 2),
          ∃ m', (if b then m' else if u then ![1, 0] m' else m') = m := by decide
      obtain ⟨m', hm'⟩ := key b upright m
      refine ⟨.inr m', ?_⟩
      show x ∈ S.kindSegment (.inr (upright, _))
      rwa [hm']

end SquareInDisc

end FloerLinks.MorseFlat

end
