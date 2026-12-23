/-
The part of a surface with odd heights in a coloured step at a brick.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepHeights

/-!
# Odd heights in a step at a brick

In a coloured step at a brick the part of the surface of a pigment with an odd height of another one
on its lower side is a union of whole fans.  It consists of walls over segments with odd heights and
of the membrane, so its Euler characteristic is that of the segments below and a change that depends
on the heights at the brick and at its six neighbours.

* `GlFoam.Brick.IsOddBetween`: the borders of bricks with odd heights.
* `GlFoam.Brick.oddStepEuler`: the change at the brick.
* `GlFoam.Brick.exists_heights_step`: the heights of a step and this part.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)
open Triangulation

variable {N : ℕ} {H H' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- The border of two bricks lies on the surface of the height `g`, and the height `f` is odd on its
lower side. -/
def IsOddBetween (g f : ℤ × ℤ →₀ ℤ) (u v : ℤ × ℤ) : Prop :=
  (g u < g v ∧ Odd (f u)) ∨ (g v < g u ∧ Odd (f v))

instance (g f : ℤ × ℤ →₀ ℤ) (u v : ℤ × ℤ) : Decidable (IsOddBetween g f u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The Euler characteristic that a step at the brick `p` from the heights `g`, `f` to `g'`, `f'`
adds to the part of the surface of `g` with an odd height `f` on its lower side. -/
def oddStepEuler (p : ℤ × ℤ) (g f g' f' : ℤ × ℤ →₀ ℤ) : ℤ :=
  let moved := (g p < g' p ∧ Odd (f p)) ∨ (g' p < g p ∧ Odd (f' p))
  let before := fun k => IsOddBetween g f p (hexNeighbour p k)
  let after := fun k => moved ∨ IsOddBetween g' f' p (hexNeighbour p k)
  let leg := fun k => IsOddBetween g f (hexNeighbour p (k - 1)) (hexNeighbour p k)
  (if moved then 1 else 0) - (Finset.univ.filter fun k => after k ∧ ¬ before k).card +
    (Finset.univ.filter fun k =>
      (after (k - 1) ∨ after k) ∧ ¬ (before (k - 1) ∨ before k ∨ leg k)).card

/-- The border of two bricks has no order. -/
theorem isOddBetween_comm (g f : ℤ × ℤ →₀ ℤ) (u v : ℤ × ℤ) :
    IsOddBetween g f u v ↔ IsOddBetween g f v u := or_comm

/-- The segments of a web on the surface of a pigment with an odd height of another on the lower
side. -/
theorem isOddBetween_iff {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) (i j : Fin N)
    (s : Segment) : IsOddBetween (h i) (h j) (leftBrick s) (rightBrick s) ↔
      jump (h i) s ≠ 0 ∧ Odd (h j (lowerBrick H s)) := by
  unfold IsOddBetween lowerBrick
  by_cases hj : jump (h i) s = 0
  · have : h i (leftBrick s) = h i (rightBrick s) := by unfold jump at hj; omega
    simp [hj, this]
  · obtain ⟨h₁, h₂⟩ := hh.jump_eq hj
    rcases lt_or_gt_of_ne h₂ with h₃ | h₃
    · rw [Int.sign_eq_neg_one_of_neg h₃] at h₁
      have : h i (leftBrick s) < h i (rightBrick s) := by unfold jump at h₁; omega
      simp [hj, this, this.not_gt, h₃.not_gt]
    · rw [Int.sign_eq_one_of_pos h₃] at h₁
      have : h i (rightBrick s) < h i (leftBrick s) := by unfold jump at h₁; omega
      simp [hj, this, this.not_gt, h₃]

/-- The bricks on the two sides of a side and of a leg. -/
theorem hexSide_hexLeg_bricks (p : ℤ × ℤ) (k : Fin 6) :
    ((leftBrick (hexSide p k) = p ∧ rightBrick (hexSide p k) = hexNeighbour p k) ∨
      (leftBrick (hexSide p k) = hexNeighbour p k ∧ rightBrick (hexSide p k) = p)) ∧
    ((leftBrick (hexLeg p k) = hexNeighbour p (k - 1) ∧
        rightBrick (hexLeg p k) = hexNeighbour p k) ∨
      (leftBrick (hexLeg p k) = hexNeighbour p k ∧
        rightBrick (hexLeg p k) = hexNeighbour p (k - 1))) := by
  obtain ⟨i, j⟩ := p
  fin_cases k <;>
    simp [leftBrick, rightBrick, hexSide, hexLeg, hexNeighbour]

/-- A grid point is on pairs of ends of segments exactly when one of them is at it. -/
theorem point_mem_pairEnds {W : Finset (Sym2 (ℝ × ℝ))} (hW : ∀ x ∈ W, ∃ s, x = segmentPair s)
    (c : ℤ × ℤ) : point c ∈ pairEnds W ↔ ∃ s ∈ segmentsAt c, segmentPair s ∈ W := by
  have key : ∀ s, point c ∈ segmentPair s ↔ s ∈ segmentsAt c := fun s => by
    rw [segmentPair, Sym2.mem_iff, mem_segmentsAt, point_injective.eq_iff, point_injective.eq_iff,
      eq_comm, @eq_comm _ c]
  rw [mem_pairEnds]
  constructor
  · rintro ⟨x, hx, hc⟩
    obtain ⟨s, rfl⟩ := hW x hx
    exact ⟨s, (key s).1 hc, hx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨_, hx, (key s).2 hs⟩

open Classical in
/-- **Segments added at a brick.**  The Euler characteristic of a set of segments after a change at
the sides of a brick. -/
theorem pairEuler_eq_add {E U : Finset (Sym2 (ℝ × ℝ))} {before after leg : Fin 6 → Prop}
    (hEU : E ⊆ U) (hU : ∀ x ∈ U, ∃ s, x = segmentPair s)
    (hout : ∀ s, segmentPair s ∈ U → segmentPair s ∉ E → leftBrick s = p ∨ rightBrick s = p)
    (hb : ∀ k, segmentPair (hexSide p k) ∈ E ↔ before k)
    (ha : ∀ k, segmentPair (hexSide p k) ∈ U ∧ segmentPair (hexSide p k) ∉ E ↔
      after k ∧ ¬ before k)
    (hl : ∀ k, segmentPair (hexLeg p k) ∈ E ↔ leg k) :
    pairEuler U = pairEuler E - (Finset.univ.filter fun k => after k ∧ ¬ before k).card +
      (Finset.univ.filter fun k =>
        (after (k - 1) ∨ after k) ∧ ¬ (before (k - 1) ∨ before k ∨ leg k)).card := by
  have hside : ∀ k, hexPoint p k ∈ segmentPair (hexSide p k) ∧
      hexPoint p (k + 1) ∈ segmentPair (hexSide p k) ∧ ∀ x ∈ segmentPair (hexSide p k),
        x = hexPoint p k ∨ x = hexPoint p (k + 1) := fun k => by
    rcases hexSide_ends p k with ⟨-, h₀, h₁⟩ | ⟨-, h₀, h₁⟩ <;>
      simp [segmentPair, h₀, h₁, hexPoint, or_comm]
  have hE : ∀ k, hexPoint p k ∈ pairEnds E ↔ before (k - 1) ∨ before k ∨ leg k := fun k => by
    rw [hexPoint, point_mem_pairEnds fun x hx => hU x (hEU hx), segmentsAt_hexCorner]
    simp [hb, hl]
  have h₁ : U \ E = (Finset.univ.filter fun k => after k ∧ ¬ before k).image
      fun k => segmentPair (hexSide p k) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨s, rfl⟩ := hU x hx
      obtain ⟨k, rfl⟩ := exists_hexSide (hout s hx hx')
      exact ⟨k, (ha k).1 ⟨hx, hx'⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact (ha k).2 hk
  have h₂ : pairEnds U \ pairEnds E = (Finset.univ.filter fun k =>
      (after (k - 1) ∨ after k) ∧ ¬ (before (k - 1) ∨ before k ∨ leg k)).image (hexPoint p) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨u, hu, hxu⟩ := mem_pairEnds.1 hx
      have hu' : u ∉ E := fun h => hx' (mem_pairEnds.2 ⟨u, h, hxu⟩)
      obtain ⟨s, rfl⟩ := hU u hu
      obtain ⟨k, rfl⟩ := exists_hexSide (hout s hu hu')
      have hk := ((ha k).1 ⟨hu, hu'⟩).1
      rcases (hside k).2.2 x hxu with rfl | rfl
      · exact ⟨k, ⟨Or.inr hk, fun h => hx' ((hE k).2 h)⟩, rfl⟩
      · exact ⟨k + 1, ⟨Or.inl (by rwa [add_sub_cancel_right]), fun h => hx' ((hE _).2 h)⟩, rfl⟩
    · rintro ⟨k, ⟨hk, hno⟩, rfl⟩
      refine ⟨?_, fun h => hno ((hE k).1 h)⟩
      simp only [not_or] at hno
      rcases hk with hk | hk
      · refine mem_pairEnds.2 ⟨_, ((ha (k - 1)).2 ⟨hk, hno.1⟩).1, ?_⟩
        have := (hside (k - 1)).2.1
        rwa [sub_add_cancel] at this
      · exact mem_pairEnds.2 ⟨_, ((ha k).2 ⟨hk, hno.2.1⟩).1, (hside k).1⟩
  have inj : Function.Injective fun k => segmentPair (hexSide p k) := fun k l e =>
    hexSide_injective p (segmentPair_injective e)
  have c₁ := Finset.card_sdiff_add_card_eq_card hEU
  have c₂ := Finset.card_sdiff_add_card_eq_card (s := pairEnds E) (t := pairEnds U) fun x hx => by
    obtain ⟨u, hu, hxu⟩ := mem_pairEnds.1 hx
    exact mem_pairEnds.2 ⟨u, hEU hu, hxu⟩
  rw [h₁, Finset.card_image_of_injective _ inj] at c₁
  rw [h₂, Finset.card_image_of_injective _ (isConvexFan_hex p).injective] at c₂
  unfold pairEuler
  omega

/-- Whole fans of a step, selected by a condition that is constant on them. -/
theorem filter_fans {n : ℕ} {Γ Γ' : PlaneWeb} {Q : Fin (polygonSize Γ Γ' n) → Prop}
    [DecidablePred Q] {S : Finset (Fin Γ.numEdges)} {S' : Finset (Fin Γ'.numEdges)} {M : Prop}
    [Decidable M]
    (hL : ∀ y, Q (polygonLower Γ Γ' n y) ↔ y.1 ∈ S) (hU : ∀ y, Q (polygonUpper Γ Γ' n y) ↔ y.1 ∈ S')
    (hM : ∀ k, Q (polygonMembrane Γ Γ' k) ↔ M) :
    Finset.univ.filter Q = (S ×ˢ Finset.univ).image (polygonLower Γ Γ' n) ∪
      (S' ×ˢ Finset.univ).image (polygonUpper Γ Γ' n) ∪
        if M then Finset.univ.image (polygonMembrane Γ Γ') else ∅ := by
  have hif : ∀ (R : Prop) [Decidable R], ¬ ((0 : Fin 2) ∈ (if R then {0} else ∅ : Finset (Fin 2)) ↔
      (1 : Fin 2) ∈ (if R then {0} else ∅ : Finset (Fin 2))) ↔ R := fun R _ => by
    by_cases hR : R <;> simp [hR]
  have key := filter_polygonPigments (n := n) (fun e => if e ∈ S then {(0 : Fin 2)} else ∅)
    (fun e => if e ∈ S' then {0} else ∅) (if M then {0} else ∅) 0 1
  simp only [hif, Finset.filter_univ_mem] at key
  rw [← key]
  refine Finset.filter_congr fun t _ => ?_
  rcases polygonTriangle_cases Γ Γ' t with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨k, rfl⟩
  · rw [polygonPigments_lower, hif, hL]
  · rw [polygonPigments_upper, hif, hU]
  · rw [polygonPigments_membrane, hif, hM]

/-- The segments of the web on the surface of `i` with an odd height of `j` on the lower side, as
pairs of ends. -/
noncomputable def oddPairs (H : ℤ × ℤ →₀ ℤ) (h : Fin N → ℤ × ℤ →₀ ℤ) (i j : Fin N) :
    Finset (Sym2 (ℝ × ℝ)) := by
  classical
  exact (Finset.univ.filter fun e : Fin (web H).numEdges => i ∈ familyColouring H h e ∧
    Odd (h j (lowerBrick H (segmentOf H e)))).image fun e => s((web H).tail e, (web H).head e)

/-- A segment belongs to them when it borders on bricks as it should. -/
theorem mem_oddPairs {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) (i j : Fin N) :
    (∀ x ∈ oddPairs H h i j, ∃ s, x = segmentPair s) ∧ ∀ s, segmentPair s ∈ oddPairs H h i j ↔
      IsOddBetween (h i) (h j) (leftBrick s) (rightBrick s) := by
  classical
  unfold oddPairs
  refine ⟨fun x hx => ?_, fun s => ?_⟩
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, web_pair H e⟩
  · rw [isOddBetween_iff hh, Finset.mem_image]
    constructor
    · rintro ⟨e, he, hs⟩
      obtain rfl := segmentPair_injective ((web_pair H e).symm.trans hs)
      have := (Finset.mem_filter.1 he).2
      simpa [familyColouring] using this
    · rintro ⟨h₁, h₂⟩
      obtain ⟨e, rfl⟩ := exists_segmentOf_eq (hh.jump_eq h₁).2
      exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [familyColouring] using h₁, h₂⟩,
        web_pair H e⟩

variable {m : ℕ} {P : Fin 6 → ℝ × ℝ} {ε : ℤ}

open Classical in
/-- The graph of the segments with odd heights changes at a brick only. -/
theorem pairEuler_oddPairs {b a : Fin N → ℤ × ℤ →₀ ℤ} (hb : IsHeightFamily H b)
    (ha : IsHeightFamily H' a) (hP : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev)
    (hoff : ∀ x, ∀ q ≠ p, a x q = b x q) (i j : Fin N) :
    let M := (b i p < a i p ∧ Odd (b j p)) ∨ (a i p < b i p ∧ Odd (a j p))
    (if M then 1 else 0) + pairEuler (oddPairs H b i j ∪ oddPairs H' a i j ∪
        if M then polygonSides P else ∅) =
      pairEuler (oddPairs H b i j) + oddStepEuler p (b i) (b j) (a i) (a j) := by
  intro M
  obtain ⟨sb, cb⟩ := mem_oddPairs hb i j
  obtain ⟨sa, ca⟩ := mem_oddPairs ha i j
  have hsides := segmentPair_mem_iff hP
  have hout : ∀ s, ¬ (leftBrick s = p ∨ rightBrick s = p) →
      (IsOddBetween (a i) (a j) (leftBrick s) (rightBrick s) ↔
        IsOddBetween (b i) (b j) (leftBrick s) (rightBrick s)) := fun s hs => by
    rw [not_or] at hs
    simp only [IsOddBetween, hoff _ _ hs.1, hoff _ _ hs.2]
  have hside : ∀ (g f : ℤ × ℤ →₀ ℤ) k, IsOddBetween g f (leftBrick (hexSide p k))
      (rightBrick (hexSide p k)) ↔ IsOddBetween g f p (hexNeighbour p k) := fun g f k => by
    rcases (hexSide_hexLeg_bricks p k).1 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
    exact isOddBetween_comm _ _ _ _
  have hleg : ∀ (g f : ℤ × ℤ →₀ ℤ) k, IsOddBetween g f (leftBrick (hexLeg p k))
      (rightBrick (hexLeg p k)) ↔ IsOddBetween g f (hexNeighbour p (k - 1)) (hexNeighbour p k) :=
    fun g f k => by
      rcases (hexSide_hexLeg_bricks p k).2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
      exact isOddBetween_comm _ _ _ _
  have hmem : ∀ s, segmentPair s ∈ oddPairs H b i j ∪ oddPairs H' a i j ∪
      (if M then polygonSides P else ∅) ↔ IsOddBetween (b i) (b j) (leftBrick s) (rightBrick s) ∨
        IsOddBetween (a i) (a j) (leftBrick s) (rightBrick s) ∨
          (M ∧ (leftBrick s = p ∨ rightBrick s = p)) := fun s => by
    rw [Finset.mem_union, Finset.mem_union, cb, ca, ← hsides s, or_assoc]
    by_cases hM : M <;> simp [hM]
  rw [pairEuler_eq_add (p := p) (E := oddPairs H b i j)
    (before := fun k => IsOddBetween (b i) (b j) p (hexNeighbour p k))
    (after := fun k => M ∨ IsOddBetween (a i) (a j) p (hexNeighbour p k))
    (leg := fun k => IsOddBetween (b i) (b j) (hexNeighbour p (k - 1)) (hexNeighbour p k))
    (Finset.subset_union_left.trans Finset.subset_union_left) (fun x hx => ?_) (fun s h₁ h₂ => ?_)
    (fun k => (cb _).trans (hside _ _ k)) (fun k => ?_) fun k => (cb _).trans (hleg _ _ k)]
  · have ring' : ∀ u v w x : ℤ, u + (v - w + x) = v + (u - w + x) := by intros; ring
    rw [ring', oddStepEuler]
    congr!
  · rcases Finset.mem_union.1 hx with hx | hx
    · exact (Finset.mem_union.1 hx).elim (sb x) (sa x)
    · split_ifs at hx
      · rw [polygonSides_hex hP] at hx
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨_, rfl⟩
      · simp at hx
  · by_contra hs
    have := (hmem s).1 h₁
    rw [hout s hs, ← cb] at this
    tauto
  · rw [hmem, cb, hside, hside]
    have := (hsides (hexSide p k)).1 (by rw [polygonSides_hex hP]; simp)
    tauto

open Classical in
/-- The triangles of a coloured step on the surface of `i` with an odd height of `j` on the lower
side. -/
theorem eulerChar_odd_fans {b : HeightFamily H N} {a : HeightFamily H' N}
    (h : IsPolygonStep (web H) (web H') m P (hexCentre p))
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (hε : (P = hexPoint p ∧ ε = 1) ∨ (P = hexPoint p ∘ Fin.rev ∧ ε = -1))
    (hH : H' = H + single p (ε * m)) {c : Colouring N h.foam}
    (hb : (FoamBetween.polygonStep h D).bottomPigments c = familyColouring H b.1)
    (ha : (FoamBetween.polygonStep h D).topPigments c = familyColouring H' a.1) (i j : Fin N) :
    eulerChar (polygonVertex (web H) (web H') P (hexCentre p)) (Finset.univ.filter fun t =>
        i ∈ c.pigments t ∧ Odd (stepHeight H H' p (b.1 j) (a.1 j) t)) =
      pairEuler (oddPairs H b.1 i j) + oddStepEuler p (b.1 i) (b.1 j) (a.1 i) (a.1 j) := by
  obtain ⟨hS, hab⟩ := moved_of_step h D hε hb ha
  have hpig := h.pigments_eq D c
  have hm : (0 : ℤ) < m := by exact_mod_cast h.pos
  obtain ⟨-, hHp, hip⟩ := step_apply hH hab i
  refine (congrArg (eulerChar _) (filter_fans
    (Q := fun t => i ∈ c.pigments t ∧ Odd (stepHeight H H' p (b.1 j) (a.1 j) t))
    (S := Finset.univ.filter fun e => i ∈ familyColouring H b.1 e ∧
      Odd (b.1 j (lowerBrick H (segmentOf H e))))
    (S' := Finset.univ.filter fun e => i ∈ familyColouring H' a.1 e ∧
      Odd (a.1 j (lowerBrick H' (segmentOf H' e))))
    (M := (b.1 i p < a.1 i p ∧ Odd (b.1 j p)) ∨ (a.1 i p < b.1 i p ∧ Odd (a.1 j p)))
    (fun y => by
      rw [hpig, polygonPigments_lower, congrFun hb y.1, stepHeight_lower, Finset.mem_filter,
        and_iff_right (Finset.mem_univ _)])
    (fun y => by
      rw [hpig, polygonPigments_upper, congrFun ha y.1, stepHeight_upper, Finset.mem_filter,
        and_iff_right (Finset.mem_univ _)])
    (fun k => by
      rw [hpig, polygonPigments_membrane, stepHeight_membrane, hS, Finset.mem_filter,
        and_iff_right (Finset.mem_univ _)]
      rcases hε with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · rw [if_pos (by omega)]
        by_cases hi : a.1 i p = b.1 i p
        · simp [hi]
        · rw [if_pos hi] at hip
          have : b.1 i p < a.1 i p := by omega
          simp [hi, this, this.not_gt]
      · rw [if_neg (by omega)]
        by_cases hi : a.1 i p = b.1 i p
        · simp [hi]
        · rw [if_pos hi] at hip
          have : a.1 i p < b.1 i p := by omega
          simp [hi, this, this.not_gt]))).trans ?_
  refine (eulerChar_polygonFans h.toFlowStep.isFanTriangulation _ _ _).trans ?_
  refine Eq.trans ?_ (pairEuler_oddPairs b.2 a.2 (hε.imp And.left And.left) (P := P) (p := p)
      (fun x q hq => ((step_apply hH hab x).1 q hq).2) i j)
  rfl

/-- **Heights in a coloured step at a brick.**  There are heights of the surface of `j` on the lower
sides of the triangles that are those of the two families over the webs.  The part of the surface of
`i` on which they are odd has the Euler characteristic of its bottom edges and the change at the
brick. -/
theorem exists_heights_step {b : HeightFamily H N} {a : HeightFamily H' N}
    (h : IsPolygonStep (web H) (web H') m P (hexCentre p))
    (D : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
    (hε : (P = hexPoint p ∧ ε = 1) ∨ (P = hexPoint p ∘ Fin.rev ∧ ε = -1))
    (hH : H' = H + single p (ε * m))
    {c : Colouring N (FoamBetween.polygonStep h D).toFoam}
    (hb : (FoamBetween.polygonStep h D).bottomPigments c = familyColouring H b.1)
    (ha : (FoamBetween.polygonStep h D).topPigments c = familyColouring H' a.1) (j : Fin N) :
    ∃ η : Fin (FoamBetween.polygonStep h D).numTriangles → ℤ, c.IsLowerHeight j η ∧
      (∀ e, η ((FoamBetween.polygonStep h D).bottomSide e).1 =
        b.1 j (lowerBrick H (segmentOf H e))) ∧
      (∀ e, η ((FoamBetween.polygonStep h D).topSide e).1 =
        a.1 j (lowerBrick H' (segmentOf H' e))) ∧
      ∀ i, eulerChar (FoamBetween.polygonStep h D).vertex
          ((c.monochrome i).filter fun t => Odd (η t)) =
        (web H).eulerOf (Finset.univ.filter fun e =>
            i ∈ (FoamBetween.polygonStep h D).bottomPigments c e ∧
              Odd (η ((FoamBetween.polygonStep h D).bottomSide e).1)) +
          oddStepEuler p (b.1 i) (b.1 j) (a.1 i) (a.1 j) := by
  classical
  have hbot := stepHeight_bottomSide h D (b.1 j) (a.1 j)
  refine ⟨stepHeight H H' p (b.1 j) (a.1 j), isLowerHeight_step h D hε hH hb ha j, hbot,
    stepHeight_topSide h D _ _, fun i => ?_⟩
  refine Eq.trans (congrArg (eulerChar _) (Finset.ext fun t => ?_))
    ((eulerChar_odd_fans h D hε hH hb ha i j).trans ?_)
  · have hm : t ∈ c.monochrome i ↔ i ∈ c.pigments t :=
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨h₁, h₂⟩ := (@Finset.mem_filter _ _ (_) _ _).1 ht
      exact (@Finset.mem_filter _ _ (_) _ _).2 ⟨@Finset.mem_univ _ (_) _, hm.1 h₁, h₂⟩
    · obtain ⟨-, h₁, h₂⟩ := (@Finset.mem_filter _ _ (_) _ _).1 ht
      exact (@Finset.mem_filter _ _ (_) _ _).2 ⟨hm.2 h₁, h₂⟩
  · refine congrArg (· + _) ?_
    simp only [hbot, hb]
    rw [PlaneWeb.eulerOf, pairEuler, oddPairs, PlaneWeb.pairEnds_image,
      Finset.card_image_of_injective _ fun e e' he => (web H).eq_of_ends he]

end Brick

end GlFoam
