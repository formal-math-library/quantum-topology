/-
Changing the height of one brick is a polygon step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebResidue
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepSymm
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The hexagon of a brick

Raising the height of one brick by `m` adds a flow `m` anticlockwise round the hexagon of the
brick, so the webs before and after differ by a polygon step.

## Main definitions

* `GlFoam.Brick.hexPoint`, `GlFoam.Brick.hexCentre`: the corners of a brick, anticlockwise from
  the bottom left one, and its centre.
* `GlFoam.Brick.hexSide`: the segments between successive corners.

## Main results

* `GlFoam.Brick.netFlow_web`: the flow of a brick web between two points.
* `GlFoam.Brick.isPolygonStep_raise`, `GlFoam.Brick.isPolygonStep_lower`: the steps.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)

/-- The six corners of a brick, anticlockwise from the bottom left one. -/
def hexCorner (p : ℤ × ℤ) : Fin 6 → ℤ × ℤ :=
  ![(p.1, p.1 + 2 * p.2 - 1), (p.1 + 1, p.1 + 2 * p.2 - 1), (p.1 + 1, p.1 + 2 * p.2),
    (p.1 + 1, p.1 + 2 * p.2 + 1), (p.1, p.1 + 2 * p.2 + 1), (p.1, p.1 + 2 * p.2)]

/-- The corners of a brick in the plane. -/
def hexPoint (p : ℤ × ℤ) (k : Fin 6) : ℝ × ℝ := point (hexCorner p k)

/-- The centre of a brick. -/
noncomputable def hexCentre (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ) + 1 / 2, ((p.1 + 2 * p.2 : ℤ) : ℝ))

/-- The segment between two successive corners of a brick. -/
def hexSide (p : ℤ × ℤ) : Fin 6 → Segment :=
  ![(p, 0), ((p.1 + 1, p.2 - 1), 2), ((p.1 + 1, p.2), 1), ((p.1, p.2 + 1), 0), (p, 2), (p, 1)]

/-- A side runs from one corner to the next exactly when the brick is on its left. -/
theorem hexSide_ends (p : ℤ × ℤ) (k : Fin 6) :
    (leftBrick (hexSide p k) = p ∧ start (hexSide p k) = hexCorner p k ∧
        finish (hexSide p k) = hexCorner p (k + 1)) ∨
      (rightBrick (hexSide p k) = p ∧ start (hexSide p k) = hexCorner p (k + 1) ∧
        finish (hexSide p k) = hexCorner p k) := by
  fin_cases k <;> simp [hexSide, hexCorner, leftBrick, rightBrick, start, finish, Prod.ext_iff] <;>
    omega

/-- The sides of a brick differ. -/
theorem hexSide_injective (p : ℤ × ℤ) : Function.Injective (hexSide p) := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp [hexSide, Prod.ext_iff] at h ⊢

/-- The segments at a brick are its sides. -/
theorem exists_hexSide {p : ℤ × ℤ} {s : Segment} (h : leftBrick s = p ∨ rightBrick s = p) :
    ∃ k, hexSide p k = s := by
  rcases segment_at_brick h with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨5, rfl⟩, ⟨4, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]

open Classical in
/-- The flow of a brick web from one point straight to another, summed over any finite set of
segments that holds those present. -/
theorem netFlow_web (H : ℤ × ℤ →₀ ℤ) {S : Finset Segment} (hS : segments H ⊆ S) (a b : ℝ × ℝ) :
    (web H).netFlow a b = ∑ s ∈ S, jump H s *
      ((if point (start s) = a ∧ point (finish s) = b then 1 else 0) -
        if point (start s) = b ∧ point (finish s) = a then 1 else 0) := by
  rw [← Finset.sum_subset hS fun s _ hs => by simp [not_not.1 (mt mem_segments.2 hs)],
    ← sum_segmentOf, PlaneWeb.netFlow, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [web, source, target]
  rcases Int.natAbs_eq (jump H (segmentOf H e)) with hj | hj <;>
    by_cases h : 0 < jump H (segmentOf H e) <;>
    simp only [h, if_true, if_false] <;>
    generalize (jump H (segmentOf H e)).natAbs = n at hj ⊢ <;>
    rw [hj] at h ⊢ <;> split_ifs <;> first | (push_cast; linarith) | tauto

/-- An end of a segment of either of two brick webs. -/
theorem exists_union_ends (H H' : ℤ × ℤ →₀ ℤ)
    (x : Fin (web H).numEdges ⊕ Fin (web H').numEdges) :
    ∃ s, (unionTail (web H) (web H') x = point (start s) ∧
        unionHead (web H) (web H') x = point (finish s)) ∨
      (unionTail (web H) (web H') x = point (finish s) ∧
        unionHead (web H) (web H') x = point (start s)) := by
  rcases x with e | e
  · refine ⟨segmentOf H e, ?_⟩
    show (point (source H (segmentOf H e)) = _ ∧ point (target H (segmentOf H e)) = _) ∨
      (point (source H (segmentOf H e)) = _ ∧ point (target H (segmentOf H e)) = _)
    unfold source target
    split_ifs <;> tauto
  · refine ⟨segmentOf H' e, ?_⟩
    show (point (source H' (segmentOf H' e)) = _ ∧ point (target H' (segmentOf H' e)) = _) ∨
      (point (source H' (segmentOf H' e)) = _ ∧ point (target H' (segmentOf H' e)) = _)
    unfold source target
    split_ifs <;> tauto

/-- A point of a brick that lies on a segment which is no side of it is a common corner. -/
theorem mem_corner_of_mem_brick {p : ℤ × ℤ} {s : Segment} (hs : ∀ k, hexSide p k ≠ s) {z : ℝ × ℝ}
    (hz : z ∈ convexHull ℝ (Set.range (hexPoint p)))
    (hz' : z ∈ segment ℝ (point (start s)) (point (finish s))) :
    ∃ k, z = hexPoint p k ∧ (z = point (start s) ∨ z = point (finish s)) := by
  have hbox : z ∈ Set.Icc ((p.1 : ℝ)) (p.1 + 1 : ℤ) ×ˢ
      Set.Icc (((p.1 + 2 * p.2 - 1 : ℤ) : ℝ)) ((p.1 + 2 * p.2 + 1 : ℤ) : ℝ) := by
    refine convexHull_min ?_ ((convex_Icc _ _).prod (convex_Icc _ _)) hz
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [hexPoint, hexCorner, point] <;> linarith
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hbox
  obtain ⟨⟨h₁', h₂'⟩, h₃', h₄'⟩ := mem_segment_bounds hz'
  have hx : p.1 ≤ (finish s).1 ∧ (start s).1 ≤ p.1 + 1 :=
    ⟨Int.cast_le.1 (h₁.trans h₂'), Int.cast_le.1 (h₁'.trans h₂)⟩
  have hy : p.1 + 2 * p.2 - 1 ≤ (finish s).2 ∧ (start s).2 ≤ p.1 + 2 * p.2 + 1 :=
    ⟨Int.cast_le.1 (h₃.trans h₄'), Int.cast_le.1 (h₃'.trans h₄)⟩
  have key : max p.1 (start s).1 = min (p.1 + 1) (finish s).1 ∧
      max (p.1 + 2 * p.2 - 1) (start s).2 = min (p.1 + 2 * p.2 + 1) (finish s).2 := by
    obtain ⟨i, j⟩ := p
    obtain ⟨⟨i', j'⟩, l⟩ := s
    have h0 := hs 0
    have h1 := hs 1
    have h2 := hs 2
    have h3 := hs 3
    have h4 := hs 4
    have h5 := hs 5
    fin_cases l <;>
      simp [start, finish, hexSide, Prod.ext_iff] at hx hy h0 h1 h2 h3 h4 h5 ⊢ <;> omega
  obtain ⟨c, hc, hc₁, hc₂⟩ : ∃ c, z = point c ∧
      (p.1 ≤ c.1 ∧ c.1 ≤ p.1 + 1) ∧ p.1 + 2 * p.2 - 1 ≤ c.2 ∧ c.2 ≤ p.1 + 2 * p.2 + 1 := by
    refine ⟨(max p.1 (start s).1, max (p.1 + 2 * p.2 - 1) (start s).2), Prod.ext ?_ ?_, ?_, ?_⟩
    · simp only [point]
      apply le_antisymm
      · rw [key.1, Int.cast_min]; exact le_min h₂ h₂'
      · rw [Int.cast_max]; exact max_le h₁ h₁'
    · simp only [point]
      apply le_antisymm
      · rw [key.2, Int.cast_min]; exact le_min h₄ h₄'
      · rw [Int.cast_max]; exact max_le h₃ h₃'
    · omega
    · omega
  subst hc
  obtain ⟨k, rfl⟩ : ∃ k, hexCorner p k = c := by
    obtain ⟨x, y⟩ := c
    obtain rfl | rfl : x = p.1 ∨ x = p.1 + 1 := by simp only at hc₁; omega
    · obtain rfl | rfl | rfl : y = p.1 + 2 * p.2 - 1 ∨ y = p.1 + 2 * p.2 ∨
          y = p.1 + 2 * p.2 + 1 := by simp only at hc₂; omega
      exacts [⟨0, rfl⟩, ⟨5, rfl⟩, ⟨4, rfl⟩]
    · obtain rfl | rfl | rfl : y = p.1 + 2 * p.2 - 1 ∨ y = p.1 + 2 * p.2 ∨
          y = p.1 + 2 * p.2 + 1 := by simp only at hc₂; omega
      exacts [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  exact ⟨k, rfl, (eq_end_of_point_mem hz').imp (congrArg point) (congrArg point)⟩

/-- A brick is a convex hexagon with two straight angles. -/
theorem isConvexFan_hex (p : ℤ × ℤ) : IsConvexFan (hexPoint p) (hexCentre p) 1 := by
  refine ⟨fun j => ?_, fun j k => ?_, point_injective.comp ?_⟩
  · fin_cases j <;> simp [hexPoint, hexCorner, hexCentre, point, det2] <;> norm_num
  · fin_cases j <;> fin_cases k <;> simp [hexPoint, hexCorner, point, det2]
  · intro j k h
    fin_cases j <;> fin_cases k <;> simp [hexCorner, Prod.ext_iff] at h ⊢ <;> omega

/-- Raising a brick by `m` is a step of `m` anticlockwise round it. -/
theorem isPolygonStep_raise (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) {m : ℕ} (hm : 0 < m) :
    IsPolygonStep (web H) (web (H + single p (m : ℤ))) m (hexPoint p) (hexCentre p) := by
  classical
  have hends := exists_union_ends H (H + single p (m : ℤ))
  refine ⟨hm, ⟨1, isConvexFan_hex p⟩, fun a b => ?_, fun x y => ?_, fun x => ?_, fun v => ?_⟩
  · set S := segments H ∪ segments (H + single p (m : ℤ)) ∪ Finset.univ.image (hexSide p)
    rw [netFlow_web _ (S := S) (fun s hs => Finset.mem_union_left _ (Finset.mem_union_right _ hs)),
      netFlow_web H (S := S) (fun s hs => Finset.mem_union_left _ (Finset.mem_union_left _ hs)),
      ← sub_eq_iff_eq_add',
      ← Finset.sum_sub_distrib, Finset.card_filter, Finset.card_filter, Nat.cast_sum,
      Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [← Finset.sum_subset (s₁ := Finset.univ.image (hexSide p)) (fun s hs => by simp [S, hs])
      fun s _ hs => ?_, Finset.sum_image fun k _ l _ h => hexSide_injective p h]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have eA : ∀ l, point (hexCorner p l) = hexPoint p l := fun _ => rfl
      rw [← sub_mul, jump_add, add_sub_cancel_left]
      rcases hexSide_ends p k with ⟨h, h₀, h₁⟩ | ⟨h, h₀, h₁⟩
      · rw [(jump_single_self _ _).1 h, h₀, h₁]
        simp only [eA]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      · rw [(jump_single_self _ _).2 h, h₀, h₁]
        simp only [eA, and_comm (a := hexPoint p (k + 1) = _)]
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        ring
    · have hs' : leftBrick s ≠ p ∧ rightBrick s ≠ p := not_or.1 fun h => hs (by
        obtain ⟨k, rfl⟩ := exists_hexSide h
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k))
      simp [jump_single_of_ne hs'.1 hs'.2]
  · obtain ⟨s, hs⟩ := hends x
    obtain ⟨t, ht⟩ := hends y
    by_cases hst : s = t
    · subst hst
      left
      rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases ht with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;>
        simp only [h₁, h₂, h₃, h₄, Set.pair_comm (point (finish s))]
    · right
      have h := segment_inter hst
      rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases ht with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;>
        simpa only [h₁, h₂, h₃, h₄, segment_symm ℝ (point (finish s)),
          segment_symm ℝ (point (finish t)), Set.pair_comm (point (finish s)),
          Set.pair_comm (point (finish t))] using h
  · obtain ⟨s, hs⟩ := hends x
    have hset : ({unionTail (web H) (web (H + single p (m : ℤ))) x,
        unionHead (web H) (web (H + single p (m : ℤ))) x} : Set (ℝ × ℝ)) =
          {point (start s), point (finish s)} ∧
        segment ℝ (unionTail (web H) (web (H + single p (m : ℤ))) x)
          (unionHead (web H) (web (H + single p (m : ℤ))) x) =
          segment ℝ (point (start s)) (point (finish s)) := by
      rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · simp [h₁, h₂]
      · simp [h₁, h₂, segment_symm ℝ (point (finish s)), Set.pair_comm (point (finish s))]
    rw [hset.1, hset.2]
    by_cases hk : ∃ k, hexSide p k = s
    · obtain ⟨k, rfl⟩ := hk
      refine Or.inl ⟨k, ?_⟩
      rcases hexSide_ends p k with ⟨-, h₀, h₁⟩ | ⟨-, h₀, h₁⟩
      · simp [h₀, h₁, hexPoint]
      · simp [h₀, h₁, hexPoint, Set.pair_comm]
    · refine Or.inr fun z hz => ?_
      obtain ⟨k, hk', he⟩ := mem_corner_of_mem_brick (not_exists.1 hk) hz.1 hz.2
      exact ⟨⟨k, hk'.symm⟩, by simpa using he⟩
  · by_cases hv : ∃ c, v = point c
    · obtain ⟨c, rfl⟩ := hv
      refine le_trans (Set.ncard_le_ncard
        (t := ↑((segmentsAt c).image fun s => point (if start s = c then finish s else start s)))
        ?_ (Finset.finite_toSet _)) ?_
      · rintro q ⟨x, hx⟩
        obtain ⟨s, hs⟩ := hends x
        have hne := start_ne_finish s
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨s, ?_, ?_⟩)
        · refine mem_segmentsAt.2 ?_
          rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
            simp only [h₁, h₂, point_injective.eq_iff] at e₁ e₂ <;> tauto
        · rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
            simp only [h₁, h₂] at e₁ e₂ <;> subst q <;>
            simp_all [point_injective.eq_iff]
      · rw [Set.ncard_coe_finset]
        refine Finset.card_image_le.trans ?_
        unfold segmentsAt
        split_ifs <;> exact Finset.card_le_three
    · refine le_of_eq_of_le ?_ (Nat.zero_le 3)
      convert Set.ncard_empty (ℝ × ℝ)
      refine Set.eq_empty_iff_forall_notMem.2 fun q ⟨x, hx⟩ => hv ?_
      obtain ⟨s, hs⟩ := hends x
      rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
        simp only [h₁, h₂] at e₁ e₂ <;> exact ⟨_, by first | exact e₁.symm | exact e₂.symm⟩

/-- Lowering a brick by `m` is a step of `m` clockwise round it. -/
theorem isPolygonStep_lower (H : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) {m : ℕ} (hm : 0 < m) :
    IsPolygonStep (web H) (web (H + single p (-(m : ℤ)))) m (hexPoint p ∘ Fin.rev)
      (hexCentre p) := by
  have h := (isPolygonStep_raise (H + single p (-(m : ℤ))) p hm).symm
  rwa [add_assoc, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, add_zero] at h

end Brick

end GlFoam
