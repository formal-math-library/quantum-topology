/-
The degree of a colouring of a brick web as a sum over corners.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebColouring
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.NormNum

/-!
# The degree of a colouring of a brick web

For two pigments `a` and `b` the curves of a colouring are the level lines of `g = h a - h b`, with
the higher side on the left.  On the grid a level line passes the angle `0` to the left only at the
bottom left corner of a brick that is higher than the two others there, and to the right only at
the middle of a left side where the lower left brick is lower than the two others.

## Main definitions

* `GlFoam.Brick.cornerTurn`, `GlFoam.Brick.turning`: the count at the corners of a brick, and its
  sum.
* `GlFoam.Brick.familyDegree`: the degree of a family of heights.

## Main results

* `GlFoam.Brick.bichromeRotation_familyColouring`: the rotation number of two pigments.
* `GlFoam.Brick.moyEvaluation_web`: the evaluation of a brick web as a sum over families.
-/

namespace GlFoam

namespace Brick

/-- The signed passages of the angle `0` at the two corners of a brick on its left lower side. -/
def cornerTurn (g : ℤ × ℤ →₀ ℤ) (p : ℤ × ℤ) : ℤ :=
  (if g (p.1, p.2 - 1) < g p ∧ g (p.1 - 1, p.2) < g p then 1 else 0) -
    if g (p.1 - 1, p.2) < g p ∧ g (p.1 - 1, p.2) < g (p.1 - 1, p.2 + 1) then 1 else 0

/-- The rotation number of the level lines of a height. -/
noncomputable def turning (g : ℤ × ℤ →₀ ℤ) : ℤ := ∑ᶠ p, cornerTurn g p

/-- The degree of a family of heights. -/
noncomputable def familyDegree {N : ℕ} (h : Fin N → ℤ × ℤ →₀ ℤ) : ℤ :=
  ∑ a, ∑ b, if a < b then turning (h a - h b) else 0

/-- The count at a brick depends only on four values of the height. -/
theorem cornerTurn_congr {g g' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} (h₀ : g p = g' p)
    (h₁ : g (p.1, p.2 - 1) = g' (p.1, p.2 - 1)) (h₂ : g (p.1 - 1, p.2) = g' (p.1 - 1, p.2))
    (h₃ : g (p.1 - 1, p.2 + 1) = g' (p.1 - 1, p.2 + 1)) : cornerTurn g p = cornerTurn g' p := by
  simp only [cornerTurn, h₀, h₁, h₂, h₃]

/-- The corners of a brick count only near the support of the height. -/
theorem support_cornerTurn_subset (g : ℤ × ℤ →₀ ℤ) :
    Function.support (cornerTurn g) ⊆ ↑(g.support.biUnion fun p =>
      ({p, (p.1, p.2 + 1), (p.1 + 1, p.2), (p.1 + 1, p.2 - 1)} : Finset (ℤ × ℤ))) := by
  rintro ⟨i, j⟩ hp
  by_contra hc
  simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finsupp.mem_support_iff,
    not_exists, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have h0 : g (i, j) = 0 := by_contra fun h => (hc _ h).1 rfl
  have h1 : g (i, j - 1) = 0 := by_contra fun h => (hc _ h).2.1 (by simp)
  have h2 : g (i - 1, j) = 0 := by_contra fun h => (hc _ h).2.2.1 (by simp)
  have h3 : g (i - 1, j + 1) = 0 := by_contra fun h => (hc _ h).2.2.2 (by simp)
  exact hp (by simp [cornerTurn, h0, h1, h2, h3])

/-- The corners that count are finitely many. -/
theorem hasFiniteSupport_cornerTurn (g : ℤ × ℤ →₀ ℤ) :
    (Function.support (cornerTurn g)).Finite :=
  (Finset.finite_toSet _).subset (support_cornerTurn_subset g)

/-- The rotation numbers of two heights differ by the counts at the bricks near their difference. -/
theorem turning_sub_eq_sum {g g' : ℤ × ℤ →₀ ℤ} {S : Finset (ℤ × ℤ)}
    (h : ∀ p, p ∉ S → cornerTurn g p = cornerTurn g' p) :
    turning g - turning g' = ∑ p ∈ S, (cornerTurn g p - cornerTurn g' p) := by
  rw [turning, turning,
    ← finsum_sub_distrib (hasFiniteSupport_cornerTurn g) (hasFiniteSupport_cornerTurn g')]
  refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
  by_contra hS
  exact hp (sub_eq_zero.2 (h p hS))

open Classical in
/-- The passages between the curve pieces of a height that meet at a grid point. -/
noncomputable def turnAt (g : ℤ × ℤ →₀ ℤ) (c : ℤ × ℤ) : ℤ :=
  ∑ s ∈ segmentsAt c, ∑ t ∈ segmentsAt c,
    if jump g s ≠ 0 ∧ jump g t ≠ 0 ∧ s ≠ t ∧ target g s = c ∧ source g t = c then
      passage (point (target g s) - point (source g s)) (point (target g t) - point (source g t))
    else 0

/-- The direction of a segment of the web of a height. -/
theorem target_sub_source (g : ℤ × ℤ →₀ ℤ) (s : Segment) :
    point (target g s) - point (source g s) =
      if 0 < jump g s then (if s.2 = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1))
      else (if s.2 = 0 then ((-1 : ℝ), (0 : ℝ)) else (0, -1)) := by
  obtain ⟨p, k⟩ := s
  unfold target source
  by_cases h : 0 < jump g (p, k) <;> simp only [h, if_true, if_false] <;>
    fin_cases k <;> simp [start, finish, point]

/-- The two grid points on the left lower side of a brick are all grid points. -/
theorem bijective_corner : Function.Bijective (fun x : (ℤ × ℤ) × Bool =>
    if x.2 then (x.1.1, x.1.1 + 2 * x.1.2) else (x.1.1, x.1.1 + 2 * x.1.2 - 1)) := by
  refine ⟨?_, fun c => ?_⟩
  · rintro ⟨⟨i, j⟩, b⟩ ⟨⟨i', j'⟩, b'⟩ h
    cases b <;> cases b' <;> simp [Prod.ext_iff] at h ⊢ <;> omega
  · obtain ⟨x, y⟩ := c
    by_cases h : 2 ∣ y - x
    · exact ⟨((x, (y - x) / 2), true), by simp; omega⟩
    · exact ⟨((x, (y - x + 1) / 2), false), by simp; omega⟩

/-- The values of the passages between pieces along the grid that are used at a corner. -/
theorem passage_axes :
    passage ((1 : ℝ), (0 : ℝ)) (0, 1) = 0 ∧ passage ((1 : ℝ), (0 : ℝ)) (0, -1) = -1 ∧
    passage ((-1 : ℝ), (0 : ℝ)) (0, 1) = 0 ∧ passage ((-1 : ℝ), (0 : ℝ)) (0, -1) = 0 ∧
    passage ((0 : ℝ), (1 : ℝ)) (1, 0) = 0 ∧ passage ((0 : ℝ), (-1 : ℝ)) (1, 0) = 1 ∧
    passage ((0 : ℝ), (1 : ℝ)) (-1, 0) = 0 ∧ passage ((0 : ℝ), (1 : ℝ)) (0, 1) = 0 ∧
    passage ((0 : ℝ), (-1 : ℝ)) (0, -1) = 0 ∧ passage ((0 : ℝ), (-1 : ℝ)) (-1, 0) = 0 := by
  norm_num [passage, PointsDown, planeCross]

/-- The passages at the bottom left corner of a brick. -/
theorem turnAt_bottom {g : ℤ × ℤ →₀ ℤ} (hg : ∀ s, (jump g s).natAbs ≤ 1) (i j : ℤ) :
    turnAt g (i, i + 2 * j - 1) = if g (i, j - 1) < g (i, j) ∧ g (i - 1, j) < g (i, j) then 1
      else 0 := by
  have h : ¬ 2 ∣ i + 2 * j - 1 - i := by omega
  have h' : (i + 2 * j - 1 - i + 1) / 2 = j := by omega
  set x := jump g ((i, j), 0) with hx
  set y := jump g ((i, j), 1) with hy
  set z := jump g ((i, j - 1), 2) with hz
  have hxyz : z = x + y ∧ (g (i, j - 1) < g (i, j) ↔ 0 < x) ∧
      (g (i - 1, j) < g (i, j) ↔ y < 0) := by
    simp [hx, hy, hz, jump, leftBrick, rightBrick]
  have t₀ : target g ((i, j), 0) = (i, i + 2 * j - 1) ↔ ¬ 0 < x := by
    unfold target; split_ifs with e <;> simp [start, finish] at e ⊢ <;> omega
  have s₀ : source g ((i, j), 0) = (i, i + 2 * j - 1) ↔ 0 < x := by
    unfold source; split_ifs with e <;> simp [start, finish] at e ⊢ <;> omega
  have t₁ : target g ((i, j), 1) = (i, i + 2 * j - 1) ↔ ¬ 0 < y := by
    unfold target; split_ifs with e <;> simp [start, finish] at e ⊢ <;> omega
  have s₁ : source g ((i, j), 1) = (i, i + 2 * j - 1) ↔ 0 < y := by
    unfold source; split_ifs with e <;> simp [start, finish] at e ⊢ <;> omega
  have t₂ : target g ((i, j - 1), 2) = (i, i + 2 * j - 1) ↔ 0 < z := by
    unfold target; split_ifs with e <;> simp [start, finish] at e ⊢ <;> omega
  have s₂ : source g ((i, j - 1), 2) = (i, i + 2 * j - 1) ↔ ¬ 0 < z := by
    unfold source; split_ifs with e <;> simp [start, finish] at e ⊢ <;> omega
  obtain ⟨hzz, c₁, c₂⟩ := hxyz
  simp only [turnAt, segmentsAt, h, if_false, h', Finset.sum_insert, Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false, or_false,
    not_false_iff, target_sub_source, ne_eq, true_and, not_true_eq_false, false_and, if_true,
    ← hx, ← hy, ← hz, t₀, s₀, t₁, s₁, t₂, s₂, c₁, c₂]
  have h0 : x.natAbs ≤ 1 := hg _
  have h1 : y.natAbs ≤ 1 := hg _
  have h2 : z.natAbs ≤ 1 := hg _
  obtain e | e | e : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  all_goals obtain f | f | f : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  all_goals first
    | omega
    | simp [e, f, hzz, passage_axes]

/-- The passages at the middle of the left side of a brick. -/
theorem turnAt_middle {g : ℤ × ℤ →₀ ℤ} (hg : ∀ s, (jump g s).natAbs ≤ 1) (i j : ℤ) :
    turnAt g (i, i + 2 * j) = -if g (i - 1, j) < g (i, j) ∧ g (i - 1, j) < g (i - 1, j + 1) then 1
      else 0 := by
  have h : 2 ∣ i + 2 * j - i := ⟨j, add_sub_cancel_left _ _⟩
  have h' : (i + 2 * j - i) / 2 = j := by omega
  set x := jump g ((i - 1, j + 1), 0) with hx
  set y := jump g ((i, j), 1) with hy
  set z := jump g ((i, j), 2) with hz
  have hxyz : z = x + y ∧ (g (i - 1, j) < g (i, j) ↔ y < 0) ∧
      (g (i - 1, j) < g (i - 1, j + 1) ↔ 0 < x) := by
    simp [hx, hy, hz, jump, leftBrick, rightBrick]
  have t₀ : target g ((i - 1, j + 1), 0) = (i, i + 2 * j) ↔ 0 < x := by
    unfold target; split_ifs with e <;> simp [start, finish] at e ⊢ <;> omega
  have s₀ : source g ((i - 1, j + 1), 0) = (i, i + 2 * j) ↔ ¬ 0 < x := by
    unfold source; split_ifs with e <;> simp [start, finish] at e ⊢ <;> omega
  have t₁ : target g ((i, j), 1) = (i, i + 2 * j) ↔ 0 < y := by
    unfold target; split_ifs with e <;> simp [start, finish] at e ⊢ <;> omega
  have s₁ : source g ((i, j), 1) = (i, i + 2 * j) ↔ ¬ 0 < y := by
    unfold source; split_ifs with e <;> simp [start, finish] at e ⊢ <;> omega
  have t₂ : target g ((i, j), 2) = (i, i + 2 * j) ↔ ¬ 0 < z := by
    unfold target; split_ifs with e <;> simp [start, finish] at e ⊢ <;> omega
  have s₂ : source g ((i, j), 2) = (i, i + 2 * j) ↔ 0 < z := by
    unfold source; split_ifs with e <;> simp [start, finish] at e ⊢ <;> omega
  obtain ⟨hzz, c₁, c₂⟩ := hxyz
  simp only [turnAt, segmentsAt, h, if_true, h', Finset.sum_insert, Finset.sum_singleton,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.reduceEq, and_false, or_false,
    not_false_iff, target_sub_source, ne_eq, true_and, not_true_eq_false, false_and, if_false,
    ← hx, ← hy, ← hz, t₀, s₀, t₁, s₁, t₂, s₂, c₁, c₂]
  have h0 : x.natAbs ≤ 1 := hg _
  have h1 : y.natAbs ≤ 1 := hg _
  have h2 : z.natAbs ≤ 1 := hg _
  obtain e | e | e : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  all_goals obtain f | f | f : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  all_goals first
    | omega
    | simp [e, f, hzz, passage_axes]

open Classical in
/-- The passages at the ends of the pieces, summed by grid point. -/
theorem sum_passage_eq_turning {g : ℤ × ℤ →₀ ℤ} (hg : ∀ s, (jump g s).natAbs ≤ 1) :
    ∑ s ∈ segments g, ∑ t ∈ segments g, (if s ≠ t ∧ target g s = source g t then
        passage (point (target g s) - point (source g s)) (point (target g t) - point (source g t))
      else 0) = turning g := by
  set C := (segments g).image (target g) with hC
  have hz : ∀ c, c ∉ C → turnAt g c = 0 := fun c hc =>
    Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => if_neg fun h =>
      hc (Finset.mem_image.2 ⟨s, mem_segments.2 h.1, h.2.2.2.1⟩)
  have h1 : ∑ s ∈ segments g, ∑ t ∈ segments g, (if s ≠ t ∧ target g s = source g t then
        passage (point (target g s) - point (source g s)) (point (target g t) - point (source g t))
      else 0) = ∑ c ∈ C, turnAt g c := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := target g)
      fun s hs => Finset.mem_image_of_mem _ hs]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [turnAt, Finset.sum_filter]
    refine (Finset.sum_congr_of_eq_on_inter (fun s _ hs => ?_) (fun s _ hs => ?_)
      fun s hs hs' => ?_).symm
    · refine Finset.sum_eq_zero fun t _ => if_neg fun h => hs ?_
      exact mem_segments.2 h.1
    · split_ifs with h
      · exact absurd (source_or_target.1 (Or.inr h)) hs
      · rfl
    · by_cases h : target g s = c
      · subst h
        rw [if_pos rfl]
        refine Finset.sum_congr_of_eq_on_inter (fun t _ ht => ?_) (fun t _ ht => ?_)
          fun t ht ht' => ?_
        · exact if_neg fun h' => ht (mem_segments.2 h'.2.1)
        · split_ifs with h'
          · exact absurd (source_or_target.1 (Or.inl h'.2.symm)) ht
          · rfl
        · simp [mem_segments.1 hs', mem_segments.1 ht', eq_comm]
      · rw [if_neg h]
        exact Finset.sum_eq_zero fun t _ => if_neg fun h' => h h'.2.2.2.1
  rw [h1, ← finsum_eq_sum_of_support_subset _ fun c hc => by_contra fun h => hc (hz c h),
    ← finsum_comp _ bijective_corner, finsum_curry _ ?_]
  · refine finsum_congr fun ⟨i, j⟩ => ?_
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
    simp only [if_true, if_false, Bool.false_eq_true, turnAt_bottom hg, turnAt_middle hg,
      cornerTurn]
    exact neg_add_eq_sub _ _
  · exact (C.finite_toSet.preimage bijective_corner.1.injOn).subset fun x hx =>
      by_contra fun h => hx (hz _ h)

variable {H : ℤ × ℤ →₀ ℤ} {N : ℕ}

/-- The difference of two pigments changes by at most one. -/
theorem IsHeightFamily.natAbs_jump_sub_le {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h)
    (a b : Fin N) (s : Segment) : (jump (h a - h b) s).natAbs ≤ 1 := by
  rcases hh.2 a s with ha | ha <;> rcases hh.2 b s with hb | hb <;>
    rcases Int.sign_trichotomy (jump H s) with h1 | h1 | h1 <;> simp [ha, hb, h1]

open Classical in
/-- The rotation number of two pigments is that of the level lines of the difference of their
heights. -/
theorem bichromeRotation_familyColouring {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h)
    (a b : Fin N) :
    (web H).bichromeRotation (familyColouring H h) a b = turning (h a - h b) := by
  rw [← sum_passage_eq_turning (hh.natAbs_jump_sub_le a b)]
  have hsub : segments (h a - h b) ⊆ segments H := fun s hs => by
    rw [mem_segments] at hs ⊢
    intro h0
    apply hs
    rcases hh.2 a s with ha | ha <;> rcases hh.2 b s with hb | hb <;> simp [ha, hb, h0]
  have key : ∀ e, ((web H).IsBichrome (familyColouring H h) a b e ↔
      jump (h a - h b) (segmentOf H e) ≠ 0) ∧
      (jump (h a - h b) (segmentOf H e) ≠ 0 →
        (web H).bichromeSource (familyColouring H h) a e =
          point (source (h a - h b) (segmentOf H e)) ∧
        (web H).bichromeTarget (familyColouring H h) a e =
          point (target (h a - h b) (segmentOf H e))) := fun e => by
    have hs := jump_segmentOf_ne H e
    simp only [PlaneWeb.IsBichrome, PlaneWeb.bichromeSource, PlaneWeb.bichromeTarget,
      familyColouring, Finset.mem_filter, Finset.mem_univ, true_and, web, source, target,
      jump_sub]
    rcases hh.2 a (segmentOf H e) with ha | ha <;> rcases hh.2 b (segmentOf H e) with hb | hb <;>
      rcases lt_or_gt_of_ne hs with h1 | h1 <;>
      simp [ha, hb, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h1, h1.not_gt]
  set g := h a - h b
  set P : Segment → Segment → ℤ := fun s t => if s ≠ t ∧ target g s = source g t then
      passage (point (target g s) - point (source g s)) (point (target g t) - point (source g t))
    else 0
  calc (web H).bichromeRotation (familyColouring H h) a b
      = ∑ e : Fin (segments H).card, ∑ e' : Fin (segments H).card,
          if jump g (segmentOf H e) ≠ 0 ∧ jump g (segmentOf H e') ≠ 0 then
            P (segmentOf H e) (segmentOf H e') else 0 := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
        by_cases hb : jump g (segmentOf H e) ≠ 0 ∧ jump g (segmentOf H e') ≠ 0
        · rw [if_pos hb, ((key e).2 hb.1).1, ((key e).2 hb.1).2, ((key e').2 hb.2).1,
            ((key e').2 hb.2).2]
          have hee : segmentOf H e = segmentOf H e' ↔ e = e' := (segmentOf_injective H).eq_iff
          simp [P, (key e).1, (key e').1, hb.1, hb.2, point_injective.eq_iff, hee]
        · rw [if_neg hb, if_neg fun h' => hb ⟨(key e).1.1 h'.2.1, (key e').1.1 h'.2.2.1⟩]
    _ = ∑ s ∈ segments H, ∑ t ∈ segments H,
          if jump g s ≠ 0 ∧ jump g t ≠ 0 then P s t else 0 := by
        rw [← sum_segmentOf H]
        exact Finset.sum_congr rfl fun e _ =>
          sum_segmentOf H fun t => if jump g (segmentOf H e) ≠ 0 ∧ jump g t ≠ 0 then
            P (segmentOf H e) t else 0
    _ = ∑ s ∈ segments g, ∑ t ∈ segments g, P s t := by
        rw [← Finset.sum_subset hsub fun s _ hs => Finset.sum_eq_zero fun t _ =>
          if_neg fun h' => hs (mem_segments.2 h'.1)]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [← Finset.sum_subset hsub fun t _ ht => if_neg fun h' => ht (mem_segments.2 h'.2)]
        exact Finset.sum_congr rfl fun t ht =>
          if_pos ⟨mem_segments.1 hs, mem_segments.1 ht⟩

/-- The degree of the colouring of a family. -/
theorem colouringDegree_familyColouring {h : Fin N → ℤ × ℤ →₀ ℤ} (hh : IsHeightFamily H h) :
    (web H).colouringDegree (familyColouring H h) = familyDegree h :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
    split_ifs <;> simp [bichromeRotation_familyColouring hh]

open Classical in
/-- The evaluation of a brick web is the sum over the families of its height. -/
theorem moyEvaluation_web (H : ℤ × ℤ →₀ ℤ) (N : ℕ) :
    (web H).moyEvaluation N = ∑ h : HeightFamily H N, LaurentPolynomial.T (familyDegree h.1) := by
  rw [PlaneWeb.moyEvaluation]
  refine (Finset.sum_bij (fun (h : HeightFamily H N) _ => familyColouring H h.1)
    (fun h _ => ?_) (fun _ _ _ _ e => familyColouring_injective e) (fun c hc => ?_)
    fun h _ => ?_).symm
  · exact (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ _, h.2.isColouring⟩
  · obtain ⟨h, hh⟩ := exists_familyColouring_eq ((@Finset.mem_filter _ _ (_) _ _).1 hc).2
    exact ⟨h, Finset.mem_univ _, hh⟩
  · rw [colouringDegree_familyColouring h.2]

end Brick

end GlFoam
