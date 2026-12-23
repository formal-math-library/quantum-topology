/-
The surroundings of a point of the middle plane of a polygon step.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepData
import Canon.Lemmas.LinkPoly.FoamEvaluation.CollarStar
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneCharts
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWebs
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Frames of middle points

The segments at a point of the middle plane are numbered counterclockwise, at a corner of the
polygon those along it first.  A corner may have a straight angle.

* `GlFoam.IsConvexFan.centre_mem`: the centre lies in the polygon.
* `GlFoam.middleShape`, `GlFoam.IsMiddleFrame`: the shape of a point and its numbering.
* `GlFoam.exists_middleFrame`: every point of the two webs has a frame.
-/

namespace GlFoam

open Triangulation

variable {n : ℕ} [NeZero n] {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}

/-- The point and the middle of a segment at it give half of the vector to the far end. -/
theorem PlaneWeb.segmentMiddle_sub (Δ : PlaneWeb) {p : ℝ × ℝ} (e : Δ.SegmentsAt p) :
    Δ.segmentMiddle e.1 - p = (1 / 2 : ℝ) • (Δ.farEnd e - p) := by
  unfold farEnd segmentMiddle
  split_ifs with h
  · rw [h]; module
  · rw [e.2.resolve_left h]; module

/-- Three segments at a point can be numbered so that they follow each other in the right-hand
order about a given vertical direction. -/
theorem PlaneWeb.exists_numbering (Δ : PlaneWeb) {p : ℝ × ℝ} [Fintype (Δ.SegmentsAt p)]
    (h3 : Fintype.card (Δ.SegmentsAt p) = 3) {d : ℝ} (hd : d ≠ 0) (z : ℝ) :
    ∃ ε : Fin 3 ≃ Δ.SegmentsAt p, RightHandOrder ((0, 0), d)
      (Δ.segmentMiddle (ε 0).1 - p, z) (Δ.segmentMiddle (ε 1).1 - p, z)
      (Δ.segmentMiddle (ε 2).1 - p, z) := by
  let ε := (Fintype.equivFinOfCardEq h3).symm
  have hm : ∀ i, (ε i).1 ∈ Δ.segmentsThrough p := fun i => PlaneWeb.mem_segmentsThrough.2 (ε i).2
  have hne : ∀ i j, i ≠ j → (ε i).1 ≠ (ε j).1 := fun i j hij e =>
    hij (ε.injective (Subtype.ext e))
  have hray : ∀ i j, i ≠ j → ∀ l > (0 : ℝ),
      Δ.segmentMiddle (ε j).1 - p ≠ l • (Δ.segmentMiddle (ε i).1 - p) := fun i j hij l hl =>
    PlaneWeb.middle_not_ray (hm i) (hm j) (hne i j hij) l hl
  rcases rightHandOrder_vertical_or (z := z) hd (PlaneWeb.middle_ne (hm 0))
      (PlaneWeb.middle_ne (hm 1)) (PlaneWeb.middle_ne (hm 2)) (hray 0 1 (by decide))
      (hray 1 2 (by decide)) (hray 2 0 (by decide)) (hray 0 2 (by decide)) with ho | ho
  · exact ⟨ε, ho⟩
  · refine ⟨(Equiv.swap 1 2).trans ε, ?_⟩
    have e0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    simpa only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, e0,
      PlaneWeb.segmentMiddle] using ho

/-- The determinant of three vectors with the first one vertical. -/
theorem det3_vertical (d : ℝ) (x y : ℝ × ℝ) (s t : ℝ) :
    det3 ((0, 0), d) (x, s) (y, t) = d * det2 x y := by
  simp [det3, det2]

/-- A web has a segment from one point to another, one way or the other. -/
def PlaneWeb.Joins (Δ : PlaneWeb) (p q : ℝ × ℝ) : Prop :=
  ∃ e : Δ.SegmentsAt p, Δ.farEnd e = q

/-- Joined points differ. -/
theorem PlaneWeb.Joins.ne {Δ : PlaneWeb} {p q : ℝ × ℝ} (h : Δ.Joins p q) : q ≠ p := by
  obtain ⟨e, rfl⟩ := h
  exact Δ.farEnd_ne e

/-- A segment between two points joins them. -/
theorem PlaneWeb.joins_of_segment (Δ : PlaneWeb) {p q : ℝ × ℝ} (e : Fin Δ.numEdges)
    (he : s(Δ.tail e, Δ.head e) = s(p, q)) : Δ.Joins p q := by
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨e, Or.inl h1⟩, by simp [PlaneWeb.farEnd, h1, h2]⟩
  · exact ⟨⟨e, Or.inr h2⟩, by
      simp only [PlaneWeb.farEnd]
      rw [if_neg fun h => Δ.tail_ne_head e (h.trans h2.symm), h1]⟩

/-- Two points are joined when flow runs between them. -/
theorem PlaneWeb.joins_iff (Δ : PlaneWeb) (p q : ℝ × ℝ) :
    Δ.Joins p q ↔ Δ.netFlow p q ≠ 0 := by
  constructor
  · rintro ⟨⟨e, he⟩, hq⟩
    have hanti : Δ.netFlow p q = -Δ.netFlow q p := by simp [PlaneWeb.netFlow]
    have := Δ.thickness_pos e
    unfold PlaneWeb.farEnd at hq
    split_ifs at hq with ht
    · rw [PlaneWeb.netFlow_eq ht hq]
      exact Int.natCast_ne_zero.2 this.ne'
    · rw [hanti, PlaneWeb.netFlow_eq hq (he.resolve_left ht)]
      exact neg_ne_zero.2 (Int.natCast_ne_zero.2 this.ne')
  · intro hn
    by_contra hno
    refine hn (PlaneWeb.netFlow_eq_zero fun x => ⟨fun e => hno ?_, fun e => hno ?_⟩)
    · exact Δ.joins_of_segment x (by rw [e.1, e.2])
    · exact Δ.joins_of_segment x (by rw [e.1, e.2, Sym2.eq_swap])

/-- Two points joined in one of two webs are the ends of a segment of their union. -/
theorem exists_union_of_joins {p q : ℝ × ℝ} (hjoin : Γ.Joins p q ∨ Γ'.Joins p q) :
    ∃ x, ({unionTail Γ Γ' x, unionHead Γ Γ' x} : Set (ℝ × ℝ)) = {p, q} := by
  rcases hjoin with ⟨⟨e, hep⟩, rfl⟩ | ⟨⟨e, hep⟩, rfl⟩
  · refine ⟨Sum.inl e, ?_⟩
    simp only [unionTail, unionHead, Sum.elim_inl, PlaneWeb.farEnd]
    split_ifs with ht'
    · rw [ht']
    · rw [hep.resolve_left ht', Set.pair_comm]
  · refine ⟨Sum.inr e, ?_⟩
    simp only [unionTail, unionHead, Sum.elim_inr, PlaneWeb.farEnd]
    split_ifs with ht'
    · rw [ht']
    · rw [hep.resolve_left ht', Set.pair_comm]

/-- The shape of a point with three numbered directions. -/
noncomputable def middleShape (Γ Γ' : PlaneWeb) (p : ℝ × ℝ) (q : Fin 3 → ℝ × ℝ) (m : Bool) :
    MiddleShape := by
  classical exact ⟨fun i => decide (Γ.Joins p (q i)), fun i => decide (Γ'.Joins p (q i)), m⟩

/-- The walls of the shape. -/
theorem middleShape_wall (p : ℝ × ℝ) (q : Fin 3 → ℝ × ℝ) (m : Bool) (i : Fin 3) :
    ((middleShape Γ Γ' p q m).lower i = true ↔ Γ.Joins p (q i)) ∧
      ((middleShape Γ Γ' p q m).upper i = true ↔ Γ'.Joins p (q i)) := by
  simp [middleShape]

/-- A numbering of the surroundings of `p` by `q`, with `b` telling whether `p` is a corner: all
segments at `p` are numbered, the membrane lies between the numbers `0` and `1`, and the numbering
runs counterclockwise.  The point `A k` tells on which side of the side `k` the membrane lies. -/
structure IsMiddleFrame (Γ Γ' : PlaneWeb) (P A : Fin n → ℝ × ℝ) (p : ℝ × ℝ)
    (q : Fin 3 → ℝ × ℝ) (b : Bool) : Prop where
  valid : (middleShape Γ Γ' p q b).IsValid
  lower_cover : ∀ e : Γ.SegmentsAt p, ∃ i, q i = Γ.farEnd e
  upper_cover : ∀ e : Γ'.SegmentsAt p, ∃ i, q i = Γ'.farEnd e
  injective : ∀ i j, q i ≠ p → q i = q j → i = j
  corner : ∀ k, P k = p ∨ P (k + 1) = p →
    b = true ∧ ∃ i, i ≠ 2 ∧ s(P k, P (k + 1)) = s(p, q i)
  membrane : b = true → ∀ i, i ≠ 2 → ∃ k, s(P k, P (k + 1)) = s(p, q i)
  turnsLeft : ((∀ i, Γ.Joins p (q i)) ∨ ∀ i, Γ'.Joins p (q i)) →
    TurnsLeft (q 0 - p) (q 1 - p) (q 2 - p)
  across : b = true → ∀ k,
    (s(P k, P (k + 1)) = s(p, q 0) → 0 < det2 (q 0 - p) (A k - p)) ∧
      (s(P k, P (k + 1)) = s(p, q 1) → det2 (q 1 - p) (A k - p) < 0)


/-- Two successive numbers differ, and so do two with one between them. -/
theorem fin_succ_ne (hn : 3 ≤ n) (i : Fin n) : i + 1 ≠ i ∧ i + 1 + 1 ≠ i := by
  constructor <;> intro e
  · have := congrArg Fin.val (add_eq_left.1 e)
    simp [Nat.one_mod_eq_one.2 (by omega : n ≠ 1)] at this
  · rw [add_assoc] at e
    have := congrArg Fin.val (add_eq_left.1 e)
    simp [Fin.val_add, Nat.one_mod_eq_one.2 (by omega : n ≠ 1),
      Nat.mod_eq_of_lt (by omega : 2 < n)] at this

/-- Exchanging two plane vectors changes the sign. -/
theorem det2_swap (x y : ℝ × ℝ) : det2 y x = -det2 x y := by
  simp [det2]
  ring

namespace IsConvexFan

variable {σ : ℝ} (h : IsConvexFan P C σ)
include h

/-- The centre is strictly on the inner side of a side. -/
theorem centre_side (j : Fin n) : 0 < σ * det2 (P (j + 1) - P j) (C - P j) := by
  have := h.turn j
  simp only [det2, Prod.fst_sub, Prod.snd_sub] at this ⊢
  linarith

/-- The corner after one differs from it and from the one before it. -/
theorem succ_ne (j : Fin n) : P (j + 1) ≠ P j ∧ P (j + 1) ≠ P (j - 1) := by
  constructor <;> intro e
  · have := h.centre_side j
    simp [e, det2] at this
  · have h1 := h.turn j
    have h2 := h.turn (j - 1)
    rw [sub_add_cancel, ← e, det2_swap (P j - C), mul_neg] at h2
    linarith

/-- A convex fan has at least three triangles. -/
theorem three_le : 3 ≤ n := by
  by_contra hn
  have := NeZero.ne n
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · exact (h.succ_ne 0).1 rfl
  · exact (h.succ_ne 0).2 rfl

/-- The centre lies in the polygon. -/
theorem centre_mem : C ∈ convexHull ℝ (Set.range P) := by
  by_contra hC
  obtain ⟨f, u, hlt, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Set.finite_range P).isClosed_convexHull ℝ) hC
  set α := f (1, 0) with hα
  set β := f (0, 1) with hβ
  have hf : ∀ x : ℝ × ℝ, f x = x.1 * α + x.2 * β := fun x => by
    have e : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    conv_lhs => rw [e, map_add, map_smul, map_smul]
    simp [hα, hβ]
  let g : ℝ × ℝ → ℝ := fun x => x.2 * α - x.1 * β
  let ρ : Fin n → ℝ := fun j => g (P j - C) / f (P j - C)
  have hneg : ∀ j, f (P j - C) < 0 := fun j => by
    have := hlt _ (subset_convexHull ℝ _ ⟨j, rfl⟩)
    rw [map_sub]
    linarith
  have hk : ∀ j, (α * α + β * β) * det2 (P j - C) (P (j + 1) - C) =
      f (P j - C) * f (P (j + 1) - C) * (ρ (j + 1) - ρ j) := by
    intro j
    have h1 := (hneg j).ne
    have h2 := (hneg (j + 1)).ne
    simp only [ρ]
    field_simp
    rw [hf, hf]
    simp only [g, det2]
    ring
  have hαβ : 0 < α * α + β * β := by
    by_contra hle
    have ha : α = 0 := by nlinarith
    have hb : β = 0 := by nlinarith
    have := hneg 0
    rw [hf, ha, hb] at this
    simp at this
  have hstep : ∀ j, 0 < σ * (ρ (j + 1) - ρ j) := by
    intro j
    have h1 := mul_pos hαβ (h.turn j)
    rw [show (α * α + β * β) * (σ * det2 (P j - C) (P (j + 1) - C)) =
      f (P j - C) * f (P (j + 1) - C) * (σ * (ρ (j + 1) - ρ j)) by
        linear_combination σ * hk j] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 (mul_pos_of_neg_of_neg (hneg j) (hneg (j + 1)))
  have hsum : ∑ j, σ * (ρ (j + 1) - ρ j) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      show ∑ j, ρ (j + 1) = ∑ j, ρ j from Equiv.sum_comp (Equiv.addRight (1 : Fin n)) ρ,
      sub_self, mul_zero]
  exact absurd hsum (Finset.sum_pos (fun j _ => hstep j) Finset.univ_nonempty).ne'

end IsConvexFan

namespace IsPolygonStep

variable (h : IsPolygonStep Γ Γ' m P C)
include h

/-- The corners of the polygon differ. -/
theorem corner_injective : Function.Injective P := h.convex.choose_spec.injective

/-- The centre lies in the polygon. -/
theorem centre_mem : C ∈ convexHull ℝ (Set.range P) := h.convex.choose_spec.centre_mem

/-- The centre is no corner. -/
theorem centre_ne_corner (j : Fin n) : C ≠ P j := fun e => by
  have := h.convex.choose_spec.centre_side j
  simp [e, det2] at this

/-- The centre is no end of a segment of either web. -/
theorem centre_ne_end (x : Fin Γ.numEdges ⊕ Fin Γ'.numEdges) :
    C ≠ unionTail Γ Γ' x ∧ C ≠ unionHead Γ Γ' x := by
  have hmem : ∀ q, q = unionTail Γ Γ' x ∨ q = unionHead Γ Γ' x → C ≠ q := by
    intro q hq e
    obtain ⟨j, hj⟩ : ∃ j, q = P j := by
      rcases h.polygon x with ⟨j, hj⟩ | hsub
      · have : q ∈ ({P j, P (j + 1)} : Set (ℝ × ℝ)) := by rw [← hj]; simpa using hq
        rcases this with h' | h'
        exacts [⟨j, h'⟩, ⟨j + 1, h'⟩]
      · obtain ⟨j, hj⟩ := (hsub ⟨h.centre_mem, by
          rw [e]; rcases hq with rfl | rfl
          exacts [left_mem_segment .., right_mem_segment ..]⟩).1
        exact ⟨j, e ▸ hj.symm⟩
    exact h.centre_ne_corner j (e.trans hj)
  exact ⟨hmem _ (Or.inl rfl), hmem _ (Or.inr rfl)⟩

/-- A polygon step is a step round a cycle of different points. -/
theorem toFlowStep : IsFlowStep Γ Γ' m P C := by
  obtain ⟨σ, hσ⟩ := h.convex
  refine ⟨h.pos, hσ.three_le, hσ.injective, fun j e => ?_, h.centre_ne_end, h.step, h.meet,
    h.valence⟩
  have := hσ.centre_side j
  rw [e, mul_zero] at this
  exact lt_irrefl _ this

/-- No segment at a corner runs into the polygon. -/
theorem not_into {j : Fin n} {q0 q1 q : ℝ × ℝ} (hq0 : q0 ∈ Set.range P) (hq1 : q1 ∈ Set.range P)
    (hjoin : Γ.Joins (P j) q ∨ Γ'.Joins (P j) q) (hn : q ≠ P (j + 1) ∧ q ≠ P (j - 1))
    {s t u : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    q - P j ≠ s • (q0 - P j) + t • (q1 - P j) + u • (C - P j) := by
  intro he
  have hqp : q ≠ P j := hjoin.elim PlaneWeb.Joins.ne PlaneWeb.Joins.ne
  obtain ⟨x, hx⟩ := exists_union_of_joins hjoin
  rcases h.polygon x with ⟨k, hk⟩ | hsub
  · rw [hx] at hk
    rcases Set.pair_eq_pair_iff.1 hk with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · obtain rfl := h.corner_injective e1
      exact hn.1 e2
    · obtain rfl := h.corner_injective e1
      exact hn.2 (by rw [add_sub_cancel_right]; exact e2)
  · set r : ℝ := 1 / (s + t + u + 2) with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r * (s + t + u + 2) = 1 := by rw [hr]; field_simp
    have hrlt : r < 1 := by nlinarith
    have hz1 : P j + r • (q - P j) ∈ segment ℝ (P j) q :=
      ⟨1 - r, r, by linarith, hr0.le, by ring, by module⟩
    have hz2 : P j + r • (q - P j) ∈ convexHull ℝ (Set.range P) := by
      rw [he, show P j + r • (s • (q0 - P j) + t • (q1 - P j) + u • (C - P j)) =
        ∑ i : Fin 4, ![1 - r * s - r * t - r * u, r * s, r * t, r * u] i • ![P j, q0, q1, C] i by
          simp [Fin.sum_univ_four]; module]
      refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_)
        (by simp [Fin.sum_univ_four]; ring) fun i _ => ?_
      · fin_cases i <;> simp <;> nlinarith
      · fin_cases i
        exacts [subset_convexHull ℝ _ ⟨j, rfl⟩, subset_convexHull ℝ _ hq0,
          subset_convexHull ℝ _ hq1, h.centre_mem]
    have hseg : segment ℝ (unionTail Γ Γ' x) (unionHead Γ Γ' x) = segment ℝ (P j) q := by
      rw [← convexHull_pair, hx, convexHull_pair]
    have := (hsub ⟨hz2, hseg.symm ▸ hz1⟩).2
    rw [hx] at this
    have hd : q - P j ≠ 0 := sub_ne_zero.2 hqp
    rcases this with e | e
    · exact (smul_ne_zero hr0.ne' hd) (by linear_combination (norm := module) e)
    · rw [Set.mem_singleton_iff] at e
      exact (smul_ne_zero (sub_ne_zero.2 hrlt.ne) hd) (by linear_combination (norm := module) e)

end IsPolygonStep

namespace IsFlowStep

variable (h : IsFlowStep Γ Γ' m P C)
include h

/-- A point of the cycle differs from its two neighbours, and these from each other. -/
theorem succ_ne (j : Fin n) : P (j + 1) ≠ P j ∧ P (j + 1) ≠ P (j - 1) := by
  refine ⟨fun e => (fin_succ_ne h.three_le j).1 (h.injective e), fun e => ?_⟩
  have := (fin_succ_ne h.three_le (j - 1)).2
  rw [sub_add_cancel] at this
  exact this (h.injective e)

/-- The centre is no point of the cycle. -/
theorem centre_ne_corner (j : Fin n) : C ≠ P j := fun e =>
  h.centre_side j (by simp [e, det2])

/-- Away from the sides of the cycle both webs join the same points. -/
theorem joins_same {p q : ℝ × ℝ} (hno : ∀ k, s(P k, P (k + 1)) ≠ s(p, q)) :
    Γ.Joins p q ↔ Γ'.Joins p q := by
  classical
  rw [Γ.joins_iff, Γ'.joins_iff, h.step p q]
  have e : ∀ a b : ℝ × ℝ, (∀ k, ¬(P k = a ∧ P (k + 1) = b)) →
      (Finset.univ.filter fun k => P k = a ∧ P (k + 1) = b) = ∅ := fun a b hab =>
    Finset.filter_eq_empty_iff.2 fun k _ => hab k
  rw [e p q fun k e => hno k (by rw [e.1, e.2]),
    e q p fun k e => hno k (by rw [e.1, e.2, Sym2.eq_swap])]
  simp

/-- A side of the cycle is a segment of one of the webs. -/
theorem joins_side {p q : ℝ × ℝ} {k : Fin n} (hk : s(P k, P (k + 1)) = s(p, q)) :
    Γ.Joins p q ∨ Γ'.Joins p q := by
  classical
  by_contra hno
  rw [Γ.joins_iff, Γ'.joins_iff, not_or, not_not, not_not] at hno
  have hstep := h.step p q
  rw [hno.1, hno.2, zero_add, eq_comm, mul_eq_zero, or_iff_right
    (Int.natCast_ne_zero.2 h.pos.ne')] at hstep
  have hone : ∀ j, (Finset.univ.filter fun i => P i = P j ∧ P (i + 1) = P (j + 1)) = {j} := by
    intro j
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun e => h.injective e.1, fun e => by rw [e]; exact ⟨rfl, rfl⟩⟩
  have hnone : ∀ j, (Finset.univ.filter fun i => P i = P (j + 1) ∧ P (i + 1) = P j) = ∅ := by
    intro j
    refine Finset.filter_eq_empty_iff.2 fun i _ e => ?_
    have e' := h.injective e.1
    rw [e'] at e
    exact (h.succ_ne (j + 1)).2 (by rw [add_sub_cancel_right]; exact e.2)
  rcases Sym2.eq_iff.1 hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [hone k, hnone k] at hstep <;> simp at hstep

/-- Different sides of the cycle have different ends. -/
theorem side_inj {j k : Fin n} (e : s(P k, P (k + 1)) = s(P j, P (j + 1))) : k = j := by
  rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, e2⟩
  · exact h.injective e1
  · obtain rfl := h.injective e1
    exact absurd e2 fun e2 => (h.succ_ne (j + 1)).2 (by rw [add_sub_cancel_right]; exact e2)

end IsFlowStep

/-- A numbering by the directions counts the walls. -/
theorem wall_count_ne_one (Δ : PlaneWeb) {p : ℝ × ℝ} {q : Fin 3 → ℝ × ℝ}
    (hcover : ∀ e : Δ.SegmentsAt p, ∃ i, q i = Δ.farEnd e)
    (hinj : ∀ i j, q i ≠ p → q i = q j → i = j) {flag : Fin 3 → Bool}
    (hflag : ∀ i, flag i = true ↔ Δ.Joins p (q i)) :
    (Finset.univ.filter fun i => flag i = true).card ≠ 1 := by
  classical
  intro h1
  choose ι hι using hcover
  have hmem : ∀ i, i ∈ Finset.univ.filter (fun i => flag i = true) ↔ Δ.Joins p (q i) := by
    simp [hflag]
  have hcard : (Finset.univ : Finset (Δ.SegmentsAt p)).card =
      (Finset.univ.filter fun i => flag i = true).card := by
    refine Finset.card_bij (fun e _ => ι e) (fun e _ => (hmem _).2 ⟨e, (hι e).symm⟩)
      (fun e _ e' _ he => Δ.farEnd_injective ((hι e).symm.trans ((congrArg q he).trans (hι e'))))
      fun i hi => ?_
    obtain ⟨e, he⟩ := (hmem i).1 hi
    refine ⟨e, Finset.mem_univ _, (hinj i (ι e) ?_ (he.symm.trans (hι e).symm)).symm⟩
    rw [← he]
    exact Δ.farEnd_ne e
  rw [h1, Finset.card_univ] at hcard
  have := Δ.card_segmentsAt (p := p) (Fintype.card_pos_iff.1 (by omega))
  omega

/-- A point of the two webs that is no corner has a frame. -/
theorem exists_middleFrame_of_not_corner (h : IsFlowStep Γ Γ' m P C) (A : Fin n → ℝ × ℝ)
    {p : ℝ × ℝ}
    (hp : ∃ r, Γ.Joins p r ∨ Γ'.Joins p r) (hno : ∀ j, P j ≠ p) :
    ∃ q b, IsMiddleFrame Γ Γ' P A p q b := by
  classical
  have hsame : ∀ r, Γ.Joins p r ↔ Γ'.Joins p r := fun r => h.joins_same fun k e => by
    rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨-, e2⟩
    exacts [hno k e1, hno (k + 1) e2]
  obtain ⟨r, hr⟩ := hp
  obtain ⟨e0, he0⟩ : Γ.Joins p r := hr.elim id (hsame r).2
  obtain ⟨q, hcov, hinj, hleft, hfirst⟩ : ∃ q : Fin 3 → ℝ × ℝ,
      (∀ e : Γ.SegmentsAt p, ∃ i, q i = Γ.farEnd e) ∧ (∀ i j, q i ≠ p → q i = q j → i = j) ∧
      ((∀ i, Γ.Joins p (q i)) → TurnsLeft (q 0 - p) (q 1 - p) (q 2 - p)) ∧
      Γ.Joins p (q 0) := by
    rcases Γ.card_segmentsAt ⟨e0⟩ with h2 | h3
    · let ε := (Fintype.equivFinOfCardEq h2).symm
      refine ⟨![Γ.farEnd (ε 0), Γ.farEnd (ε 1), p], fun e => ?_, fun i j hi he => ?_,
        fun hall => absurd (hall 2) fun h => h.ne rfl, ε 0, rfl⟩
      · obtain ⟨i, rfl⟩ := ε.surjective e
        fin_cases i
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
      · have h01 : Γ.farEnd (ε 0) ≠ Γ.farEnd (ε 1) := fun e => by
          simpa using ε.injective (Γ.farEnd_injective e)
        have := Γ.farEnd_ne (ε 0)
        have := Γ.farEnd_ne (ε 1)
        fin_cases i <;> fin_cases j <;> simp_all
    · obtain ⟨ε, ho⟩ := Γ.exists_numbering h3 (p := p) (one_ne_zero : (1 : ℝ) ≠ 0) 0
      refine ⟨fun i => Γ.farEnd (ε i), fun e => ⟨ε.symm e, by simp⟩,
        fun i j _ he => ε.injective (Γ.farEnd_injective he), fun _ => ?_, ε 0, rfl⟩
      have hhalf : ∀ a b : Γ.SegmentsAt p, det2 (Γ.segmentMiddle a.1 - p)
          (Γ.segmentMiddle b.1 - p) = (1 / 4) * det2 (Γ.farEnd a - p) (Γ.farEnd b - p) := by
        intro a b
        rw [Γ.segmentMiddle_sub, Γ.segmentMiddle_sub]
        simp [det2]
        ring
      simp only [RightHandOrder, det3_vertical, one_mul, hhalf, Nat.ofNat_pos,
        div_pos_iff_of_pos_left, zero_lt_one, mul_pos_iff_of_pos_left] at ho
      exact ho
  have hcov' : ∀ e : Γ'.SegmentsAt p, ∃ i, q i = Γ'.farEnd e := fun e => by
    obtain ⟨a, ha⟩ := (hsame _).2 ⟨e, rfl⟩
    obtain ⟨i, hi⟩ := hcov a
    exact ⟨i, hi.trans ha⟩
  refine ⟨q, false, ⟨⟨fun s => ?_, ⟨0, Or.inl ((middleShape_wall p q false 0).1.2 hfirst)⟩, ?_⟩,
    hcov, hcov', hinj, fun k hk => ?_, fun hm => by simp at hm, fun hall => hleft ?_,
    fun hm => by simp at hm⟩⟩
  · cases s
    · exact wall_count_ne_one Γ hcov hinj fun i => (middleShape_wall p q false i).1
    · exact wall_count_ne_one Γ' hcov' hinj fun i => (middleShape_wall p q false i).2
  · intro i
    rw [Bool.eq_iff_iff, (middleShape_wall p q false i).1, (middleShape_wall p q false i).2]
    exact hsame _
  · rcases hk with hk | hk
    exacts [absurd hk (hno k), absurd hk (hno (k + 1))]
  · exact hall.elim id fun h' i => (hsame _).2 (h' i)

/-- A vector in the closed cone of two others with a third between them, when the three do not
turn left. -/
theorem cone_of_not_turnsLeft {a b c v : ℝ × ℝ} (hab : 0 ≤ det2 a b) (hac : 0 < det2 a c)
    (hbc : det2 b c < 0) (hv : ¬ TurnsLeft a b v) :
    ∃ s t u : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧ v = s • a + t • b + u • c := by
  simp only [TurnsLeft, not_or, not_and, not_lt] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  rcases hab.lt_or_eq with hpos | hzero
  · set D := det2 a b with hD
    have h12 := h1 hpos
    have h20 : det2 v a ≤ 0 := le_of_not_gt fun hh => absurd (h3 hh) (not_le.2 hpos)
    refine ⟨-det2 b v / D, -det2 v a / D, 0, div_nonneg (by linarith) hpos.le,
      div_nonneg (by linarith) hpos.le, le_rfl, ?_⟩
    have key : D • v = (-det2 b v) • a + (-det2 v a) • b := by
      rw [hD]
      apply Prod.ext <;> simp [det2] <;> ring
    have := congrArg (fun x : ℝ × ℝ => D⁻¹ • x) key
    simpa [smul_add, smul_smul, hpos.ne', div_eq_inv_mul] using this
  · obtain ⟨k, hk0, hk⟩ : ∃ k : ℝ, 0 < k ∧ b = -k • a := by
      refine ⟨-det2 b c / det2 a c, div_pos (by linarith) hac, ?_⟩
      have key : det2 a c • b = det2 b c • a + det2 a b • c := by
        apply Prod.ext <;> simp [det2] <;> ring
      rw [← hzero, zero_smul, add_zero] at key
      have := congrArg (fun x : ℝ × ℝ => (det2 a c)⁻¹ • x) key
      rw [neg_div, neg_neg, div_eq_inv_mul]
      simpa [smul_smul, hac.ne'] using this
    subst hk
    have hav : 0 ≤ det2 a v := by
      by_contra hneg
      rw [not_le] at hneg
      have h20 : 0 < det2 v a := by rw [det2_swap]; linarith
      have h12 : 0 < det2 (-k • a) v := by
        have e : det2 (-k • a) v = -(k * det2 a v) := by simp [det2]; ring
        rw [e]
        nlinarith
      exact absurd h20 (not_lt.2 (h2 h12))
    set s0 : ℝ := det2 v c / det2 a c with hs0
    have hu : 0 ≤ det2 a v / det2 a c := div_nonneg hav hac.le
    have key : v = s0 • a + (det2 a v / det2 a c) • c := by
      have e : det2 a c • v = det2 v c • a + det2 a v • c := by
        apply Prod.ext <;> simp [det2] <;> ring
      have := congrArg (fun x : ℝ × ℝ => (det2 a c)⁻¹ • x) e
      simpa [hs0, smul_add, smul_smul, hac.ne', div_eq_inv_mul] using this
    rcases le_total 0 s0 with hs | hs
    · exact ⟨s0, 0, _, hs, le_rfl, hu, by simpa using key⟩
    · refine ⟨0, -s0 / k, _, le_rfl, div_nonneg (by linarith) hk0.le, hu, ?_⟩
      rw [zero_smul, zero_add, smul_smul, show -s0 / k * -k = s0 by field_simp]
      exact key

/-- A point of the cycle has a frame once the membrane is to the left of the way to one neighbour
and to the right of that to the other, and every other segment there turns left after them. -/
theorem IsFlowStep.exists_middleFrame_corner (h : IsFlowStep Γ Γ' m P C) (j : Fin n)
    {q0 q1 : ℝ × ℝ}
    (hset : q0 = P (j + 1) ∧ q1 = P (j - 1) ∨ q0 = P (j - 1) ∧ q1 = P (j + 1))
    {A : Fin n → ℝ × ℝ}
    (hacross : ∀ k, (s(P k, P (k + 1)) = s(P j, q0) → 0 < det2 (q0 - P j) (A k - P j)) ∧
      (s(P k, P (k + 1)) = s(P j, q1) → det2 (q1 - P j) (A k - P j) < 0))
    (hturn : ∀ r, r ≠ q0 → r ≠ q1 → (Γ.Joins (P j) r ∨ Γ'.Joins (P j) r) →
      TurnsLeft (q0 - P j) (q1 - P j) (r - P j)) :
    ∃ q b, IsMiddleFrame Γ Γ' P A (P j) q b := by
  classical
  set p := P j with hpdef
  have hinjP := h.injective
  have hsidej : s(P j, P (j + 1)) = s(p, P (j + 1)) ∧
      s(P (j - 1), P (j - 1 + 1)) = s(p, P (j - 1)) := by
    refine ⟨rfl, ?_⟩
    rw [sub_add_cancel, Sym2.eq_swap]
  have hsides : ∀ r, r = q0 ∨ r = q1 → ∃ k, s(P k, P (k + 1)) = s(p, r) := by
    intro r hr
    rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hr with rfl | rfl <;>
      first
        | exact ⟨j, hsidej.1⟩
        | exact ⟨j - 1, hsidej.2⟩
  have hcorners : ∀ k, P k = p ∨ P (k + 1) = p →
      s(P k, P (k + 1)) = s(p, q0) ∨ s(P k, P (k + 1)) = s(p, q1) := by
    intro k hk
    rcases hk with hk | hk
    · obtain rfl := hinjP hk
      rcases hset with ⟨rfl, -⟩ | ⟨-, rfl⟩
      exacts [Or.inl hsidej.1, Or.inr hsidej.1]
    · obtain rfl : k = j - 1 := eq_sub_of_add_eq (hinjP hk)
      rcases hset with ⟨-, rfl⟩ | ⟨rfl, -⟩
      exacts [Or.inr hsidej.2, Or.inl hsidej.2]
  have hne0 : q0 ≠ p ∧ q1 ≠ p ∧ q0 ≠ q1 := by
    obtain ⟨e1, e3⟩ := h.succ_ne j
    have e2 : P (j - 1) ≠ p := fun e => (h.succ_ne (j - 1)).1 (by rw [sub_add_cancel, e])
    rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨e1, e2, e3⟩, ⟨e2, e1, e3.symm⟩]
  -- the segment outside the polygon, if there is one
  obtain ⟨q2, hq2, hout, hcov⟩ : ∃ q2,
      (q2 = p ∨ (q2 ≠ q0 ∧ q2 ≠ q1 ∧ (Γ.Joins p q2 ∨ Γ'.Joins p q2))) ∧
      (∀ k, s(P k, P (k + 1)) ≠ s(p, q2)) ∧
      ∀ r, Γ.Joins p r ∨ Γ'.Joins p r → r = q0 ∨ r = q1 ∨ r = q2 := by
    have houtside : ∀ r, r ≠ q0 → r ≠ q1 → ∀ k, s(P k, P (k + 1)) ≠ s(p, r) := by
      intro r h0 h1 k e
      have hk : P k = p ∨ P (k + 1) = p := (Sym2.eq_iff.1 e).elim (fun e => Or.inl e.1)
        fun e => Or.inr e.2
      rcases hcorners k hk with e' | e' <;> have := Sym2.congr_right.1 (e.symm.trans e')
      exacts [h0 this, h1 this]
    by_cases hex : ∃ r, (Γ.Joins p r ∨ Γ'.Joins p r) ∧ r ≠ q0 ∧ r ≠ q1
    · obtain ⟨r, hr, h0, h1⟩ := hex
      refine ⟨r, Or.inr ⟨h0, h1, hr⟩, houtside r h0 h1, fun r' hr' => ?_⟩
      by_contra hne
      push Not at hne
      obtain ⟨n0, n1, n2⟩ := hne
      set Q := {q | ∃ x, (unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) ∨
        (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = p)} with hQ
      have hmem : ∀ q, Γ.Joins p q ∨ Γ'.Joins p q → q ∈ Q := by
        rintro q (⟨⟨e, he⟩, rfl⟩ | ⟨⟨e, he⟩, rfl⟩)
        · refine ⟨Sum.inl e, ?_⟩
          simp only [unionTail, unionHead, Sum.elim_inl, PlaneWeb.farEnd]
          split_ifs with ht
          exacts [Or.inl ⟨ht, rfl⟩, Or.inr ⟨rfl, he.resolve_left ht⟩]
        · refine ⟨Sum.inr e, ?_⟩
          simp only [unionTail, unionHead, Sum.elim_inr, PlaneWeb.farEnd]
          split_ifs with ht
          exacts [Or.inl ⟨ht, rfl⟩, Or.inr ⟨rfl, he.resolve_left ht⟩]
      have hfin : Q.Finite := by
        refine ((Set.finite_range (unionTail Γ Γ')).union
          (Set.finite_range (unionHead Γ Γ'))).subset ?_
        rintro q ⟨x, ⟨-, rfl⟩ | ⟨rfl, -⟩⟩
        exacts [Or.inr ⟨x, rfl⟩, Or.inl ⟨x, rfl⟩]
      have hside : ∀ i, i = q0 ∨ i = q1 → i ∈ Q := fun i hi => by
        obtain ⟨k, hk⟩ := hsides i hi
        exact hmem i (h.joins_side hk)
      have hfour : ({q0, q1, r, r'} : Finset (ℝ × ℝ)).card = 4 := by
        simp [hne0.2.2, Ne.symm h0, Ne.symm h1, Ne.symm n0, Ne.symm n1, Ne.symm n2]
      have hsub : (↑({q0, q1, r, r'} : Finset (ℝ × ℝ)) : Set (ℝ × ℝ)) ⊆ Q := by
        intro i hi
        simp at hi
        rcases hi with rfl | rfl | rfl | rfl
        exacts [hside _ (Or.inl rfl), hside _ (Or.inr rfl), hmem _ hr, hmem _ hr']
      have h4 := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset, hfour] at h4
      have h3 : Q.ncard ≤ 3 := h.valence p
      omega
    · push Not at hex
      refine ⟨p, Or.inl rfl, fun k e => ?_, fun r hr => ?_⟩
      · have hk : P k = P (k + 1) := (Sym2.eq_iff.1 e).elim (fun e => e.1.trans e.2.symm)
          fun e => e.1.trans e.2.symm
        exact (h.succ_ne k).1 hk.symm
      · by_cases h0 : r = q0
        · exact Or.inl h0
        · exact Or.inr (Or.inl (hex r hr h0))
  let q : Fin 3 → ℝ × ℝ := ![q0, q1, q2]
  have hcovΔ : ∀ Δ : PlaneWeb, (∀ r, Δ.Joins p r → Γ.Joins p r ∨ Γ'.Joins p r) →
      ∀ e : Δ.SegmentsAt p, ∃ i, q i = Δ.farEnd e := by
    intro Δ hΔ e
    rcases hcov _ (hΔ _ ⟨e, rfl⟩) with hh | hh | hh
    exacts [⟨0, hh.symm⟩, ⟨1, hh.symm⟩, ⟨2, hh.symm⟩]
  have hinj : ∀ i i', q i ≠ p → q i = q i' → i = i' := by
    intro i i' hi he
    obtain ⟨e0, e1, e01⟩ := hne0
    have hlast : q 2 ≠ p → q2 ≠ q0 ∧ q2 ≠ q1 := fun h2 =>
      ⟨(hq2.resolve_left h2).1, (hq2.resolve_left h2).2.1⟩
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals obtain rfl | rfl | rfl : i' = 0 ∨ i' = 1 ∨ i' = 2 := by omega
    all_goals first
      | rfl
      | exact absurd he e01
      | exact absurd he e01.symm
      | exact absurd he (hlast hi).1
      | exact absurd he (hlast hi).2
      | exact absurd he.symm (hlast fun e => hi (he.trans e)).1
      | exact absurd he.symm (hlast fun e => hi (he.trans e)).2
  have hq01 : ∀ i : Fin 3, i ≠ 2 → q i = q0 ∨ q i = q1 := fun i hi => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [Or.inl rfl, Or.inr rfl]
  have hwall : ∀ i : Fin 3, i ≠ 2 → Γ.Joins p (q i) ∨ Γ'.Joins p (q i) := by
    intro i hi
    obtain ⟨k, hk⟩ := hsides (q i) (hq01 i hi)
    exact h.joins_side hk
  refine ⟨q, true, ⟨⟨fun s => ?_, ?_, ?_⟩, hcovΔ Γ fun r => Or.inl, hcovΔ Γ' fun r => Or.inr, hinj,
    fun k hk => ⟨rfl, ?_⟩, fun _ i hi => hsides (q i) (hq01 i hi),
    fun hall => ?_, fun _ => hacross⟩⟩
  · cases s
    · exact wall_count_ne_one Γ (hcovΔ Γ fun r => Or.inl) hinj
        fun i => (middleShape_wall p q true i).1
    · exact wall_count_ne_one Γ' (hcovΔ Γ' fun r => Or.inr) hinj
        fun i => (middleShape_wall p q true i).2
  · refine ⟨0, ?_⟩
    rw [(middleShape_wall p q true 0).1, (middleShape_wall p q true 0).2]
    exact hwall 0 (by decide)
  · refine ⟨?_, ?_, ?_⟩
    · rw [(middleShape_wall p q true 0).1, (middleShape_wall p q true 0).2]
      exact hwall 0 (by decide)
    · rw [(middleShape_wall p q true 1).1, (middleShape_wall p q true 1).2]
      exact hwall 1 (by decide)
    · rw [Bool.eq_iff_iff, (middleShape_wall p q true 2).1, (middleShape_wall p q true 2).2]
      exact h.joins_same hout
  · rcases hcorners k hk with e | e
    exacts [⟨0, by decide, e⟩, ⟨1, by decide, e⟩]
  · have hj2 : Γ.Joins p q2 ∨ Γ'.Joins p q2 := hall.imp (fun f => f 2) fun f => f 2
    have hq2p : q2 ≠ p := hj2.elim PlaneWeb.Joins.ne PlaneWeb.Joins.ne
    obtain ⟨n0, n1, -⟩ := hq2.resolve_left hq2p
    exact hturn q2 n0 n1 hj2

/-- A corner of the polygon has a frame. -/
theorem exists_middleFrame_corner (h : IsPolygonStep Γ Γ' m P C) (j : Fin n) :
    ∃ q b, IsMiddleFrame Γ Γ' P (fun _ => C) (P j) q b := by
  classical
  set p := P j with hpdef
  obtain ⟨σ, hconv⟩ := h.convex
  obtain ⟨q0, q1, hset, h01, hc⟩ : ∃ q0 q1, (q0 = P (j + 1) ∧ q1 = P (j - 1) ∨
      q0 = P (j - 1) ∧ q1 = P (j + 1)) ∧ 0 ≤ det2 (q0 - p) (q1 - p) ∧
      (0 < det2 (q0 - p) (C - p) ∧ det2 (q1 - p) (C - p) < 0) := by
    have k1 := hconv.centre_side j
    have k2 := hconv.centre_side (j - 1)
    have k3 := hconv.side j (j - 1)
    rw [sub_add_cancel] at k2
    have k2' : det2 (P j - P (j - 1)) (C - P (j - 1)) = -det2 (P (j - 1) - p) (C - p) := by
      simp [p, det2]; ring
    rw [k2', mul_neg] at k2
    have hσ : σ ≠ 0 := fun e => by simp [e] at k1
    rcases hσ.lt_or_gt with hσ | hσ
    · refine ⟨_, _, Or.inr ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
      · rw [det2_swap]
        nlinarith
      · by_contra hle; nlinarith
      · by_contra hle; nlinarith
    · refine ⟨_, _, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
      · nlinarith
      · exact (pos_iff_pos_of_mul_pos k1).1 hσ
      · by_contra hle; nlinarith
  refine h.toFlowStep.exists_middleFrame_corner j hset (fun _ => ⟨fun _ => hc.1, fun _ => hc.2⟩)
    fun r n0 n1 hr => ?_
  by_contra hno
  obtain ⟨s, t, u, hs, ht, hu, he⟩ := cone_of_not_turnsLeft h01 hc.1 hc.2 hno
  have hrange : q0 ∈ Set.range P ∧ q1 ∈ Set.range P := by
    rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  refine h.not_into hrange.1 hrange.2 hr ?_ hs ht hu he
  rcases hset with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨n0, n1⟩, ⟨n1, n0⟩]

/-- Every point of the two webs has a frame. -/
theorem exists_middleFrame (h : IsPolygonStep Γ Γ' m P C) {p : ℝ × ℝ}
    (hp : (∃ r, Γ.Joins p r ∨ Γ'.Joins p r) ∨ ∃ j, P j = p) :
    ∃ q b, IsMiddleFrame Γ Γ' P (fun _ => C) p q b := by
  by_cases hc : ∃ j, P j = p
  · obtain ⟨j, rfl⟩ := hc
    exact exists_middleFrame_corner h j
  · exact exists_middleFrame_of_not_corner h.toFlowStep _ (hp.resolve_right hc) fun j e => hc ⟨j, e⟩

end GlFoam
