/-
Three families of curves that cross one another in windows of bands.
-/
import Canon.Lemmas.FloerAnalysis.HS.Windows
import Canon.Lemmas.FloerAnalysis.SURG.SegmentJumps

/-!
# Windows of three families

Three families of curves pass disjoint bands as graphs over windows of angles, in which they cross
one another once each: first the second and the third, then the first and the second, then the
first and the third.  The basepoint's region lies above and below the three graphs.

A function on the regions without negative values that vanishes at the basepoint then has across
the curve of the first family a jump that is not negative before the crossings and not positive
after them.  If it has one jump along each curve, all jumps vanish.

## Main definitions

* `FurtherProofs.ContactClass.IsTripleWindow`: the windows.

## Main results

* `FurtherProofs.ContactClass.IsTripleWindow.sub_eq`: the jump across a graph.
* `FurtherProofs.ContactClass.IsTripleWindow.before_crossings`, `after_crossings`: the signs of
  the jumps beside the crossings.
-/

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)
open scoped Manifold

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The three families `C` are over the angles in `(lo, hi)` the graphs of the heights `w` in the
disjoint positive bands `G`.  The second and the third cross at the angle `τ 0 k`, the first and
the second at `τ 1 k`, the first and the third at `τ 2 k`, in this order; before these angles the
first curve is the lowest and the second the highest, after them it is the other way round.  The
points above and below all three are in the region of `z`. -/
structure IsTripleWindow (C : Fin 3 → Fin d → Circle → S) (G : Fin d → ℝ × ℝ → S)
    (w : Fin 3 → Fin d → ℝ → ℝ) (lo hi : ℝ) (τ : Fin 3 → Fin d → ℝ) (z : S) : Prop where
  isBand : ∀ k, IsBand (G k)
  isPositiveAt : ∀ k, IsPositiveAt (G k) 0
  eq_of_apply_eq : ∀ k l (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G k p = G l q → k = l
  apply_eq : ∀ i k, ∀ t ∈ Ioo lo hi, C i k (Circle.exp t) = G k (t, w i k t)
  differentiableAt : ∀ i k, ∀ t ∈ Ioo lo hi, DifferentiableAt ℝ (w i k) t
  abs_height_lt : ∀ i k, ∀ t ∈ Ioo lo hi, |w i k t| < 1
  mem_iff : ∀ i k, ∀ t ∈ Ioo lo hi, ∀ y, |y| < 1 → (G k (t, y) ∈ circleSet (C i) ↔ y = w i k t)
  width : hi - lo ≤ 2 * Real.pi
  times : ∀ k, lo < τ 0 k ∧ τ 0 k < τ 1 k ∧ τ 1 k < τ 2 k ∧ τ 2 k < hi
  before : ∀ k, ∀ t ∈ Ioo lo (τ 0 k), w 0 k t < w 2 k t ∧ w 2 k t < w 1 k t
  after : ∀ k, ∀ t ∈ Ioo (τ 2 k) hi, w 1 k t < w 2 k t ∧ w 2 k t < w 0 k t
  third : ∀ k, ∀ t ∈ Ioo lo hi, w 0 k t = w 2 k t → t = τ 2 k
  outer : ∀ k, ∀ t ∈ Ioo lo hi, ∀ y, |y| < 1 → (∀ i, w i k t < y) ∨ (∀ i, y < w i k t) →
    G k (t, y) ∈ connectedComponentIn (⋃ i, circleSet (C i))ᶜ z

namespace IsTripleWindow

variable [RiemannSurface S] {C : Fin 3 → Fin d → Circle → S} {G : Fin d → ℝ × ℝ → S}
  {w : Fin 3 → Fin d → ℝ → ℝ} {lo hi : ℝ} {τ : Fin 3 → Fin d → ℝ} {z : S}
  (h : IsTripleWindow C G w lo hi τ z) (hC : ∀ i, IsCurveFamily (C i)) {f : S → ℤ}
  (hf : ∀ u ∈ (⋃ i, circleSet (C i))ᶜ,
    ∀ v ∈ connectedComponentIn (⋃ i, circleSet (C i))ᶜ u, f v = f u)

include h hC hf

/-- **The jump across a graph** is the value above less the value below, up to the next graphs. -/
theorem sub_eq {i : Fin 3} {k : Fin d} {t : ℝ} (ht : t ∈ Ioo lo hi) {n : ℤ}
    (hn : HasJump f (C i k) t n) {y₁ y₂ : ℝ} (h₁ : -1 < y₁) (h₁' : y₁ < w i k t)
    (h₂' : w i k t < y₂) (h₂ : y₂ < 1) (hoff : ∀ j ≠ i, w j k t ∉ Icc y₁ y₂) :
    f (G k (t, y₂)) - f (G k (t, y₁)) = n := by
  have hcl : ∀ i j, IsClosed (range (C i j)) := fun i j =>
    (isCompact_range ((hC i).continuous j)).isClosed
  have hcs : ∀ i, IsClosed (circleSet (C i)) := fun i => isClosed_iUnion_of_finite (hcl i)
  refine (h.isBand k).sub_eq_of_segment (h.isPositiveAt k) (isClosed_iUnion_of_finite hcs) hf
    (hC i) (h.differentiableAt i k t ht) ?_ hn
    (C' := (⋃ j ∈ {j | j ≠ k}, range (C i j)) ∪ ⋃ j ∈ {j | j ≠ i}, circleSet (C j))
    (((Set.toFinite _).isClosed_biUnion fun j _ => hcl i j).union
      ((Set.toFinite _).isClosed_biUnion fun j _ => hcs j)) ?_ ?_ h₁ h₁' h₂' h₂ ?_
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using h.apply_eq i k s hs
  · refine iUnion_subset fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · refine iUnion_subset fun l => ?_
      rcases eq_or_ne l k with rfl | hl
      · exact subset_union_left
      · exact (subset_biUnion_of_mem (u := fun l => range (C j l)) hl).trans
          (subset_union_left.trans subset_union_right)
    · exact (subset_biUnion_of_mem (u := fun j => circleSet (C j)) hj).trans
        (subset_union_right.trans subset_union_right)
  · rintro (hm | hm)
    · obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 hm
      rw [← h.apply_eq i k t ht] at hm
      exact disjoint_left.1 ((hC i).disjoint hl) hm (mem_range_self _)
    · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
      refine hoff j hj ?_
      rw [← (h.mem_iff j k t ht _ (h.abs_height_lt i k t ht)).1 hm]
      exact ⟨h₁'.le, h₂'.le⟩
  · intro r hr hne hm
    obtain ⟨j, hm⟩ := mem_iUnion.1 hm
    have hr1 : |r| < 1 := abs_lt.2 ⟨h₁.trans_le hr.1, hr.2.trans_lt h₂⟩
    have := (h.mem_iff j k t ht r hr1).1 hm
    rcases eq_or_ne j i with rfl | hj
    · exact hne this
    · exact hoff j hj (this ▸ hr)

omit [RiemannSurface S] hC in
/-- The values above and below the graphs are that at the basepoint. -/
theorem apply_outer {k : Fin d} {t : ℝ} (ht : t ∈ Ioo lo hi) {y : ℝ} (hy : |y| < 1)
    (hout : (∀ i, w i k t < y) ∨ ∀ i, y < w i k t) : f (G k (t, y)) = f z := by
  have hm := h.outer k t ht y hy hout
  exact hf z (connectedComponentIn_nonempty_iff.1 ⟨_, hm⟩) _ hm

/-- On a fibre with the graphs in the order `p`, `q`, `r` a function without negative values that
vanishes at the basepoint jumps up across the first graph and down across the last. -/
theorem jumps_of_order {k : Fin d} {t : ℝ} (ht : t ∈ Ioo lo hi)
    (h0 : ∀ y, |y| < 1 → G k (t, y) ∉ ⋃ i, circleSet (C i) → 0 ≤ f (G k (t, y))) (hz : f z = 0)
    {n : Fin 3 → ℤ} (hn : ∀ i, HasJump f (C i k) t (n i)) {p q r : Fin 3}
    (hall : ∀ i, i = p ∨ i = q ∨ i = r) (hpq : w p k t < w q k t) (hqr : w q k t < w r k t) :
    0 ≤ n p ∧ n r ≤ 0 ∧ n p + n q + n r = 0 := by
  obtain ⟨hp, -⟩ := abs_lt.1 (h.abs_height_lt p k t ht)
  obtain ⟨-, hr⟩ := abs_lt.1 (h.abs_height_lt r k t ht)
  obtain ⟨y₀, hy₀, hy₀'⟩ := exists_between hp
  obtain ⟨y₁, hy₁, hy₁'⟩ := exists_between hpq
  obtain ⟨y₂, hy₂, hy₂'⟩ := exists_between hqr
  obtain ⟨y₃, hy₃, hy₃'⟩ := exists_between hr
  have hoff : ∀ y, |y| < 1 → y ≠ w p k t → y ≠ w q k t → y ≠ w r k t → 0 ≤ f (G k (t, y)) := by
    refine fun y hy hyp hyq hyr => h0 y hy fun hm => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    have := (h.mem_iff i k t ht y hy).1 hi
    rcases hall i with rfl | rfl | rfl
    exacts [hyp this, hyq this, hyr this]
  have e₀ : f (G k (t, y₀)) = 0 := (h.apply_outer hf ht (abs_lt.2 ⟨hy₀, by linarith⟩)
    (Or.inr fun i => by rcases hall i with rfl | rfl | rfl <;> linarith)).trans hz
  have e₃ : f (G k (t, y₃)) = 0 := (h.apply_outer hf ht (abs_lt.2 ⟨by linarith, hy₃'⟩)
    (Or.inl fun i => by rcases hall i with rfl | rfl | rfl <;> linarith)).trans hz
  have e₁ := hoff y₁ (abs_lt.2 ⟨by linarith, by linarith⟩) hy₁.ne' hy₁'.ne (by linarith)
  have e₂ := hoff y₂ (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith) hy₂.ne' hy₂'.ne
  have j₀ := h.sub_eq hC hf ht (hn p) hy₀ hy₀' hy₁ (by linarith) fun j hj hm => by
    rcases hall j with rfl | rfl | rfl
    exacts [hj rfl, by linarith [hm.2], by linarith [hm.2]]
  have j₁ := h.sub_eq hC hf ht (hn q) (by linarith) hy₁' hy₂ (by linarith) fun j hj hm => by
    rcases hall j with rfl | rfl | rfl
    exacts [by linarith [hm.1], hj rfl, by linarith [hm.2]]
  have j₂ := h.sub_eq hC hf ht (hn r) (by linarith) hy₂' hy₃ hy₃' fun j hj hm => by
    rcases hall j with rfl | rfl | rfl
    exacts [by linarith [hm.1], by linarith [hm.1], hj rfl]
  omega

/-- **Before the crossings** a function without negative values on the fibre that vanishes at the
basepoint jumps up across the first curve and down across the second. -/
theorem before_crossings {k : Fin d} {t : ℝ} (ht : t ∈ Ioo lo (τ 0 k))
    (h0 : ∀ y, |y| < 1 → G k (t, y) ∉ ⋃ i, circleSet (C i) → 0 ≤ f (G k (t, y))) (hz : f z = 0)
    {n : Fin 3 → ℤ} (hn : ∀ i, HasJump f (C i k) t (n i)) :
    0 ≤ n 0 ∧ n 1 ≤ 0 ∧ n 0 + n 2 + n 1 = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.times k
  exact h.jumps_of_order hC hf ⟨ht.1, by linarith [ht.2]⟩ h0 hz hn (by decide)
    (h.before k t ht).1 (h.before k t ht).2

/-- **After the crossings** it jumps up across the second curve and down across the first. -/
theorem after_crossings {k : Fin d} {t : ℝ} (ht : t ∈ Ioo (τ 2 k) hi)
    (h0 : ∀ y, |y| < 1 → G k (t, y) ∉ ⋃ i, circleSet (C i) → 0 ≤ f (G k (t, y))) (hz : f z = 0)
    {n : Fin 3 → ℤ} (hn : ∀ i, HasJump f (C i k) t (n i)) :
    0 ≤ n 1 ∧ n 0 ≤ 0 ∧ n 1 + n 2 + n 0 = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.times k
  exact h.jumps_of_order hC hf ⟨by linarith [ht.1], ht.2⟩ h0 hz hn (by decide)
    (h.after k t ht).1 (h.after k t ht).2

end IsTripleWindow

end FurtherProofs.ContactClass
