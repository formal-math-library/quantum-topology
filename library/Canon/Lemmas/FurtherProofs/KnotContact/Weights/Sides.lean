/-
The boundary of a disc on a link, left and right of its last puncture.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.PureEnds

/-!
# Sides of discs

A boundary arc of a disc on a link lies over the knot or over the point.  If no chord at a finite
puncture has its left edge over the point, only the arc right of all punctures can lie there.

## Main results

* `KnotContact.LinkCoordinates.IsFramedDisc.mem_conormalCone`
* `KnotContact.LinkCoordinates.IsFramedDisc.mem_fibreCone`
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type*} {u : ℂ → Phase}
  {x : ι → ℝ} {e : ι → S.FramedChord} {c : S.FramedChord}

/-- Limits of points over the knot are not over the point. -/
theorem fst_ne_of_tendsto (S : LinkCoordinates K p) {α : Type*} {l : Filter α} [l.NeBot]
    {v : α → Phase} {y : Phase} (hv : ∀ᶠ t in l, v t ∈ conormalCone K)
    (hy : Tendsto (fun t => unitCovector (v t)) l (𝓝 y)) : y.1 ≠ p := by
  have hK : IsClosed (range (K 0)) := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).isClosed
  obtain ⟨s, hs⟩ := hK.mem_of_tendsto ((continuous_fst.tendsto y).comp hy)
    (hv.mono fun t ht => ht.2.imp fun s hs => hs.1)
  exact hs ▸ S.ne s

/-- Left of a puncture the boundary is over the knot, if no puncture has a left edge over the
point. -/
theorem IsFramedDisc.mem_conormalCone [Finite ι] (h : S.IsFramedDisc u x e c)
    (he : ∀ i, ((e i).curve Real.pi).1 ≠ p) {t : ℝ} (ht : ∀ i, t ≠ x i) {i : ι} (hi : t < x i) :
    u t ∈ conormalCone K := by
  refine (h.boundary t ht).resolve_right fun h0 => ?_
  obtain ⟨i, hi, hmin⟩ := exists_min_image {i | t < x i} x (toFinite _) ⟨i, hi⟩
  exact he i (h.fst_eq_of_tendsto isPreconnected_Ico (fun s hs j hj =>
    (hmin j ((hs.1.trans_eq hj).lt_of_ne (ht j))).not_gt (hj ▸ hs.2)) (left_mem_Ico.2 hi) h0.1
      (Ico_mem_nhdsLT hi) (h.tendsto_left_right i).1)

/-- Right of the last puncture the boundary is over the point, if its chord has its right edge
there. -/
theorem IsFramedDisc.mem_fibreCone (h : S.IsFramedDisc u x e c) {i : ι} (hi : ∀ j, x j ≤ x i)
    (he : ((e i).curve 0).1 = p) {t : ℝ} (ht : x i < t) : u t ∈ fibreCone p := by
  have hx (s : ℝ) (hs : s ∈ Ioc (x i) t) (j : ι) : s ≠ x j := ((hi j).trans_lt hs.1).ne'
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Ioc (x i) t, (u r).1 = p := by
    by_contra! hcon
    exact S.fst_ne_of_tendsto (mem_of_superset (Ioc_mem_nhdsGT ht) fun r hr =>
      (h.boundary r (hx r hr)).resolve_right fun h1 => hcon r hr h1.1) (h.tendsto_left_right i).2 he
  refine (h.boundary t (hx t (right_mem_Ioc.2 ht))).resolve_left fun ⟨_, s, hs, _⟩ =>
    S.ne s (hs.trans ?_)
  exact (h.fst_eq_of_tendsto isPreconnected_Ioc hx hr hr0 (mem_pure.2 (right_mem_Ioc.2 ht))
    (tendsto_pure_nhds (fun s : ℝ => unitCovector (u s)) t) :)

end KnotContact.LinkCoordinates

end
