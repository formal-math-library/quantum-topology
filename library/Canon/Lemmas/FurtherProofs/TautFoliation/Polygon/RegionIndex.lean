/-
The index of the classes whose domain is one polygon without curves inside.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.FloerAnalysis.NICE.PolygonModel

/-!
# The index of a polygon that is one region

Let a domain be one on a closed disc and zero outside, with convex corners, and let no curve enter
the disc.  Its Euler measure is one less a quarter of its corners, and each corner is a point of
exactly one of the ends of the class, so the index is one, whatever the other points are.

## Main results

* `FurtherProofs.TautFoliation.isCorner_or_eq_zero`: the crossings.
* `FurtherProofs.TautFoliation.eulerMeasure_add_pointMeasure_eq_one`: the index.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Metric Filter SymmetricProductSpace
open HeegaardFloer FloerAnalysis FloerAnalysis.Cells FloerAnalysis.Cells.CurvePair
open Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {P : CurvePair S d} {f : S → ℤ} {e : ℂ → S}

/-- The points of an axis of a frame are on the curves. -/
theorem axis_notMem_off (p : P.Crossing) (j : ZMod 4) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    (P.frame p).chart.symm ((s : ℂ) * dir j) ∉ P.off := by
  have hd : ‖dir j‖ = 1 := by simp [dir]
  have hz : (s : ℂ) * dir j ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hd, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact hs1
  obtain ⟨h1, h2⟩ := (P.frame p).mem_union_iff _ hz
  rw [P.mem_off_iff, Bool.forall_bool, h1, h2]
  rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    simp [dir, show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
      show (3 : ZMod 4).val = 3 from rfl, pow_succ]

/-- **The crossings of a polygon without curves inside**: each is a corner or outside. -/
theorem isCorner_or_eq_zero (h : P.IsPolygonDisc f e) (hoff : interior (P.polygonSet f) ⊆ P.off)
    (p : P.Crossing) : P.IsCorner f p ∨ ∀ k, P.dartValue f (p, k) = 0 := by
  have h01 : ∀ k, P.dartValue f (p, k) ≠ 1 → P.dartValue f (p, k) = 0 := fun k hk =>
    (h.zero_or_one _ (P.cornerPoint_mem_off (p, k))).resolve_right hk
  by_cases hall : ∀ k, P.dartValue f (p, k) = 0
  · exact Or.inr hall
  push Not at hall
  obtain ⟨j, hj⟩ := hall
  have hj1 : P.dartValue f (p, j) = 1 := by_contra fun h' => hj (h01 j h')
  have hnext : ∀ k, P.dartValue f (p, k) = 1 → P.dartValue f (p, k - 1) ≠ 1 := fun k hk hk' =>
    axis_notMem_off p k one_half_pos one_half_lt_one
      (hoff ((P.axis_spec h.const p k one_half_pos one_half_lt_one).1 hk hk'))
  have hj3 : P.dartValue f (p, j + 3) ≠ 1 := by
    have := hnext j hj1
    rwa [(show ∀ a : ZMod 4, a - 1 = a + 3 by decide) j] at this
  have hj2 : P.dartValue f (p, j + 1) ≠ 1 := fun h' => by
    have := hnext _ h'
    rw [(show ∀ a : ZMod 4, a + 1 - 1 = a by decide) j] at this
    exact this hj1
  refine Or.inl ⟨j, hj1, fun k hk => ?_⟩
  rcases (show ∀ a b : ZMod 4, b = a ∨ b = a + 1 ∨ b = a + 2 ∨ b = a + 3 by decide) j k
    with rfl | rfl | rfl | rfl
  · exact absurd rfl hk
  · exact hj2
  · intro hj'
    have hp0 := P.axis_mem_closure_quarter p j j (Or.inl rfl) le_rfl one_pos
    rw [Complex.ofReal_zero, zero_mul, (P.frame p).symm_zero] at hp0
    have hpK : (p : S) ∈ P.polygonSet f := closure_mono (fun r (hr : r ∈ P.quarter (p, j)) =>
      (⟨P.quarter_subset_off _ hr, (P.eq_dartValue_of_mem_quarter h.const hr).trans hj1⟩ :
        r ∈ P.off ∧ f r = 1)) hp0
    obtain ⟨ζ, hζ, hζp⟩ : (p : S) ∈ e '' sphere 0 1 := h.image_sphere ▸
      ⟨subset_closure hpK, fun hi => P.mem_off_iff.1 (hoff hi) false p.2.1⟩
    exact h.not_hasOppositeQuarters hζ p hζp ⟨j, hj1, hj2, hj', hj3⟩
  · exact hj3

/-- The open disc of a polygon without curves inside is one region, where the function is one. -/
theorem image_ball_eq (h : P.IsPolygonDisc f e) (hoff : interior (P.polygonSet f) ⊆ P.off) {w : S}
    (hw : w ∈ P.off) (hw1 : f w = 1) :
    e '' ball 0 1 = P.regionOf w ∧ ∀ q ∈ P.off, q ∉ P.regionOf w → f q = 0 := by
  have hint : ∀ q ∈ P.off, f q = 1 → q ∈ e '' ball 0 1 := fun q hq h1 => by
    have hi := P.mem_interior_polygonSet h.const hq h1
    obtain ⟨ζ, hζ, rfl⟩ := h.image_closedBall.superset (interior_subset hi)
    refine ⟨ζ, ?_, rfl⟩
    by_contra hb
    have hs : ζ ∈ sphere (0 : ℂ) 1 := le_antisymm (mem_closedBall.1 hζ) (not_lt.1 hb)
    exact (h.mem_frontier hs).2 hi
  have hball : e '' ball 0 1 ⊆ P.off := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hoff (h.mem_interior hζ)
  have hone : ∀ q ∈ e '' ball 0 1, f q = 1 := by
    rintro _ ⟨ζ, hζ, rfl⟩
    by_contra hne
    exact P.notMem_polygonSet h.const (hoff (h.mem_interior hζ)) hne
      (interior_subset (h.mem_interior hζ))
  have heq : e '' ball 0 1 = P.regionOf w := by
    refine Subset.antisymm ?_ fun q hq => hint q (connectedComponentIn_subset _ _ hq)
      ((h.const w hw q hq).trans hw1)
    exact ((convex_ball 0 1).isPreconnected.image e (h.continuousOn.mono
      ball_subset_closedBall)).subset_connectedComponentIn (hint w hw hw1) hball
  refine ⟨heq, fun q hq hqw => (h.zero_or_one q hq).resolve_right fun h1 => hqw ?_⟩
  exact heq ▸ hint q hq h1

/-- **The index of a polygon without curves inside** is one, for any two tuples on the tori whose
difference is seen at the corners. -/
theorem eulerMeasure_add_pointMeasure_eq_one [CompactSpace S] (h : P.IsPolygonDisc f e)
    (hoff : interior (P.polygonSet f) ⊆ P.off) {w : S} (hw : w ∈ P.off) (hw1 : f w = 1)
    {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hy : y ∈ torus (P.circles false) ∩ torus (P.circles true)) (hdef : P.HasDefect x y f) :
    eulerMeasure (P.circles false) (P.circles true) f +
      pointMeasure (P.circles false) (P.circles true) f x +
      pointMeasure (P.circles false) (P.circles true) f y = 1 := by
  classical
  have : Fintype P.Dart := Fintype.ofFinite _
  obtain ⟨hball, h0⟩ := image_ball_eq h hoff hw hw1
  set a := P.circles false
  set b := P.circles true
  have hR : P.regionOf w ∈ regions a b := ⟨w, hw, rfl⟩
  have hval : ∀ R ∈ regions a b, regionValue f R = if R = P.regionOf w then 1 else 0 := by
    rintro _ ⟨q, hq, rfl⟩
    have hne : (connectedComponentIn (offCurves a b) q).Nonempty := ⟨q, mem_connectedComponentIn hq⟩
    have hf : regionValue f (connectedComponentIn (offCurves a b) q) = f q := by
      rw [regionValue, dif_pos hne]
      exact h.const q hq _ hne.some_mem
    rw [hf]
    split_ifs with hqw
    · have : w ∈ connectedComponentIn (offCurves a b) q := hqw ▸ mem_connectedComponentIn hw
      rw [← hw1]
      exact (h.const q hq w this).symm
    · exact h0 q hq fun hq' => hqw (connectedComponentIn_eq hq').symm
  have hχ : AlgebraicTopology.eulerCharacteristic ↥(P.regionOf w) = 1 := by
    refine eulerCharacteristic_of_homeomorph_ball ?_
    have hE := (continuousOn_iff_continuous_domRestrict.1 h.continuousOn).isClosedEmbedding
      (injOn_iff_injective.1 h.injOn)
    have hE' : IsEmbedding ((ball (0 : ℂ) 1).domRestrict e) :=
      hE.isEmbedding.comp (IsEmbedding.inclusion ball_subset_closedBall)
    exact ⟨((Homeomorph.setCongr (hball.symm.trans (range_domRestrict e _).symm))).trans
      hE'.toHomeomorph.symm⟩
  have hdart : ∀ g : P.Dart, P.dartValue f g =
      if P.cornerRegion g = P.regionOf w then 1 else 0 := by
    intro g
    split_ifs with hg
    · exact (h.const w hw _ (P.cornerPoint_mem_regionOf_iff.2 hg)).trans hw1
    · exact h0 _ (P.cornerPoint_mem_off g) (mt P.cornerPoint_mem_regionOf_iff.1 hg)
  have heuler : eulerMeasure a b f = 1 - ((∑ g, P.dartValue f g : ℤ) : ℚ) / 4 := by
    rw [eulerMeasure, finsum_eq_single _ (P.regionOf w) fun R hne => ?_]
    · rw [finsum_eq_if, if_pos hR, hval _ hR, if_pos rfl, hχ, P.cornerCount_eq hw]
      simp only [hdart, Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
      push_cast
      ring
    · rw [finsum_eq_if]
      split_ifs with hR'
      · rw [hval R hR', if_neg hne, Int.cast_zero, zero_mul]
      · rfl
  have hsum : ∑ g, P.dartValue f g = (∑ g with P.vertexSet x g, P.dartValue f g) +
      ∑ g with P.vertexSet y g, P.dartValue f g := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rcases isCorner_or_eq_zero h hoff g.1 with hc | hz
    · have hiff : P.vertexSet x g ↔ ¬ P.vertexSet y g := h.mem_iff_of_isCorner hx.1 hy.1 hdef hc
      by_cases hgx : P.vertexSet x g
      · rw [if_pos hgx, if_neg (hiff.1 hgx), add_zero]
      · rw [if_neg hgx, if_pos (not_not.1 fun h' => hgx (hiff.2 h')), zero_add]
    · simp [hz g.2]
  have hx' := sum_vertexSet_eq h.const hx
  have hy' := sum_vertexSet_eq h.const hy
  rw [heuler, hsum, Int.cast_add]
  linarith

/-- Every component of the surface without one family has a region outside a polygon that has a
corner and no curves inside. -/
theorem exists_mem_component_eq_zero (h : P.IsPolygonDisc f e)
    (hoff : interior (P.polygonSet f) ⊆ P.off) {p₀ : P.Crossing} (hp₀ : P.IsCorner f p₀) (c : Bool)
    {p : S} (hp : p ∉ P.union c) :
    ∃ q ∈ connectedComponentIn (P.union c)ᶜ p, q ∈ P.off ∧ f q = 0 := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  by_contra! hno
  set C := connectedComponentIn (P.union c)ᶜ p
  have hU : IsOpen (P.union c)ᶜ := (P.isClosed_union c).isOpen_compl
  have hpC : p ∈ C := mem_connectedComponentIn hp
  have hCK : C ⊆ interior (P.polygonSet f) := fun q hq =>
    P.mem_interior_of_forall hU.connectedComponentIn
      (fun r hr hr' => (h.zero_or_one r hr').resolve_left (hno r hr hr')) hq
  have hp1 : f p = 1 := (h.zero_or_one p (hoff (hCK hpC))).resolve_left (hno p hpC (hoff (hCK hpC)))
  have h0 := (image_ball_eq h hoff (hoff (hCK hpC)) hp1).2
  have hRC : P.regionOf p ⊆ C := connectedComponentIn_mono _ fun q hq => P.mem_off_iff.1 hq c
  obtain ⟨j, hj, hj'⟩ := hp₀
  obtain ⟨q, hq, ⟨hqK, hqc⟩, hqp⟩ := mem_closure_iff_nhds.1
    ((P.frontier_of_corner h.const p₀ hj hj').2.2 (!c)) _ (P.eventually_eq_of_mem_crossings p₀)
  have hqU : q ∉ P.union c := fun hqc' => hqp (hq (by cases c; exacts [⟨hqc', hqc⟩, ⟨hqc, hqc'⟩]))
  have hqC : q ∈ closure C := closure_mono (fun r (hr : r ∈ P.off ∧ f r = 1) => hRC (by
    by_contra hr'
    exact zero_ne_one ((h0 r hr.1 hr').symm.trans hr.2))) (isClosed_closure.frontier_subset hqK)
  obtain ⟨r, hr, hrC⟩ := mem_closure_iff_nhds.1 hqC _
    (hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hqU))
  refine hqK.2 (hCK ?_)
  rw [show C = connectedComponentIn (P.union c)ᶜ q from
    (connectedComponentIn_eq hrC).trans (connectedComponentIn_eq hr).symm]
  exact mem_connectedComponentIn hqU

end FurtherProofs.TautFoliation
