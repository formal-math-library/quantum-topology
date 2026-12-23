/-
The regions of a closed up bordered diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.EulerMeasure
import Canon.Lemmas.FloerTheory.BorderedPairing.GluedEuler
import Canon.Lemmas.FurtherProofs.BorderedRigid.ClosingCorners

/-!
# Regions of closed up diagrams

A region of a bordered diagram has in a closed surface its own corners and one for each side of
the end of an arc in it.  So the Euler measure of a function is that of its extension by zero, and
the regions of a nice diagram away from the basepoint are bigons and squares.

## Main results

* `FurtherProofs.BorderedRigid.IsClosing.cornerCount_eq`: the corners.
* `FurtherProofs.BorderedRigid.IsClosing.eulerMeasure_extend`: the Euler measure is kept.
* `FurtherProofs.BorderedRigid.IsClosing.isNice`: nice diagrams have nice closings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Cells
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedPairing FloerTheory.BorderedNice

noncomputable section

namespace FurtherProofs.BorderedRigid

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {Y : Type}
  [TopologicalSpace Y] [ChartedSpace ℂ Y] {d : ℕ}
  {s e : OpenPartialHomeomorph H.Surface Y} {P : CurvePair Y d} {c : Fin (4 * k) → Y}

omit [ChartedSpace ℂ Y] in
/-- The extension of an indicator is that of the image. -/
theorem extend_indicator {R : Set H.Surface} (hR : R ⊆ s.source) :
    extend s (R.indicator 1) = (s '' R).indicator 1 := by
  classical
  funext y
  by_cases hy : y ∈ s.target
  · rw [extend, indicator_of_mem hy, Function.comp_apply, indicator_apply, indicator_apply]
    refine if_congr ⟨fun h => ⟨_, h, s.right_inv hy⟩, ?_⟩ rfl rfl
    rintro ⟨a, ha, rfl⟩
    rwa [s.left_inv (hR ha)]
  · rw [extend, indicator_of_notMem hy, indicator_of_notMem]
    rintro ⟨a, ha, rfl⟩
    exact hy (s.map_source (hR ha))

/-- A disc with `m` corners is a polygon. -/
theorem isPolygonRegion_of_cornerCount [RiemannSurface Y] {y : Y} (hy : y ∈ P.off) {m : ℕ}
    (hm : m ≠ 0) (hball : Nonempty (P.regionOf y ≃ₜ ball (0 : ℂ) 1))
    (hc : cornerCount (P.circles false) (P.circles true) (P.regionOf y) = m) :
    Manifold3.IsPolygonRegion univ (P.union false) (P.union true) m (P.regionOf y) := by
  refine ⟨⟨y, ⟨mem_univ y, hy⟩, by rw [← Set.compl_eq_univ_sdiff]; rfl⟩, hball,
    fun p => CornerChart.onUniv (P.frame p).chart, fun p => P.isCrossingChart_frame p, ?_⟩
  rw [P.cornerCount_eq hy, Set.ncard] at hc
  have htop : {e : P.Dart | P.cornerRegion e = P.regionOf y}.encard ≠ ⊤ := fun ht => hm (by
    rw [← hc, ht, ENat.toNat_top])
  rw [← hc, ENat.natCast_toNat htop]
  refine congrArg Set.encard (Set.ext fun (e : P.Dart) => ?_)
  have hset : cornerSet (CornerChart.onUniv (P.frame e.1).chart) e.2 = P.quarter e := by
    rw [cornerSet, CurvePair.quarter]
    rfl
  show cornerSet (CornerChart.onUniv (P.frame e.1).chart) e.2 ⊆ P.regionOf y ↔
    P.cornerRegion e = P.regionOf y
  rw [hset, ← P.cornerPoint_mem_regionOf_iff]
  refine ⟨fun he => he (P.cornerPoint_mem_quarter e), fun he q hq => ?_⟩
  rw [CurvePair.regionOf, connectedComponentIn_eq he]
  exact P.quarter_subset_cornerRegion e hq

namespace IsClosing

variable (h : IsClosing H s e P c)
include h

/-- A region of the diagram is homeomorphic to its image. -/
theorem nonempty_homeomorph {R : Set H.Surface} (hR : R ⊆ (H.alphaSet ∪ H.betaSet)ᶜ) :
    Nonempty (R ≃ₜ ↥(s '' R)) :=
  ⟨s.homeomorphOfImageSubsetSource (fun _ ha => h.mem_source (hR ha)) rfl⟩

variable [RiemannSurface Y]

open Classical in
/-- **The corners of a region**: its own and one for each side of the end of an arc. -/
theorem cornerCount_eq (a : H.Surface) :
    cornerCount (P.circles false) (P.circles true)
        (s '' connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) =
      cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
          (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) +
        ((Finset.univ.filter fun q : Fin (4 * k) =>
            H.sectorPoint q.castSucc ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a).card +
          (Finset.univ.filter fun q : Fin (4 * k) =>
            H.sectorPoint q.succ ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a).card) := by
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a
  have hRs : R ⊆ s.source := fun b hb => h.mem_source (connectedComponentIn_subset _ _ hb)
  have hset : {p | IsCrossing (P.circles false) (P.circles true) p} = P.crossings :=
    Set.ext fun p => P.isCrossing_iff
  have hfin := hset.symm ▸ P.finite_crossings_set
  have hsetH : {p | IsCrossing (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) p} =
      H.alphaSet ∩ H.betaSet := Set.ext fun p => isCrossing_iff_mem
  have hfinH := hsetH.symm ▸ BorderedFloer.finite_crossings (H := H)
  have hsum := h.finsum_pointMeasureAt (n := R.indicator 1) indicator_eq_on_regions
    (fun b hb => indicator_of_notMem (fun hR =>
      (connectedComponentIn_subset _ _ hR : b ∈ (H.alphaSet ∪ H.betaSet)ᶜ) hb) _)
    (T := univ)
  simp only [indicator_univ, Pi.one_apply, one_mul] at hsum
  have key : (cornerCount (P.circles false) (P.circles true) (s '' R) : ℚ) =
      cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) R +
        ((Finset.univ.filter fun q : Fin (4 * k) => H.sectorPoint q.castSucc ∈ R).card +
          (Finset.univ.filter fun q : Fin (4 * k) => H.sectorPoint q.succ ∈ R).card) := by
    rw [cornerCount_eq_sum hfin, cornerCount_eq_sum hfinH,
      ← finsum_mem_eq_finite_toFinset_sum _ hfin, ← finsum_mem_eq_finite_toFinset_sum _ hfinH,
      finsum_mem_congr hset fun p _ => rfl, finsum_mem_congr hsetH fun p _ => rfl,
      ← extend_indicator hRs, hsum, mul_add, ← Finset.sum_div, Finset.sum_add_distrib,
      Finset.card_filter, Finset.card_filter]
    have hcast : ∀ g : Fin (4 * k) → H.Surface, ∑ q, ((R.indicator 1 (g q) : ℤ) : ℚ) =
        ((∑ q, if g q ∈ R then 1 else 0 : ℕ) : ℚ) := fun g => by
      push_cast
      exact Finset.sum_congr rfl fun q _ => by
        rw [indicator_apply]
        split_ifs <;> simp
    rw [hcast, hcast]
    ring
  exact_mod_cast key

/-- **The Euler measure** of a function is that of its extension. -/
theorem eulerMeasure_extend {n : H.Surface → ℤ} (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
    ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a) :
    FloerAnalysis.eulerMeasure (P.circles false) (P.circles true) (extend s n) =
      H.eulerMeasure n := by
  classical
  have hf := h.isRegionConstant hn
  have hval : ∀ {X : Type} {f : X → ℤ} {R : Set X} {x : X}, x ∈ R → (∀ z ∈ R, f z = f x) →
      regionValue f R = f x := fun {X f R x} hx hR => by
    rw [regionValue, dif_pos ⟨x, hx⟩]
    exact hR _ (Exists.choose_spec _)
  have hsub : ∀ R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet),
      R ⊆ s.source := by
    intro R hR b hb
    obtain ⟨a, -, rfl⟩ := exists_eq_component hR
    exact h.mem_source (connectedComponentIn_subset _ _ hb)
  rw [eulerMeasure_eq_sum hn, ← finsum_mem_eq_finite_toFinset_sum, FloerAnalysis.eulerMeasure]
  trans ∑ᶠ R ∈ (fun R => s '' R) ''
      regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet),
    (regionValue (extend s n) R : ℚ) * ((AlgebraicTopology.eulerCharacteristic ↥R : ℚ) -
      (cornerCount (P.circles false) (P.circles true) R : ℚ) / 4)
  · refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun R => ⟨?_, ?_⟩)
    · rintro ⟨⟨y, hy, rfl⟩, h0⟩
      refine ⟨?_, h0⟩
      by_cases hys : y ∈ s.target
      · obtain ⟨a, ha, rfl⟩ := h.exists_eq_of_mem_target hy hys
        exact ⟨_, ⟨a, by rwa [BorderedFloer.offCurves_eq], by rw [BorderedFloer.offCurves_eq]⟩,
          (h.regionOf_eq ha).symm⟩
      · refine absurd ?_ h0
        simp only
        rw [hval (mem_connectedComponentIn hy) (hf y hy), extend, indicator_of_notMem hys]
        simp
    · rintro ⟨⟨R, hR, rfl⟩, h0⟩
      refine ⟨?_, h0⟩
      obtain ⟨a, ha, rfl⟩ := exists_eq_component hR
      exact ⟨s a, (h.mem_off_iff (h.mem_source ha)).2 ha, h.regionOf_eq ha⟩
  · rw [finsum_mem_image fun R hR R' hR' =>
      (s.injOn.image_eq_image_iff (hsub R hR) (hsub R' hR')).1]
    refine finsum_mem_congr rfl fun R hR => ?_
    obtain ⟨a, ha, rfl⟩ := exists_eq_component hR
    have hoff : s a ∈ P.off := (h.mem_off_iff (h.mem_source ha)).2 ha
    obtain ⟨φ⟩ := h.nonempty_homeomorph (connectedComponentIn_subset _ a)
    rw [hval (mem_connectedComponentIn ha) (hn a ha), ← h.regionOf_eq ha,
      hval (R := P.regionOf (s a)) (mem_connectedComponentIn hoff) (hf _ hoff),
      extend_apply (h.mem_source ha), regionMeasure, h.regionOf_eq ha, h.cornerCount_eq a,
      AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph φ]
    push_cast
    ring

/-- **The closing of a nice diagram is nice** when the zeros of a function are marked that
vanishes along the direction of the basepoint. -/
theorem isNice (hnice : IsNiceBordered H) {n : H.Surface → ℤ}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    (hbase : ∀ a ∈ H.baseRay, n a = 0) : P.IsNice {q ∈ P.off | extend s n q = 0} := by
  classical
  rintro y ⟨-, hy⟩ hdis
  have hreg : connectedComponentIn
      (univ \ (circleSet (P.curve false) ∪ circleSet (P.curve true))) y = P.regionOf y := by
    rw [← Set.compl_eq_univ_sdiff]
    rfl
  rw [hreg] at hdis ⊢
  have hy0 : extend s n y ≠ 0 := fun h0 =>
    disjoint_left.1 hdis (mem_connectedComponentIn hy) ⟨hy, h0⟩
  have hys : y ∈ s.target := by_contra fun hs => hy0 (indicator_of_notMem hs _)
  obtain ⟨a, ha, rfl⟩ := h.exists_eq_of_mem_target hy hys
  rw [extend_apply (h.mem_source ha)] at hy0
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a with hR
  have hRreg : R ∈ regions (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) :=
    ⟨a, by rwa [BorderedFloer.offCurves_eq], by rw [BorderedFloer.offCurves_eq]⟩
  have key : ∀ m : ℕ, m ≠ 0 → Nonempty (R ≃ₜ ball (0 : ℂ) 1) →
      cornerCount (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) R +
        ((Finset.univ.filter fun q : Fin (4 * k) => H.sectorPoint q.castSucc ∈ R).card +
          (Finset.univ.filter fun q : Fin (4 * k) => H.sectorPoint q.succ ∈ R).card) = m →
      Manifold3.IsPolygonRegion univ (P.union false) (P.union true) m (P.regionOf (s a)) := by
    rintro m hm ⟨φ⟩ hc
    refine isPolygonRegion_of_cornerCount hy hm ?_ ?_
    · rw [h.regionOf_eq ha]
      exact ⟨(h.nonempty_homeomorph (connectedComponentIn_subset _ a)).some.symm.trans φ⟩
    · rw [h.regionOf_eq ha, h.cornerCount_eq a, hc]
  rcases hnice.2 a ha (disjoint_left.2 fun b hb hray => hy0 (by rw [← hn a ha b hb, hbase b hray]))
    with ⟨hd, hball, hcor⟩ | ⟨q, q', hq, hrect, hcor⟩
  · have hnone : ∀ j, H.sectorPoint j ∉ R := fun j hj => by
      obtain ⟨φ, -, hpt, -⟩ := exists_sector_angle H j
      refine disjoint_left.1 hd hj ?_
      rw [hpt]
      exact H.endChart.map_target (mem_endChart_target H (by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
        norm_num))
    refine hcor.imp (fun hcor => key 2 two_ne_zero hball ?_)
      fun hcor => key 4 four_ne_zero hball ?_ <;>
    simp only [cornerCount_of_hasCorners hnice.1 hRreg hcor, hnone, Finset.filter_false,
      Finset.card_empty]
  · rw [← hR] at hrect hcor
    obtain ⟨g, hgc, hgi, himg, -⟩ := id hrect
    have hball := (nonempty_homeomorph_rectangle zero_lt_one zero_lt_one hgc hgi).2
    rw [himg] at hball
    have h1 : (Finset.univ.filter fun p : Fin (4 * k) => H.sectorPoint p.castSucc ∈ R) = {q'} := by
      ext p
      simp [sectorPoint_mem_iff hq hrect, Fin.ext_iff, hq]
    have h2 : (Finset.univ.filter fun p : Fin (4 * k) => H.sectorPoint p.succ ∈ R) = {q} := by
      ext p
      simp [sectorPoint_mem_iff hq hrect, Fin.ext_iff]
    refine .inr (key 4 four_ne_zero hball ?_)
    rw [h1, h2, cornerCount_of_hasCorners hnice.1 hRreg hcor]
    rfl

end IsClosing

end FurtherProofs.BorderedRigid
