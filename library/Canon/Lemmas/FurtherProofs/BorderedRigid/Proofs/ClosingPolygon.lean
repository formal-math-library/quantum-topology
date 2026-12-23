/-
Rigid domains of a nice bordered diagram are polygons of a closed surface.
-/
import Canon.Lemmas.BorderedFloer.Boundedness.PositiveDomains
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.CountAtProduct
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape
import Canon.Lemmas.FurtherProofs.BorderedRigid.ClosingRegions

/-!
# Polygons of closed up diagrams

Let a nice bordered diagram be closed up along a circle about the puncture, and let two generators
be completed to tuples with one point on every circle, by the end of one arc each and common
points elsewhere.  A non-negative domain between the generators whose sectors jump exactly at
these two ends is, extended by zero, a nice domain between the tuples.  If its index is one, it is
an embedded empty bigon or square.

## Main definitions

* `FurtherProofs.BorderedRigid.IsClosedPair`: the completed generators.

## Main results

* `FurtherProofs.BorderedRigid.IsClosing.hasDefect`: the corners of the extended domain.
* `FurtherProofs.BorderedRigid.IsClosing.exists_polygon`: it is an embedded polygon.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Cells
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedPairing SymmetricProductSpace

noncomputable section

namespace FurtherProofs.BorderedRigid

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {Y : Type}
  [TopologicalSpace Y] [ChartedSpace ℂ Y] {d : ℕ}

/-- The tuples `z` and `w`, with one point on every circle, complete the generators `x` and `y` by
the ends `i` and `j` and by common points away from the diagram. -/
structure IsClosedPair (s e : OpenPartialHomeomorph H.Surface Y) (P : CurvePair Y d)
    (c : Fin (4 * k) → Y) (x y : H.Generator) (i j : Fin (4 * k))
    (z w : SymmetricProductSpace Y d) : Prop where
  /-- The first tuple has one point on every circle. -/
  first_mem : z ∈ torus (P.circles false) ∩ torus (P.circles true)
  /-- So has the second. -/
  second_mem : w ∈ torus (P.circles false) ∩ torus (P.circles true)
  /-- In the diagram the first tuple is the first generator. -/
  first_iff : ∀ a ∈ H.alphaSet ∩ H.betaSet, (e a ∈ points z ↔ a ∈ x.1)
  /-- The second is the second. -/
  second_iff : ∀ a ∈ H.alphaSet ∩ H.betaSet, (e a ∈ points w ↔ a ∈ y.1)
  /-- The end in the first tuple. -/
  first_end : ∀ q, c q ∈ points z ↔ q = i
  /-- The end in the second tuple. -/
  second_end : ∀ q, c q ∈ points w ↔ q = j
  /-- Away from the diagram the tuples agree. -/
  common : ∀ p ∈ P.crossings, p ∉ closure s.target → (p ∈ points z ↔ p ∈ points w)

variable {s e : OpenPartialHomeomorph H.Surface Y} {P : CurvePair Y d} {c : Fin (4 * k) → Y}
  {x y : H.Generator} {i j : Fin (4 * k)} {z w : SymmetricProductSpace Y d}

/-- The point measure of a tuple as a sum over the crossings. -/
theorem pointMeasure_eq_finsum {f : Y → ℤ}
    (hz : z ∈ torus (P.circles false) ∩ torus (P.circles true)) :
    pointMeasure (P.circles false) (P.circles true) f z =
      ∑ᶠ p ∈ P.crossings, ({q | q ∈ points z}.indicator 1 p : ℚ) *
        pointMeasureAt (P.circles false) (P.circles true) f p := by
  classical
  obtain ⟨t, ht, -, hinj⟩ := CurvePair.exists_lift_of_mem_torus (P := P) false hz.1
  have hrange : {q | q ∈ points z} = range t := Set.ext fun q => by
    rw [← ht]
    exact mem_points_mk
  have hsub : range t ⊆ P.crossings := fun q hq =>
    CurvePair.mem_crossings_of_mem_points hz (hrange.symm.subset hq)
  unfold pointMeasure
  rw [hrange, ← ht, points_mk, ← Fin.univ_val_map, Multiset.map_map]
  change ∑ i, pointMeasureAt (P.circles false) (P.circles true) f (t i) = _
  rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range
    (f := pointMeasureAt (P.circles false) (P.circles true) f) hinj]
  trans ∑ᶠ p ∈ range t, ((range t).indicator 1 p : ℚ) *
    pointMeasureAt (P.circles false) (P.circles true) f p
  · exact finsum_mem_congr rfl fun p hp => by rw [indicator_of_mem hp, Pi.one_apply, one_mul]
  · refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun p => ?_)
    refine ⟨fun h => ⟨hsub h.1, h.2⟩, fun h => ⟨by_contra fun hp => h.2 ?_, h.2⟩⟩
    simp only
    rw [indicator_of_notMem hp, zero_mul]

open Classical in
/-- Four times the Euler measure and the two point measures are the index sum. -/
theorem indexSum_eq [RiemannSurface Y] [CompactSpace Y] [Fintype P.Dart] {f : Y → ℤ} {W : Set Y}
    (hN : P.IsNice W) (hf : P.IsRegionConstant f) (hW : ∀ q ∈ W, f q = 0)
    (hz : z ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hw : w ∈ torus (P.circles false) ∩ torus (P.circles true)) :
    ((DartMap.indexSum P.dartMap (P.vertexSet z) (P.vertexSet w) (P.dartValue f) : ℤ) : ℚ) =
      4 * (FloerAnalysis.eulerMeasure (P.circles false) (P.circles true) f +
        pointMeasure (P.circles false) (P.circles true) f z +
        pointMeasure (P.circles false) (P.circles true) f w) := by
  rw [DartMap.indexSum, Int.cast_add, Int.cast_add, mul_add, mul_add,
    CurvePair.eulerMeasure_eq hN hf hW, ← CurvePair.sum_vertexSet_eq hf hz,
    ← CurvePair.sum_vertexSet_eq hf hw]
  congr!

namespace IsClosing

variable (h : IsClosing H s e P c) {n : H.Surface → ℤ}
include h

/-- **Every component has a zero.**  In every component of the complement of one family a function
vanishes at a point off the curves, if it does along the direction of the basepoint. -/
theorem exists_zero_mem_component [RiemannSurface Y] (hbase : ∀ a ∈ H.baseRay, n a = 0) (v : Bool)
    {q : Y} (hq : q ∉ P.union v) :
    ∃ r ∈ {q ∈ P.off | extend s n q = 0}, r ∈ connectedComponentIn (P.union v)ᶜ q := by
  have : LocallyConnectedSpace Y := ChartedSpace.locallyConnectedSpace ℂ Y
  obtain ⟨r, hoff, hr⟩ := P.dense_off.exists_mem_open
    ((P.isClosed_union v).isOpen_compl.connectedComponentIn (x := q))
    ⟨q, mem_connectedComponentIn hq⟩
  by_cases hrs : r ∈ s.target
  swap
  · exact ⟨r, ⟨hoff, indicator_of_notMem hrs _⟩, hr⟩
  obtain ⟨a, ha, rfl⟩ := h.exists_eq_of_mem_target hoff hrs
  obtain ⟨b, hb⟩ : H.baseRay.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hbs := DomainFiniteness.baseRay_subset H hb
  have hbβ : b ∉ H.betaSet := fun hβ => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hβ
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj hbs.1
  have hboff : b ∉ H.alphaSet ∪ H.betaSet := fun hu => hu.elim hbs.2 hbβ
  refine ⟨s b, ⟨(h.mem_off_iff (h.mem_source hboff)).2 hboff, ?_⟩, ?_⟩
  · rw [extend_apply (h.mem_source hboff), hbase b hb]
  · rw [connectedComponentIn_eq hr]
    have key : ∀ O : Set H.Surface, IsPreconnected O → a ∈ O → b ∈ O → O ⊆ s.source →
        (∀ x ∈ O, s x ∉ P.union v) → s b ∈ connectedComponentIn (P.union v)ᶜ (s a) :=
      fun O hO ha hb hs hu => (hO.image s (s.continuousOn.mono hs)).subset_connectedComponentIn
        (mem_image_of_mem s ha) (by rintro _ ⟨x, hx, rfl⟩; exact hu x hx) (mem_image_of_mem s hb)
    cases v
    · refine key H.alphaSetᶜ H.connected.1.isPreconnected (fun h' => ha (.inl h')) hbs.2
        (fun x hx => ?_) fun x hx hu => hx ((h.mem_lower x ?_).1 hu)
      · rw [h.source_eq]
        rintro rfl
        exact hx (.inl (.inl rfl))
      · rintro rfl
        exact hx (.inl (.inl rfl))
    · refine key _ H.connected.2.isPreconnected ?_ ?_ (fun x hx => ?_)
        fun x hx hu => hx (.inr ((h.mem_upper x fun h' => hx (.inl h')).1 hu))
      · rintro (h' | h')
        exacts [ha (.inl (.inl (.inl h'))), ha (.inr h')]
      · rintro (h' | h')
        exacts [hbs.2 (.inl (.inl h')), hbβ h']
      · rw [h.source_eq]
        exact fun h' => hx (.inl h')

variable [RiemannSurface Y] (hn : Boundedness.IsPositiveDomain H x y n)
  (h0 : ∀ a ∈ H.alphaSet ∪ H.betaSet, n a = 0)
include hn h0

/-- **The point measures of the tuples** are those of the generators and those of the ends. -/
theorem pointMeasure_closed {u : H.Generator} {l : Fin (4 * k)} {t : SymmetricProductSpace Y d}
    (ht : t ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hu : ∀ a ∈ H.alphaSet ∩ H.betaSet, (e a ∈ points t ↔ a ∈ u.1))
    (hl : ∀ q, c q ∈ points t ↔ q = l) :
    pointMeasure (P.circles false) (P.circles true) (extend s n) t =
      (∑ᶠ a ∈ u.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n a) +
        ((n (H.sectorPoint l.castSucc) : ℚ) + n (H.sectorPoint l.succ)) / 4 := by
  classical
  have hone : ∀ {q}, q ∈ points t → ({q | q ∈ points t}.indicator 1 q : ℚ) = 1 := fun {q} hq =>
    indicator_of_mem (show q ∈ {q | q ∈ points t} from hq) _
  have hzero : ∀ {q}, q ∉ points t → ({q | q ∈ points t}.indicator 1 q : ℚ) = 0 := fun {q} hq =>
    indicator_of_notMem (show q ∉ {q | q ∈ points t} from hq) _
  rw [pointMeasure_eq_finsum ht, h.finsum_pointMeasureAt hn.eq_on_regions h0]
  refine congrArg₂ (· + ·) ?_ ?_
  · trans ∑ᶠ a ∈ u.1, ({q | q ∈ points t}.indicator 1 (e a) : ℚ) *
      pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n a
    · refine finsum_mem_inter_support_eq _ _ _ (Set.ext fun a => ?_)
      refine ⟨fun ha => ⟨(hu a ha.1).1 (by_contra fun hne => ha.2 ?_), ha.2⟩,
        fun ha => ⟨mem_curves_of_mem ha.1, ha.2⟩⟩
      simp only
      rw [hzero hne, zero_mul]
    · exact finsum_mem_congr rfl fun a ha => by
        rw [hone ((hu a (mem_curves_of_mem ha)).2 ha), one_mul]
  · rw [Finset.sum_eq_single l fun q _ hq => by rw [hzero fun hm => hq ((hl q).1 hm), zero_mul]]
    · rw [hone ((hl l).2 rfl), one_mul]
    · exact fun hl => absurd (Finset.mem_univ l) hl

variable (hp : IsClosedPair s e P c x y i j z w)
  (hsec : ∀ q : Fin (4 * k), n (H.sectorPoint q.succ) - n (H.sectorPoint q.castSucc) =
    (if q = j then 1 else 0) - if q = i then 1 else 0)
include hp hsec

/-- **The corners of the extended domain** are those of a domain between the tuples. -/
theorem hasDefect : P.HasDefect z w (extend s n) := by
  classical
  intro p
  have hcount : ∀ u : SymmetricProductSpace Y d, u ∈ torus (P.circles false) →
      ((points u).count (p : Y) : ℤ) = if (p : Y) ∈ points u then 1 else 0 := fun u hu => by
    convert CurvePair.count_points hu (p : Y)
  convert_to _ = (if (p : Y) ∈ points w then (1 : ℤ) else 0) - if (p : Y) ∈ points z then 1 else 0
  · rw [← hcount z hp.first_mem.1, ← hcount w hp.second_mem.1]
  rcases h.crossing_cases p p.2 with ⟨a, ha, hpa⟩ | ⟨q, hq⟩ | hcl
  · rw [h.defect_piece hn.eq_on_regions h0 hn.corners ha hpa.symm, ← hpa, indicator_apply,
      indicator_apply]
    exact congrArg₂ (· - ·) (if_congr (hp.second_iff a ha).symm rfl rfl)
      (if_congr (hp.first_iff a ha).symm rfl rfl)
  · rw [h.defect_end hn.eq_on_regions hq.symm, hsec, ← hq]
    exact congrArg₂ (· - ·) (if_congr (hp.second_end q).symm rfl rfl)
      (if_congr (hp.first_end q).symm rfl rfl)
  · simp only [h.dartValue_eq_zero hn.eq_on_regions hcl, hp.common p p.2 hcl]
    simp

/-- **A rigid domain is an embedded polygon.**  In a nice diagram a domain whose index, with the
point measures at the two ends, is one, extends to an empty bigon or square. -/
theorem exists_polygon [CompactSpace Y] [PreconnectedSpace Y] (hnice : IsNiceBordered H)
    (hindex : H.embeddedIndex x y n [] + ((n (H.sectorPoint i.castSucc) : ℚ) +
      n (H.sectorPoint i.succ) + n (H.sectorPoint j.castSucc) + n (H.sectorPoint j.succ)) / 4 = 1) :
    ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ ∃ (C : NICE.DiscChart Y) (g : ℂ → Y),
      P.IsPolygonDisc (extend s n) g ∧ NICE.IsParametrisationOf C g ∧
      {p : P.Crossing | P.IsCorner (extend s n) p}.ncard = 2 * r ∧
      (∀ q, q ∈ points z ∨ q ∈ points w → q ∉ interior (P.polygonSet (extend s n))) ∧
      ∀ p : P.Crossing, P.IsCorner (extend s n) p →
        pointMeasureAt (P.circles false) (P.circles true) (extend s n) p = 1 / 4 := by
  classical
  have : Fintype P.Dart := Fintype.ofFinite _
  have hrc := h.isRegionConstant hn.eq_on_regions
  have hN := h.isNice hnice hn.eq_on_regions hn.baseRay
  have hW : ∀ q ∈ {q ∈ P.off | extend s n q = 0}, extend s n q = 0 := fun q hq => hq.2
  have hpos : ∀ q ∈ P.off, 0 ≤ extend s n q := fun q hq => by
    by_cases hqs : q ∈ s.target
    · obtain ⟨a, ha, rfl⟩ := h.exists_eq_of_mem_target hq hqs
      rw [extend_apply (h.mem_source ha)]
      exact hn.nonneg a ha
    · exact (indicator_of_notMem hqs _).ge
  have hND := P.isNiceDomain_of_defect hN (fun q hq => hq.1)
    (fun v q hq => h.exists_zero_mem_component hn.baseRay v hq) hp.first_mem hp.second_mem hrc
    (fun p => by convert h.hasDefect hn h0 hp hsec p) hpos hW
  have h4 : DartMap.indexSum P.dartMap (P.vertexSet z) (P.vertexSet w)
      (P.dartValue (extend s n)) = 4 := by
    have key := indexSum_eq hN hrc hW hp.first_mem hp.second_mem
    rw [h.eulerMeasure_extend hn.eq_on_regions,
      h.pointMeasure_closed hn h0 hp.first_mem hp.first_iff hp.first_end,
      h.pointMeasure_closed hn h0 hp.second_mem hp.second_iff hp.second_end] at key
    rw [embeddedIndex_nil] at hindex
    exact_mod_cast key.trans (by linarith : _ = (4 : ℚ))
  obtain ⟨r, hr, h01, hdisc, hcard, h3, hempty⟩ :=
    CurvePair.polygon_of_indexSum_eq_four hN hrc hW hp.first_mem hp.second_mem hND h4
  have : Nonempty Y := by
    by_contra hno
    rw [not_nonempty_iff] at hno
    exact (hno.false (c i)).elim
  obtain ⟨C, g, hg, hC, hcor⟩ := P.exists_polygonDisc hrc h01 hdisc hcard h3
  refine ⟨r, hr, C, g, hg, hC, hcor, hempty, fun p hp => ?_⟩
  exact ((P.corners_eq hrc h01 h3).1 ▸ mem_image_of_mem Subtype.val hp).2

end IsClosing

end FurtherProofs.BorderedRigid
