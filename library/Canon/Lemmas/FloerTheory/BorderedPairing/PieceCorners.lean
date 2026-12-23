/-
The corners of the pieces of a nice domain of index one.
-/
import Canon.Lemmas.BorderedFloer.Boundedness.PositiveDomains
import Canon.Lemmas.BorderedFloer.CurvePunctures
import Canon.Lemmas.FloerTheory.BorderedPairing.NiceDomainCorners
import Canon.Lemmas.FloerTheory.BorderedPairing.CrossingSums
import Canon.Lemmas.FloerTheory.BorderedPairing.RigidDomains

/-!
# Corners of a piece

Let a bordered diagram be a piece of a pointed diagram whose β-circles are upper circles there.
The piece of a nice domain of index one between two generators is a positive domain between their
parts in the piece.  It vanishes if these agree, and otherwise has index at least one half without
chords, with equality only for one convex corner of each kind.

## Main results

* `FloerTheory.BorderedPairing.IsPieceOf.isPositiveDomain`: the piece is a positive domain.
* `FloerTheory.BorderedPairing.IsPieceOf.pieceDomain_eq_zero_of_eq`: no corners, no domain.
* `FloerTheory.BorderedPairing.IsPieceOf.exists_corners`: one corner of each kind.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedPairing

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}

/-- A generator with all its points in another one is that one. -/
theorem eq_of_subset (h : x.1 ⊆ y.1) : x = y := by
  refine Subtype.ext (h.antisymm fun p hp => ?_)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_curves_of_mem hp).2
  obtain ⟨q, ⟨hq, hqj⟩, -⟩ := x.2.2.1 j
  rwa [(y.2.2.1 j).unique ⟨hp, hj⟩ ⟨h hq, hqj⟩]

variable {D : PointedDiagram} {e : OpenPartialHomeomorph H.Surface D.Surface}
  (he : IsPieceOf H e (circleSet D.lower) (circleSet D.upper))
  {f : D.Surface → ℤ}
  (hf : ∀ p ∉ circleSet D.lower ∪ circleSet D.upper,
    ∀ q ∈ connectedComponentIn (circleSet D.lower ∪ circleSet D.upper)ᶜ p, f q = f p)
  {z w : D.Generator}
  (hx : ∀ p ∈ H.alphaSet ∩ H.betaSet, e p ∈ SymmetricProductSpace.points z.1 ↔ p ∈ x.1)
  (hy : ∀ p ∈ H.alphaSet ∩ H.betaSet, e p ∈ SymmetricProductSpace.points w.1 ↔ p ∈ y.1)

namespace IsPieceOf

include he hf

section

variable (hpos : ∀ p ∉ circleSet D.lower ∪ circleSet D.upper, 0 ≤ f p)
  (hbase : ∀ a ∈ H.baseRay, pieceDomain H e f a = 0)
  (hK : DomainBoundary.HasCorners (circleSet D.lower) (circleSet D.upper) f z.1 w.1)

include hx hy hK in
open Classical in
/-- **The corners of the piece.** -/
theorem hasCornerJumps : IndexAdditivity.HasCornerJumps (pieceDomain H e f) x y := by
  intro p hp
  obtain ⟨Ψ, hΨ, hax⟩ := exists_straightening H hp
  obtain ⟨Φ, hΦ, hax', halt⟩ := hK (e p) (he.mem_crossing hp)
  refine ⟨Ψ, hΨ, hax, ?_⟩
  rw [he.alternatingSum_eq hp hΨ hax hΦ hax' hf, halt, Cells.count_points, Cells.count_points,
    Set.indicator_apply, Set.indicator_apply, Pi.one_apply]
  simp only [hx p hp, hy p hp]

include hx hy hK hpos hbase in
/-- **The piece is a positive domain.** -/
theorem isPositiveDomain : Boundedness.IsPositiveDomain H x y (pieceDomain H e f) where
  eq_on_regions := he.pieceDomain_eq_on_regions hf
  nonneg a ha := by
    rw [pieceDomain_apply ha]
    exact hpos _ (restrict_notMem H e he.mem_lower he.mem_upper ha)
  baseRay := hbase
  corners := he.hasCornerJumps hf hx hy hK

end

variable {Ws : Set D.Surface}
  (hN : (Cells.cellPair D).dartMap.IsNiceDomain ((Cells.cellPair D).IsMarked Ws)
    ((Cells.cellPair D).vertexSet z.1) ((Cells.cellPair D).vertexSet w.1)
    ((Cells.cellPair D).dartValue f))

/-- The point measure of the piece is a quarter of the sum of the values at the crossing. -/
theorem pointMeasureAt_eq_vertexSum {p : H.Surface} (hp : p ∈ H.alphaSet ∩ H.betaSet) :
    pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
      (pieceDomain H e f) p = ((DartMap.vertexSum (Cells.cellPair D).dartMap
        ((Cells.cellPair D).dartValue f) (⟨e p, he.mem_crossing hp⟩, 0) : ℤ) : ℚ) / 4 := by
  rw [he.pointMeasureAt_eq (a := range ∘ D.lower) (b := range ∘ D.upper) rfl rfl hp hf]
  refine (Cells.CurvePair.pointMeasureAt_eq (P := Cells.cellPair D) hf
    ⟨e p, he.mem_crossing hp⟩).trans ?_
  congr 2
  exact Fin.sum_univ_four (fun j : Fin 4 => (Cells.cellPair D).dartValue f
    (⟨e p, he.mem_crossing hp⟩, j))

include hx hy hN

/-- A corner of the piece has point measure at least a quarter. -/
theorem quarter_le_pointMeasureAt {p : H.Surface} (hp : p ∈ x.1 \ y.1 ∪ y.1 \ x.1) :
    1 / 4 ≤ pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
      (pieceDomain H e f) p := by
  have hc : p ∈ H.alphaSet ∩ H.betaSet := by
    rcases hp with h | h
    exacts [mem_curves_of_mem h.1, mem_curves_of_mem h.1]
  have hne : ¬ (e p ∈ SymmetricProductSpace.points z.1 ↔
      e p ∈ SymmetricProductSpace.points w.1) := by
    rw [hx p hc, hy p hc]
    rcases hp with h | h
    exacts [fun i => h.2 (i.1 h.1), fun i => h.2 (i.2 h.1)]
  rw [he.pointMeasureAt_eq_vertexSum hf hc]
  gcongr
  exact_mod_cast hN.one_le_vertexSum (show ¬ ((Cells.cellPair D).vertexSet z.1
    (⟨e p, he.mem_crossing hc⟩, 0) ↔ (Cells.cellPair D).vertexSet w.1
      (⟨e p, he.mem_crossing hc⟩, 0)) from hne)

variable [Fintype (Cells.cellPair D).Dart]
  (h4 : DartMap.indexSum (Cells.cellPair D).dartMap ((Cells.cellPair D).vertexSet z.1)
    ((Cells.cellPair D).vertexSet w.1) ((Cells.cellPair D).dartValue f) = 4)
include h4

/-- A common point of the two generators has point measure zero. -/
theorem pointMeasureAt_eq_zero {p : H.Surface} (hpx : p ∈ x.1) (hpy : p ∈ y.1) :
    pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
      (pieceDomain H e f) p = 0 := by
  have hc := mem_curves_of_mem hpx
  rw [he.pointMeasureAt_eq_vertexSum hf hc]
  set v : (Cells.cellPair D).Dart := (⟨e p, he.mem_crossing hc⟩, 0)
  have hz : ∀ r, (Cells.cellPair D).dartMap.AtVertex v r → (Cells.cellPair D).dartValue f r = 0 :=
    fun r hr => hN.apply_eq_zero_of_both h4 ((hr.iff hN.fst_rot).2 ((hx p hc).2 hpx))
      ((hr.iff hN.snd_rot).2 ((hy p hc).2 hpy))
  have r := (Cells.cellPair D).dartMap.atVertex_refl v
  rw [DartMap.vertexSum, hz _ r, hz _ r.rot, hz _ r.rot.rot, hz _ r.rot.rot.rot]
  norm_num

/-- The point measures of a generator are those of its corners. -/
theorem finsum_pointMeasureAt_eq :
    (∑ᶠ p ∈ x.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
        (pieceDomain H e f) p) =
      (∑ᶠ p ∈ x.1 \ y.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) (pieceDomain H e f) p) ∧
    (∑ᶠ p ∈ y.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
        (pieceDomain H e f) p) =
      ∑ᶠ p ∈ y.1 \ x.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) (pieceDomain H e f) p := by
  have key : ∀ {s t : Set H.Surface}, s.Finite → (∀ p ∈ s ∩ t, pointMeasureAt
      (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) (pieceDomain H e f) p = 0) →
      (∑ᶠ p ∈ s, pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
        (pieceDomain H e f) p) = ∑ᶠ p ∈ s \ t, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
          (fun _ : Fin 1 => H.betaSet) (pieceDomain H e f) p := fun hs h0 => by
    rw [← finsum_mem_inter_add_sdiff _ hs, finsum_mem_of_eqOn_zero h0, zero_add]
  exact ⟨key (CurvePunctures.finite_generator x)
      fun p hp => he.pointMeasureAt_eq_zero hf hx hy hN h4 hp.1 hp.2,
    key (CurvePunctures.finite_generator y)
      fun p hp => he.pointMeasureAt_eq_zero hf hx hy hN h4 hp.2 hp.1⟩

/-- **Corners by the index.**  A piece with other ends has index at least one half without chords,
and with this index one corner of each kind, both convex. -/
theorem exists_corners (hne : x ≠ y) (he0 : 0 ≤ H.eulerMeasure (pieceDomain H e f)) :
    1 / 2 ≤ H.embeddedIndex x y (pieceDomain H e f) [] ∧
      (H.embeddedIndex x y (pieceDomain H e f) [] ≤ 1 / 2 → ∃ a b, x.1 \ y.1 = {a} ∧
        y.1 \ x.1 = {b} ∧
        pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
          (pieceDomain H e f) a = 1 / 4 ∧
        pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
          (pieceDomain H e f) b = 1 / 4) := by
  classical
  obtain ⟨hsx, hsy⟩ := he.finsum_pointMeasureAt_eq hf hx hy hN h4
  have hfx : (x.1 \ y.1).Finite := (CurvePunctures.finite_generator x).sdiff
  have hfy : (y.1 \ x.1).Finite := (CurvePunctures.finite_generator y).sdiff
  rw [finsum_mem_eq_finite_toFinset_sum _ hfx] at hsx
  rw [finsum_mem_eq_finite_toFinset_sum _ hfy] at hsy
  set A := hfx.toFinset
  set B := hfy.toFinset
  have hA : A.Nonempty := hfx.toFinset_nonempty.2
    (nonempty_iff_ne_empty.2 fun h => hne (eq_of_subset (sdiff_eq_empty.1 h)))
  have hB : B.Nonempty := hfy.toFinset_nonempty.2
    (nonempty_iff_ne_empty.2 fun h => hne (eq_of_subset (sdiff_eq_empty.1 h)).symm)
  have hgeA : ∀ p ∈ A, (1 / 4 : ℚ) ≤ pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) (pieceDomain H e f) p := fun p hp =>
    he.quarter_le_pointMeasureAt hf hx hy hN (.inl (hfx.mem_toFinset.1 hp))
  have hgeB : ∀ p ∈ B, (1 / 4 : ℚ) ≤ pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) (pieceDomain H e f) p := fun p hp =>
    he.quarter_le_pointMeasureAt hf hx hy hN (.inr (hfy.mem_toFinset.1 hp))
  have hA' := A.card_nsmul_le_sum _ _ hgeA
  have hB' := B.card_nsmul_le_sum _ _ hgeB
  rw [nsmul_eq_mul] at hA' hB'
  rw [embeddedIndex_nil, hsx, hsy]
  have hcA : (1 : ℚ) ≤ A.card := by exact_mod_cast hA.card_pos
  have hcB : (1 : ℚ) ≤ B.card := by exact_mod_cast hB.card_pos
  refine ⟨by linarith, fun hle => ?_⟩
  have hA1 : A.card = 1 := le_antisymm (by exact_mod_cast (by linarith : (A.card : ℚ) ≤ 1))
    hA.card_pos
  have hB1 : B.card = 1 := le_antisymm (by exact_mod_cast (by linarith : (B.card : ℚ) ≤ 1))
    hB.card_pos
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hA1
  obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hB1
  have h1 := hgeA a (ha ▸ Finset.mem_singleton_self a)
  have h2 := hgeB b (hb ▸ Finset.mem_singleton_self b)
  rw [ha, hb, Finset.sum_singleton, Finset.sum_singleton] at hle
  refine ⟨a, b, ?_, ?_, by linarith, by linarith⟩
  · rw [← hfx.coe_toFinset]
    rw [show hfx.toFinset = {a} from ha, Finset.coe_singleton]
  · rw [← hfy.coe_toFinset]
    rw [show hfy.toFinset = {b} from hb, Finset.coe_singleton]

variable (hbeta : ∀ i, ∃ j, range (D.upper j) = e '' range (H.beta i))
  (hbase : ∀ a ∈ H.baseRay, pieceDomain H e f a = 0)

include hbeta hbase in
/-- **No corners, no domain**: a piece whose two ends agree carries nothing. -/
theorem pieceDomain_eq_zero_of_eq (hxy : x = y) (a : H.Surface) : pieceDomain H e f a = 0 := by
  set n := pieceDomain H e f
  by_cases ha : a ∈ H.alphaSet ∪ H.betaSet
  · exact pieceDomain_eq_zero ha
  set O := (H.alphaSet ∪ H.betaSet)ᶜ with hO
  have hn := he.pieceDomain_eq_on_regions hf
  have hA : IsClosed H.alphaSet := DomainFiniteness.isClosed_alphaSet H
  -- the value near a point off the α-curves
  have hnear : ∀ p ∉ H.alphaSet,
      (∃ v, ∀ᶠ q in 𝓝 p, q ∈ O → n q = v) ∧ p ∈ closure O := by
    intro p hp
    by_cases hpb : p ∈ H.betaSet
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hpb
      obtain ⟨j, hj⟩ := hbeta i
      have hps : p ∉ H.endChart.source := disjoint_left.1 (H.circle_spec.1 i).2 hi
      have hU : ∀ᶠ q in 𝓝 p, q ∉ H.endChart.symm '' closedBall 0 (1 / 2) :=
        (isClosed_disc H).isOpen_compl.mem_nhds
          (notMem_disc H hps (closedBall_subset_ball (by norm_num)))
      have hpd : p ∉ H.endChart.symm '' ball 0 (1 / 2) :=
        notMem_disc H hps (ball_subset_ball (by norm_num))
      obtain ⟨θ, hθ⟩ : ∃ θ, (Cells.cellPair D).path true j θ = e p := by
        have : e p ∈ range (D.upper j) := hj.symm ▸ mem_image_of_mem e hi
        obtain ⟨s, hs⟩ := this
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
        exact ⟨θ, hs⟩
      have hncr : (Cells.cellPair D).path true j θ ∉ (Cells.cellPair D).crossings := by
        rw [hθ]
        exact fun h => hp ((he.mem_lower p hpd).1 h.1)
      obtain ⟨c, ⟨hcx, hci⟩, -⟩ := x.2.2.1 i
      have hcross := mem_curves_of_mem hcx
      obtain ⟨φ, hφ⟩ : ∃ φ, (Cells.cellPair D).path true j φ = e c := by
        have : e c ∈ range (D.upper j) := hj.symm ▸ mem_image_of_mem e hci
        obtain ⟨s, hs⟩ := this
        obtain ⟨φ, rfl⟩ := Circle.exp_surjective s
        exact ⟨φ, hs⟩
      obtain ⟨g, hg⟩ := exists_covers (φ := φ) (hφ ▸ he.mem_crossing hcross) hncr
      have hnj : (Cells.cellPair D).dartValue f g =
          (Cells.cellPair D).dartValue f ((Cells.cellPair D).flipDart g) := by
        by_contra hne
        obtain ⟨q, hq, hqz, hqw⟩ := exists_corner_of_jump hN h4 hne
        rw [hg.1, hg.2.2.1] at hq
        have : q = e c :=
          (existsUnique_mem_circle (P := Cells.cellPair D) z.2 true j).unique ⟨hqz, hq⟩
          ⟨(hx c hcross).2 hcx, hφ ▸ mem_range_self _⟩
        exact hqw (this ▸ (hy c hcross).2 (hxy ▸ hcx))
      obtain ⟨v, hv⟩ := (dartValue_eq_iff_eventually (P := Cells.cellPair D) hf hg).1 hnj
      rw [hθ] at hv
      have hec : ContinuousAt e p := e.continuousAt (he.mem_source p hpd)
      refine ⟨⟨v, ?_⟩, ?_⟩
      · filter_upwards [hec.eventually hv, hU] with q h1 h2 h3
        have hqd : q ∉ H.endChart.symm '' ball 0 (1 / 2) := fun h =>
          h2 (image_mono ball_subset_closedBall h)
        rw [show n q = f (e q) from pieceDomain_of_notMem h3 hqd]
        exact h1 fun h => h3 (h.imp (he.mem_lower q hqd).1 (he.mem_upper q hqd).1)
      · have hmem := he.mem_source p hpd
        have hcl : e p ∈ closure (Cells.cellPair D).off := hθ ▸ mem_closure_off hg
        rw [mem_closure_iff_nhds]
        intro N hNn
        have hN' : e '' (N ∩ {q | q ∉ H.endChart.symm '' closedBall 0 (1 / 2)}) ∈ 𝓝 (e p) :=
          e.map_nhds_eq hmem ▸ image_mem_map (inter_mem hNn hU)
        obtain ⟨_, ⟨q, ⟨hqN, hqU⟩, rfl⟩, hqo⟩ := mem_closure_iff_nhds.1 hcl _ hN'
        have hqd : q ∉ H.endChart.symm '' ball 0 (1 / 2) := fun h =>
          hqU (image_mono ball_subset_closedBall h)
        exact ⟨q, hqN, fun h => hqo
          (h.imp (he.mem_lower q hqd).2 (he.mem_upper q hqd).2)⟩
    · have hpO : p ∈ O := fun h => h.elim hp hpb
      refine ⟨⟨n p, ?_⟩, subset_closure hpO⟩
      filter_upwards [(isOpen_region H p).mem_nhds (mem_connectedComponentIn hpO)] with q hq _
      exact hn p hpO q hq
  -- this value is locally constant on the connected complement of the α-curves
  choose V hV using fun p (hp : p ∉ H.alphaSet) => (hnear p hp).1
  set g : ↥H.alphaSetᶜ → ℤ := fun p => V p p.2
  have hval : ∀ (p : ↥H.alphaSetᶜ) (v : ℤ), (∀ᶠ q in 𝓝 (p : H.Surface), q ∈ O → n q = v) →
      g p = v := fun p v h => by
    obtain ⟨q, hq, hqO⟩ := mem_closure_iff_nhds.1 (hnear p p.2).2 _ ((hV p p.2).and h)
    exact (hq.1 hqO).symm.trans (hq.2 hqO)
  have hlc : IsLocallyConstant g := (IsLocallyConstant.iff_eventually_eq g).2 fun p =>
    (continuous_subtype_val.continuousAt.eventually (hV p p.2).eventually_nhds).mono
      fun q hq => hval q _ hq
  have hconn : PreconnectedSpace ↥H.alphaSetᶜ :=
    isPreconnected_iff_preconnectedSpace.1 H.connected.1.isPreconnected
  have hat : ∀ (p : H.Surface) (hp : p ∈ O), n p = g ⟨p, fun h => hp (.inl h)⟩ := fun p hp =>
    (hV p fun h => hp (.inl h)).self_of_nhds hp
  have hbO : H.sectorPoint 0 ∈ O := H.sectorPoint_notMem 0
  obtain ⟨b, hb⟩ : H.baseRay.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  rw [show n a = n (H.sectorPoint 0) by
      rw [hat a ha, hat _ hbO]; exact hlc.apply_eq_of_preconnectedSpace _ _,
    show n (H.sectorPoint 0) = pieceDomain H e f b from (apply_baseRay H hn hb).symm]
  exact hbase b hb

end IsPieceOf

end FloerTheory.BorderedPairing
