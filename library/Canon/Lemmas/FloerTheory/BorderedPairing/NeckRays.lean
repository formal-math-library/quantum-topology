/-
The ends of the chord of a domain that crosses the neck.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.GluedCorners
import Canon.Lemmas.FloerTheory.BorderedPairing.NeckJump
import Canon.Lemmas.FloerTheory.BorderedPairing.RigidDomains

/-!
# Rays of a domain in the neck

In a nice domain of index one of a glued diagram a lower circle through a convex corner of the
first piece and one of the second is a glued arc, and of the two curves of this arc in the neck the
domain jumps along exactly one.  A circle with a jump in the neck holds a corner.

## Main results

* `FloerTheory.BorderedPairing.exists_neck_rays`: the two curves of a shared arc.
* `FloerTheory.BorderedPairing.exists_corner_of_neck_jump`: a corner on a jumping arc.
* `FloerTheory.BorderedPairing.eq_sectorProfile_of_jumps`: two jumps make the sectors of a chord.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
  BoundaryCoordinates

noncomputable section

namespace FloerTheory.BorderedPairing

/-- Two jumps from zero make the sectors of one chord. -/
theorem eq_sectorProfile_of_jumps {n : ℕ} {m : Fin (n + 1) → ℤ} (h0 : m 0 = 0)
    (h01 : ∀ j, m j = 0 ∨ m j = 1) {a b : Fin n} (hab : a < b)
    (hJ : ∀ q, m q.castSucc ≠ m q.succ ↔ q = a ∨ q = b) (j : Fin (n + 1)) :
    m j = sectorProfile [{(a, b)}] j := by
  rw [sectorProfile_singleton]
  have hab' : (a : ℕ) < b := hab
  induction j using Fin.induction with
  | zero => simpa using h0
  | succ q ih =>
    have hq := hJ q
    rw [Fin.val_castSucc] at ih
    simp only [Fin.val_succ, Fin.ext_iff] at hq ⊢
    rcases h01 q.castSucc with hc | hc <;> rcases h01 q.succ with hs | hs <;>
      simp only [hc, hs] at hq ih ⊢ <;> split_ifs at ih ⊢ <;> simp at hq ih ⊢ <;> omega

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W) (hd : 0 < H₁.genus + H₂.genus)

/-- The two families of circles of the glued diagram as a crossing pair. -/
abbrev gluedPair : Cells.CurvePair (gluedDiagram H₁ H₂ hd).Surface (gluedDiagram H₁ H₂ hd).d :=
  Cells.cellPair (gluedDiagram H₁ H₂ hd)

/-- The curves of the neck miss the upper circles. -/
theorem neckPoint_notMem_upper (q : Fin (4 * k)) {r : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1) :
    neckPoint H₁ H₂ q r ∉ circleSet (upperCircle H₁ H₂) := fun hU => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 ((left_mem_upper_iff H₁ H₂ (neckAt_mem H₁ H₂ hr)).1 hU)
  exact disjoint_left.1 (H₁.circle_spec.1 i).2 hi (H₁.endChart.map_target
    (mem_endChart_target H₁ ((norm_neckAt (by linarith [hr.1])).trans_lt hr.2)))

/-- The lower circle of a point of the curve of an end in the neck is the glued arc of its pair. -/
theorem lowerIndex_eq_of_neckPoint {q : Fin (4 * k)} {r : ℝ}
    (hr : r ∈ Icc (1 / 8 : ℝ) (1 / 2)) {l : Fin (gluedDiagram H₁ H₂ hd).d}
    (h : neckPoint H₁ H₂ q r ∈ range ((gluedDiagram H₁ H₂ hd).lower l)) :
    lowerIndex H₁ H₂ l = .inr (W.reverse.matching q) := by
  by_contra hne
  have hmem : neckPoint H₁ H₂ q r ∈ range (lowerCircle H₁ H₂ (.inr (W.reverse.matching q))) :=
    (range_gluedArcCircle H₁ H₂ _).symm ▸ neckPoint_mem_gluedArc H₁ H₂ q hr
  exact disjoint_left.1 ((lowerCircle_spec H₁ H₂).2 hne) h hmem

variable {f : GluedSurface H₁ H₂ → ℤ}
  (hrc : (gluedPair H₁ H₂ hd).IsRegionConstant f)
  {Ws : Set (gluedDiagram H₁ H₂ hd).Surface} {z w : (gluedDiagram H₁ H₂ hd).Generator}
  (hN : (gluedPair H₁ H₂ hd).dartMap.IsNiceDomain
    ((gluedPair H₁ H₂ hd).IsMarked Ws)
    ((gluedPair H₁ H₂ hd).vertexSet z.1)
    ((gluedPair H₁ H₂ hd).vertexSet w.1)
    ((gluedPair H₁ H₂ hd).dartValue f))
include hrc

/-- The values on the two sides of a curve in the neck are those of the darts of an edge
through one of its points. -/
theorem dartValue_eq_iff_sectorPoint {q : Fin (4 * k)} {r : ℝ} (hr : r ∈ Ioo (1 / 8 : ℝ) (1 / 2))
    {c : Bool} {i : Fin (gluedDiagram H₁ H₂ hd).d} {θ : ℝ}
    (hθ : (gluedPair H₁ H₂ hd).path c i θ = neckPoint H₁ H₂ q r)
    {e : (gluedPair H₁ H₂ hd).Dart} {v : Bool}
    (he : (gluedPair H₁ H₂ hd).Covers e c i θ v) :
    (gluedPair H₁ H₂ hd).dartValue f e =
        (gluedPair H₁ H₂ hd).dartValue f
          ((gluedPair H₁ H₂ hd).flipDart e) ↔
      pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.castSucc) =
        pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.succ) := by
  refine (dartValue_eq_iff_eventually (P := gluedPair H₁ H₂ hd) hrc he).trans
    (Iff.trans ?_ (eventually_neckPoint_iff H₁ H₂ (f := f) ?_ q hr))
  · rw [hθ]
    have hoff : (gluedPair H₁ H₂ hd).off =
        (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ :=
      offCurves_glued_eq H₁ H₂ hd
    rw [hoff]
    rfl
  · have hoff : (gluedPair H₁ H₂ hd).off =
        (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ :=
      offCurves_glued_eq H₁ H₂ hd
    intro p hp p' hp'
    refine hrc p (hoff ▸ hp) p' ?_
    show p' ∈ connectedComponentIn (gluedPair H₁ H₂ hd).off p
    rwa [hoff]

include hN

/-- **The curves of a shared arc**: a lower circle through a convex corner of the first piece and
a corner of the second, with no other corner, is a glued arc and jumps along one of its curves in
the neck and not along the other. -/
theorem exists_neck_rays {p : H₁.Surface} (hp : p ∈ H₁.alphaSet ∩ H₁.betaSet) {u : H₂.Surface}
    (hu : u ∈ H₂.alphaSet ∩ H₂.betaSet) {l : Fin (gluedDiagram H₁ H₂ hd).d}
    (hpl : left H₁ H₂ p ∈ range ((gluedDiagram H₁ H₂ hd).lower l))
    (hul : right H₁ H₂ u ∈ range ((gluedDiagram H₁ H₂ hd).lower l))
    (hcor : ¬ (right H₁ H₂ u ∈ SymmetricProductSpace.points z.1 ↔
      right H₁ H₂ u ∈ SymmetricProductSpace.points w.1))
    (honly : ∀ v ∈ range ((gluedDiagram H₁ H₂ hd).lower l),
      ¬ (v ∈ SymmetricProductSpace.points z.1 ↔ v ∈ SymmetricProductSpace.points w.1) →
        v = left H₁ H₂ p ∨ v = right H₁ H₂ u)
    (hsum : ∀ g : (gluedPair H₁ H₂ hd).Dart,
      (g.1 : (gluedDiagram H₁ H₂ hd).Surface) = left H₁ H₂ p →
        DartMap.vertexSum (gluedPair H₁ H₂ hd).dartMap
          ((gluedPair H₁ H₂ hd).dartValue f) g = 1) :
    ∃ q q', lowerIndex H₁ H₂ l = .inr (W.reverse.matching q) ∧
      lowerIndex H₁ H₂ l = .inr (W.reverse.matching q') ∧
      pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.castSucc) ≠
        pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.succ) ∧
      pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q'.castSucc) =
        pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q'.succ) := by
  classical
  have houtp := notMem_disc H₁ (notMem_source_of_crossing hp)
    (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have houtu := notMem_disc H₂ (notMem_source_of_crossing hu)
    (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hpc : left H₁ H₂ p ∈ (gluedPair H₁ H₂ hd).crossings := by
    show left H₁ H₂ p ∈ circleSet (gluedDiagram H₁ H₂ hd).lower ∩
      circleSet (gluedDiagram H₁ H₂ hd).upper
    rw [circleSet_lower_eq H₁ H₂ hd, circleSet_upper_eq H₁ H₂ hd]
    exact (isPieceOf_left H₁ H₂).mem_crossing hp
  have huc : right H₁ H₂ u ∈ (gluedPair H₁ H₂ hd).crossings := by
    show right H₁ H₂ u ∈ circleSet (gluedDiagram H₁ H₂ hd).lower ∩
      circleSet (gluedDiagram H₁ H₂ hd).upper
    rw [circleSet_lower_eq H₁ H₂ hd, circleSet_upper_eq H₁ H₂ hd]
    exact (isPieceOf_right H₁ H₂).mem_crossing hu
  -- each of the two darts along the circle leads to one curve in the neck
  have key : ∀ g : (gluedPair H₁ H₂ hd).Dart,
      (g.1 : (gluedDiagram H₁ H₂ hd).Surface) = left H₁ H₂ p →
      (gluedPair H₁ H₂ hd).family g = false →
      ∃ q, lowerIndex H₁ H₂ l = .inr (W.reverse.matching q) ∧
        ((gluedPair H₁ H₂ hd).dartValue f g =
            (gluedPair H₁ H₂ hd).dartValue f ((gluedPair H₁ H₂ hd).dartMap.rot
              ((gluedPair H₁ H₂ hd).dartMap.rot ((gluedPair H₁ H₂ hd).dartMap.rot g))) ↔
          pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.castSucc) =
            pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.succ)) := by
    intro g hg hfam
    have hgl : (gluedPair H₁ H₂ hd).curveIndex g = l := by
      by_contra hne
      have h := mem_range_dart g
      rw [hfam, hg] at h
      exact disjoint_left.1 (((gluedPair H₁ H₂ hd).isCurveFamily false).disjoint hne) h hpl
    have hne : right H₁ H₂ u ≠ (g.1 : (gluedDiagram H₁ H₂ hd).Surface) := fun h =>
      left_ne_right_of_notMem H₁ H₂ houtp houtu (hg.symm.trans h.symm)
    have hug : right H₁ H₂ u ∈ range ((gluedPair H₁ H₂ hd).curve
        ((gluedPair H₁ H₂ hd).family g) ((gluedPair H₁ H₂ hd).curveIndex g)) := by
      rw [hfam, hgl]
      exact hul
    obtain ⟨n, hn0, ⟨hng, hnc⟩, hjump⟩ :=
      exists_path_to_corner (P := gluedPair H₁ H₂ hd) hN hne hug hcor huc
    obtain ⟨hfn, hin⟩ := (gluedPair H₁ H₂ hd).east_iterate_spec g n
    have hend : (((gluedPair H₁ H₂ hd).dartMap.east^[n] g).1 :
        (gluedDiagram H₁ H₂ hd).Surface) = right H₁ H₂ u :=
      ((honly _ (by
        have h := mem_range_dart ((gluedPair H₁ H₂ hd).dartMap.east^[n] g)
        rw [hfn, hin, hfam, hgl] at h
        exact h) hnc).resolve_left fun h => hng (h.trans hg.symm))
    -- the first crossing of the second piece
    set R : ℕ → Prop := fun m => ∃ y, y ∉ H₂.endChart.symm '' ball 0 (1 / 2) ∧
      right H₁ H₂ y = (((gluedPair H₁ H₂ hd).dartMap.east^[m] g).1 :
          (gluedDiagram H₁ H₂ hd).Surface)
    have hR0 : ¬ R 0 := fun ⟨y, hy, he⟩ =>
      left_ne_right_of_notMem H₁ H₂ houtp hy (hg.symm.trans he.symm)
    have hex : ∃ m, R m := ⟨n, u, houtu, hend.symm⟩
    have hfirst : Nat.find hex ≠ 0 := fun h => hR0 (h ▸ Nat.find_spec hex)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hfirst
    have hle : Nat.find hex ≤ n := Nat.find_min' hex ⟨u, houtu, hend.symm⟩
    obtain ⟨y, hy, hyend⟩ := Nat.find_spec hex
    have hmR : ¬ R m := Nat.find_min hex (by omega)
    obtain ⟨hfm, him⟩ := (gluedPair H₁ H₂ hd).east_iterate_spec g m
    set e := (gluedPair H₁ H₂ hd).dartMap.east^[m] g
    obtain ⟨x, hx, hxe⟩ : ∃ x, x ∉ H₁.endChart.symm '' ball 0 (1 / 2) ∧
        left H₁ H₂ x = (e.1 : (gluedDiagram H₁ H₂ hd).Surface) := by
      obtain ⟨hL, hU⟩ : (e.1 : (gluedDiagram H₁ H₂ hd).Surface) ∈
          circleSet (gluedDiagram H₁ H₂ hd).lower ∩ circleSet (gluedDiagram H₁ H₂ hd).upper :=
        e.1.2
      rw [circleSet_lower_eq H₁ H₂ hd] at hL
      rw [circleSet_upper_eq H₁ H₂ hd] at hU
      rcases exists_of_mem_crossings H₁ H₂ hL hU with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
      · exact ⟨x, notMem_disc H₁ (crossings_notMem H₁ hx) (ball_subset_ball (by norm_num)), he⟩
      · exact absurd ⟨x, notMem_disc H₂ (crossings_notMem H₂ hx)
          (ball_subset_ball (by norm_num)), he⟩ hmR
    set T := (gluedPair H₁ H₂ hd).edgePath e '' Icc (0 : ℝ) 1
    have hT : ∀ t, (gluedPair H₁ H₂ hd).edgePath e t ∈
        range ((gluedDiagram H₁ H₂ hd).lower l) := fun t => by
      have : (gluedPair H₁ H₂ hd).edgePath e t ∈ range ((gluedPair H₁ H₂ hd).curve
          ((gluedPair H₁ H₂ hd).family e) ((gluedPair H₁ H₂ hd).curveIndex e)) := mem_range_self _
      rwa [hfm, hfam, him, hgl] at this
    obtain ⟨q, r, hr, t, ht, hte⟩ := exists_neckPoint_mem H₁ H₂ (T := T)
      (isPreconnected_Icc.image _ ((gluedPair H₁ H₂ hd).continuous_edgePath e).continuousOn)
      (by rintro _ ⟨t, -, rfl⟩
          exact circleSet_lower_eq H₁ H₂ hd ▸ mem_iUnion.2 ⟨l, hT t⟩) hx
      ⟨0, left_mem_Icc.2 zero_le_one, by rw [(gluedPair H₁ H₂ hd).edgePath_zero, hxe]⟩ hy
      ⟨1, right_mem_Icc.2 zero_le_one, by
        rw [(gluedPair H₁ H₂ hd).edgePath_one, hyend, hm, Function.iterate_succ_apply']
        rfl⟩
    refine ⟨q, lowerIndex_eq_of_neckPoint H₁ H₂ hd (Ioo_subset_Icc_self hr) (hte ▸ hT t), ?_⟩
    have hncr : ∀ d : (gluedPair H₁ H₂ hd).Dart,
        (d.1 : (gluedDiagram H₁ H₂ hd).Surface) ≠ neckPoint H₁ H₂ q r :=
      fun d h => neckPoint_notMem_upper H₁ H₂ q (r := r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
        (by rw [← h, ← circleSet_upper_eq H₁ H₂ hd]; exact d.1.2.2)
    have ht' : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨ht.1.lt_of_ne fun h => ?_, ht.2.lt_of_ne fun h => ?_⟩
      · exact hncr e (by rw [← hte, ← h, (gluedPair H₁ H₂ hd).edgePath_zero])
      · exact hncr _ (by rw [← hte, h, (gluedPair H₁ H₂ hd).edgePath_one])
    have hcov := (gluedPair H₁ H₂ hd).covers_edgePath e ht'
    have hiff := dartValue_eq_iff_sectorPoint H₁ H₂ hd hrc hr hte hcov
    have hface : (gluedPair H₁ H₂ hd).dartValue f ((gluedPair H₁ H₂ hd).flipDart e) =
        (gluedPair H₁ H₂ hd).dartValue f ((gluedPair H₁ H₂ hd).dartMap.rot
          ((gluedPair H₁ H₂ hd).dartMap.rot ((gluedPair H₁ H₂ hd).dartMap.rot e))) := by
      have h := hN.faceConstant ((gluedPair H₁ H₂ hd).flipDart e)
      rw [DartMap.next_apply, show (gluedPair H₁ H₂ hd).dartMap.flip
          ((gluedPair H₁ H₂ hd).flipDart e) = e from
        (gluedPair H₁ H₂ hd).flipDart_flipDart e] at h
      exact h.symm
    have hj := hjump m (by omega)
    rw [← hiff, hface]
    constructor <;> intro h <;> linarith
  -- exactly one of the two darts jumps
  obtain ⟨P0, hP0⟩ : ∃ c : (gluedPair H₁ H₂ hd).Crossing,
      (c : (gluedDiagram H₁ H₂ hd).Surface) = left H₁ H₂ p := ⟨⟨_, hpc⟩, rfl⟩
  obtain ⟨q₀, hq₀, hi₀⟩ := key (P0, 0) hP0 rfl
  obtain ⟨q₂, hq₂, hi₂⟩ := key (P0, 2) hP0 rfl
  have hs := hsum (P0, 0) hP0
  have h0 := hN.nonneg (P0, 0)
  have h1 := hN.nonneg (P0, 1)
  have h2 := hN.nonneg (P0, 2)
  have h3 := hN.nonneg (P0, 3)
  simp only [DartMap.vertexSum, Cells.CurvePair.dartMap_rot,
    show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
    show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl] at hs hi₀ hi₂
  by_cases hj : (gluedPair H₁ H₂ hd).dartValue f (P0, 0) =
      (gluedPair H₁ H₂ hd).dartValue f (P0, 3)
  · exact ⟨q₂, q₀, hq₂, hq₀, fun h => by have := hi₂.2 h; omega, hi₀.1 hj⟩
  · exact ⟨q₀, q₂, hq₀, hq₂, fun h => hj (hi₀.2 h), hi₂.1 (by omega)⟩

/-- **A jump in the neck has a corner on its arc.** -/
theorem exists_corner_of_neck_jump [Fintype (gluedPair H₁ H₂ hd).Dart]
    (h4 : DartMap.indexSum (gluedPair H₁ H₂ hd).dartMap
      ((gluedPair H₁ H₂ hd).vertexSet z.1)
      ((gluedPair H₁ H₂ hd).vertexSet w.1)
      ((gluedPair H₁ H₂ hd).dartValue f) = 4)
    {q : Fin (4 * k)}
    (hq : pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.castSucc) ≠
      pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.succ)) :
    ∃ l v, lowerIndex H₁ H₂ l = .inr (W.reverse.matching q) ∧
      v ∈ range ((gluedDiagram H₁ H₂ hd).lower l) ∧
      v ∈ SymmetricProductSpace.points z.1 ∧ v ∉ SymmetricProductSpace.points w.1 := by
  obtain ⟨l, hl⟩ : ∃ l : Fin (gluedDiagram H₁ H₂ hd).d,
      lowerIndex H₁ H₂ l = .inr (W.reverse.matching q) :=
    ⟨(lowerIndex H₁ H₂).symm _, Equiv.apply_symm_apply _ _⟩
  have hr : (1 / 4 : ℝ) ∈ Ioo (1 / 8 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, (gluedPair H₁ H₂ hd).path false l θ =
      neckPoint H₁ H₂ q (1 / 4) := by
    have : neckPoint H₁ H₂ q (1 / 4) ∈ range (lowerCircle H₁ H₂ (lowerIndex H₁ H₂ l)) := by
      rw [hl]
      exact (range_gluedArcCircle H₁ H₂ _).symm ▸
        neckPoint_mem_gluedArc H₁ H₂ q (Ioo_subset_Icc_self hr)
    obtain ⟨s, hs⟩ := this
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    exact ⟨θ, hs⟩
  obtain ⟨v, ⟨hvz, hvl⟩, -⟩ := existsUnique_mem_circle
    (P := gluedPair H₁ H₂ hd) z.2 false l
  obtain ⟨s, rfl⟩ := hvl
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective s
  have hφ : (gluedPair H₁ H₂ hd).path false l φ ∈
      (gluedPair H₁ H₂ hd).crossings :=
    Cells.CurvePair.mem_crossings_of_mem_points (P := gluedPair H₁ H₂ hd)
      z.2 hvz
  have hn : (gluedPair H₁ H₂ hd).path false l θ ∉
      (gluedPair H₁ H₂ hd).crossings := by
    rw [hθ]
    intro h
    refine neckPoint_notMem_upper H₁ H₂ q (r := 1 / 4) ⟨by norm_num, by norm_num⟩ ?_
    rw [← circleSet_upper_eq H₁ H₂ hd]
    exact h.2
  obtain ⟨e, he⟩ := exists_covers (P := gluedPair H₁ H₂ hd) hφ hn
  obtain ⟨v, hv, hvz', hvw⟩ := exists_corner_of_jump (P := gluedPair H₁ H₂ hd)
    hN h4 fun h => hq ((dartValue_eq_iff_sectorPoint H₁ H₂ hd hrc hr hθ he).1 h)
  rw [he.1, he.2.2.1] at hv
  exact ⟨l, v, hl, hv, hvz', hvw⟩

end FloerTheory.BorderedPairing
