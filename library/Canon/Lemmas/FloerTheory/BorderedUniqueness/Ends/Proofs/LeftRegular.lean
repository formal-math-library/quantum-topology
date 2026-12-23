/-
The free discs of a capped left piece of a nice diagram are regular at the complex structure.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.CrossingCharts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.CappedRegular
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift

/-!
# Capped left pieces of nice diagrams

When the left piece is nice and every point outside the interior of the left core is marked, the
glued diagram is nice, whatever the right piece is: a region inside the interior of the left core
comes near no end.  The domain of a free disc of the capped left piece is zero at all these marks.
So for index one it is an empty bigon or square, and its discs at the complex structure are regular.

## Main results

* `FloerTheory.BorderedUniqueness.isNice_leftMarks`: niceness with these marks.
* `FloerTheory.BorderedUniqueness.isFreeRegular_leftBased`: the regularity.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Cells BorderedFloer
  BorderedFloer.Gluing FarFloer.Based FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The neck at the radius `1/4` misses the left core. -/
theorem quarter_notMem_leftCore (θ : ℝ) : neckAt L H (1 / 4) θ ∉ leftCore L H := by
  rintro ⟨x, hx, he⟩
  have hn := norm_neckAt (θ := θ) (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have := (left L H).injOn
    (mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx))
    (neckAt_mem L H ⟨by norm_num, by norm_num⟩) he
  exact hx ⟨_, mem_ball_zero_iff.2 (hn.trans_lt (by norm_num)), this.symm⟩

/-- The marks: the basepoint and the points off the curves outside the interior of the left
core. -/
def leftMarks (L : AnalyticBorderedDiagram W.reverse) (H : AnalyticBorderedDiagram W)
    (hd : 0 < L.genus + H.genus) : Set (GluedSurface L H) :=
  range (gluedDiagram L H hd).w ∪
    (Cells.cellPair (gluedDiagram L H hd)).off \ interior (leftCore L H)

/-- A rectangle at the puncture leaves the left core through the neck: the region of its
carried points reaches the radius `1/4`. -/
theorem exists_quarter_mem_of_rectangle {x : L.Surface}
    (hx : x ∉ L.endChart.symm '' ball 0 (1 / 2)) (hoff : x ∉ L.alphaSet ∪ L.betaSet)
    {q q' : Fin (4 * 1)} (hq : q'.val = q.val + 1)
    (hrect : IsEndRectangle L q q' (connectedComponentIn (L.alphaSet ∪ L.betaSet)ᶜ x)) :
    ∃ θ, neckAt L H (1 / 4) θ ∈ connectedComponentIn
      (Manifold3.circleSet (lowerCircle L H) ∪ Manifold3.circleSet (upperCircle L H))ᶜ
      (left L H x) := by
  set A := Manifold3.circleSet (lowerCircle L H) with hAdef
  set U := Manifold3.circleSet (upperCircle L H) with hUdef
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hPd : endPoint L q q' (1 / 2) (1 / 2) ∉ L.endChart.symm '' ball 0 (1 / 2) :=
    halfPoint_notMem L _
  have hPR : left L H (endPoint L q q' (1 / 2) (1 / 2)) ∈
      connectedComponentIn (A ∪ U)ᶜ (left L H x) := by
    have := push_mem_component L (left L H) (fun _ h => mem_piece L H h)
      (fun _ h => left_mem_lower_iff L H h)
      (fun _ h => left_mem_upper_iff L H (mem_piece L H h)) hoff (endPoint_mem L hrect)
    rwa [radialPush_of_notMem L hx, radialPush_of_notMem L hPd] at this
  set f := stripAngle L H q q' (1 / 2)
  have hf : Continuous f := (continuous_const.mul (contDiff_neckAngle L H q).continuous).add
    (continuous_const.mul (contDiff_neckAngle L H q').continuous)
  have hpath := ((isPreconnected_Icc (a := (1 / 4 : ℝ)) (b := 1 / 2)).image _
    ((continuousOn_neckAt L H hf).mono fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩)).subset_connectedComponentIn
    (F := (A ∪ U)ᶜ) ⟨1 / 2, right_mem_Icc.2 (by norm_num),
      neckAt_eq_left L H q q' (1 / 2) (by norm_num)⟩ ?_
      ⟨1 / 4, left_mem_Icc.2 (by norm_num), rfl⟩
  · rw [← connectedComponentIn_eq hPR] at hpath
    exact ⟨_, hpath⟩
  rintro _ ⟨r, hr, rfl⟩ (h | h)
  · exact neckAt_notMem_lower L H ⟨by linarith [hr.1], hr.2⟩
      (Ioo_subset_Ioc_self (stripAngle_mem L H q q' ⟨hh.1.le, hh.2.le⟩ r))
      (convex_comb_ne (neckAngle_strictAnti L H r) hq hh) h
  · exact neckAt_notMem_upper L H ⟨by linarith [hr.1], hr.2⟩ _ h

/-- **With these marks the glued diagram of a nice left piece and any right piece is nice.** -/
theorem isNice_leftMarks (hd : 0 < L.genus + H.genus) (hL : IsNiceBordered L) :
    (Cells.cellPair (gluedDiagram L H hd)).IsNice (leftMarks L H hd) := by
  set A := Manifold3.circleSet (lowerCircle L H) with hAdef
  set U := Manifold3.circleSet (upperCircle L H) with hUdef
  suffices ∀ y ∉ A ∪ U, gluedBasepoint L H ∉ connectedComponentIn (A ∪ U)ᶜ y →
      connectedComponentIn (A ∪ U)ᶜ y ⊆ interior (leftCore L H) →
      Manifold3.IsPolygonRegion univ A U 2 (connectedComponentIn (A ∪ U)ᶜ y) ∨
        Manifold3.IsPolygonRegion univ A U 4 (connectedComponentIn (A ∪ U)ᶜ y) by
    have hl : Manifold3.circleSet (gluedDiagram L H hd).lower = A :=
      circleSet_comp _ (lowerIndex L H)
    have hu : Manifold3.circleSet (gluedDiagram L H hd).upper = U :=
      circleSet_comp _ (upperIndex L H)
    have hoff : (Cells.cellPair (gluedDiagram L H hd)).off = (A ∪ U)ᶜ := by
      rw [← hl, ← hu]; rfl
    show Manifold3.IsNiceDiagram univ (gluedDiagram L H hd).lower (gluedDiagram L H hd).upper _
    intro y hy hdisj
    rw [hl, hu, ← compl_eq_univ_sdiff] at hdisj hy ⊢
    refine this y hy (fun h => disjoint_left.1 hdisj h (.inl ⟨(0 : Fin 1), rfl⟩)) fun p hp => ?_
    by_contra hK
    exact disjoint_left.1 hdisj hp (.inr ⟨hoff ▸ connectedComponentIn_subset _ _ hp, hK⟩)
  intro y hy hb hin
  obtain ⟨c, hc, hcount⟩ :=
    exists_glued_corners L H hL.1 fun p hp => H.exists_isCrossingChart hp
  set R := connectedComponentIn (A ∪ U)ᶜ y with hR
  have hpoly : ∀ n : ℕ, (n = 2 ∨ n = 4) → Nonempty (R ≃ₜ ball (0 : ℂ) 1) →
      {d : (A ∩ U : Set (GluedSurface L H)) × ZMod 4 |
        cornerSet (c d.1) d.2 ⊆ R}.encard = n →
      Manifold3.IsPolygonRegion univ A U 2 R ∨ Manifold3.IsPolygonRegion univ A U 4 R := by
    intro n hn hhom henc
    have hreg : ∃ p ∈ univ \ (A ∪ U), R = connectedComponentIn (univ \ (A ∪ U)) p :=
      ⟨y, ⟨mem_univ _, hy⟩, by rw [← compl_eq_univ_sdiff]⟩
    rcases hn with rfl | rfl
    exacts [.inl ⟨hreg, hhom, c, hc, henc⟩, .inr ⟨hreg, hhom, c, hc, henc⟩]
  -- the region avoids the right piece and has a point of the left one outside the disc
  have hright : ∀ z ∉ H.endChart.symm '' ball 0 (1 / 2), right L H z ∉ R := fun z hz h =>
    disjoint_left.1 (disjoint_interior_cores 0)
      (right_mem_interior_rightCore L H (notMem_disc_of_ball (by norm_num) hz)) (hin h)
  obtain ⟨x, hx, hxR⟩ : ∃ x ∉ L.endChart.symm '' ball 0 (1 / 2), left L H x ∈ R := by
    rcases exists_outer_or_neck L H y with ⟨x, hx, hxy⟩ | ⟨z, hz, hzy⟩ | ⟨r, hr, θ, -, hxy⟩
    · exact ⟨x, hx, hxy ▸ mem_connectedComponentIn hy⟩
    · exact absurd (hzy ▸ mem_connectedComponentIn hy) (hright z hz)
    have h : neckAt L H r θ ∈ R := hxy ▸ mem_connectedComponentIn hy
    obtain ⟨θ₀, hθ₀, he⟩ := exists_neck_angle L H r θ
    rw [← he] at h
    obtain ⟨θ', hθ'⟩ := exists_neck_path L H (Ioo_subset_Icc_self hr) hθ₀
      fun h' => connectedComponentIn_subset _ _ h (.inl h')
    rw [← hAdef, ← hUdef, ← connectedComponentIn_eq h] at hθ'
    exact ⟨_, halfPoint_notMem L θ', hθ'⟩
  have hoff : x ∉ L.alphaSet ∪ L.betaSet := fun ha => connectedComponentIn_subset _ _ hxR
    (ha.imp (left_mem_lower_iff L H hx).2 (left_mem_upper_iff L H (mem_piece L H hx)).2)
  have hRx : R = connectedComponentIn (A ∪ U)ᶜ (left L H x) := connectedComponentIn_eq hxR
  have hempty : connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ H.puncture = ∅ :=
    connectedComponentIn_eq_empty fun h => h (.inl (.inl (.inl rfl)))
  rcases hL.2 x hoff ((disjoint_baseRay L H hb).1 x hx hxR) with
    ⟨hdis, ⟨φ⟩, hn⟩ | ⟨q, q', hq, hrect, -⟩
  · obtain ⟨heq, ⟨ψ⟩⟩ := piece_region L (left L H) (fun _ h => mem_piece L H h)
      (fun _ h => left_mem_lower_iff L H h)
      (fun _ h => left_mem_upper_iff L H (mem_piece L H h)) hoff hdis
    have hR' := hRx.trans heq
    obtain ⟨n, hn2, hn⟩ : ∃ n, (n = 2 ∨ n = 4) ∧ HasCorners L.alphaSet L.betaSet n
        (connectedComponentIn (L.alphaSet ∪ L.betaSet)ᶜ x) := by
      rcases hn with h | h
      exacts [⟨2, .inl rfl, h⟩, ⟨4, .inr rfl, h⟩]
    refine hpoly n hn2 ⟨(Homeomorph.setCongr hR').trans (ψ.symm.trans φ)⟩
      ((hcount y x H.puncture ?_ ?_ n 0 hn ?_).trans (by simp))
    · intro z hz
      show left L H z ∈ R ↔ _
      rw [hR']
      refine ⟨?_, fun h => ⟨z, h, rfl⟩⟩
      rintro ⟨z', hz', he⟩
      exact (left L H).injOn (mem_piece L H (notMem_disc L (disjoint_left.1 hdis hz')
        (ball_subset_ball (by norm_num)))) (mem_piece L H hz) he ▸ hz'
    · intro z hz
      rw [hempty]
      exact iff_of_false (hright z hz) (notMem_empty z)
    · rw [hempty]; exact hasCorners_empty _ _
  -- a rectangle at the puncture leaves the left core through the neck
  obtain ⟨θ, hθ⟩ := exists_quarter_mem_of_rectangle hx hoff hq hrect
  rw [← hAdef, ← hUdef, ← hRx] at hθ
  exact absurd (interior_subset (hin hθ)) (quarter_notMem_leftCore θ)

/-- Outside the left core a function that is constant on the regions of the capped left piece and
vanishes at its basepoint vanishes. -/
theorem eq_zero_of_notMem_interior_leftCore {i : Fin 2} {f : GluedSurface L H → ℤ}
    (hf : (FarFloer.Based.Cells.cellPair (leftBased L H i)).IsRegionConstant f)
    (hw : f (gluedBasepoint L H) = 0) {q : GluedSurface L H}
    (hq : q ∈ (FarFloer.Based.Cells.cellPair (leftBased L H i)).off)
    (hK : q ∉ interior (leftCore L H)) : f q = 0 := by
  obtain ⟨m, hm⟩ := mem_iUnion.1 (mem_baseRegion_leftBased L H i hq hK)
  rw [hf (gluedBasepoint L H) ((leftBased L H i).w_notMem m) q hm, hw]

/-- The curves of a capped left piece among the glued ones. -/
theorem exists_leftCurves (hd : 0 < L.genus + H.genus) (i : Fin 2) :
    ∃ ι : Bool → Fin L.genus → Fin (L.genus + H.genus), ∀ c k,
      (FarFloer.Based.Cells.cellPair (leftBased L H i)).curve c k =
        (Cells.cellPair (gluedDiagram L H hd)).curve c (ι c k) := by
  refine ⟨fun c k => if c then pieceUpper L H (.inl k) else pieceLower L H i (.inl k),
    fun c k => ?_⟩
  cases c
  · show leftLower L H i k = lowerCircle L H (lowerIndex L H ((lowerIndex L H).symm _))
    rw [Equiv.apply_symm_apply]; rfl
  · show leftUpper L H k = upperCircle L H (upperIndex L H ((upperIndex L H).symm _))
    rw [Equiv.apply_symm_apply]; rfl

/-- **Joined generators.**  A generator of the right piece at the arc completes those of the
capped left piece to generators of the glued diagram, by points in the interior of the right
core. -/
theorem exists_leftJoin (hd : 0 < L.genus + H.genus) {i : Fin 2} {η : H.Generator}
    (hη : i ∈ H.occupied η) :
    ∃ (join : (leftBased L H i).Generator → (gluedDiagram L H hd).Generator)
      (r : Multiset (GluedSurface L H)),
      (∀ z, SymmetricProductSpace.points (join z).1 = r + SymmetricProductSpace.points z.1) ∧
        ∀ p ∈ r, p ∈ interior (rightCore L H) := by
  classical
  set D := gluedDiagram L H hd
  set P := Cells.cellPair D
  set Q := FarFloer.Based.Cells.cellPair (leftBased L H i)
  obtain ⟨eC, heC⟩ := exists_leftGenerator_equiv L H i
  obtain ⟨eG, heG⟩ := exists_generator_equiv L H hd
  have hocc : ∀ z : (leftBased L H i).Generator, L.occupied (eC z).1 = (H.occupied η)ᶜ := by
    intro z
    obtain ⟨l, hl⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied η)
    obtain rfl : i = l := Finset.mem_singleton.1 (hl ▸ hη)
    obtain ⟨l', hl'⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied (eC z).1)
    obtain rfl : Fin.rev i = l' := Finset.mem_singleton.1 (hl' ▸ (eC z).2)
    rw [hl, hl']
    fin_cases i <;> decide
  set join : (leftBased L H i).Generator → D.Generator := fun z =>
    eG.symm ⟨((eC z).1, η), hocc z⟩ with hjoin
  have hfin : (right L H '' η.1).Finite :=
    ((finite_crossings H).subset fun b hb =>
      ⟨(generator_subset H η hb).1.1, (generator_subset H η hb).2⟩).image _
  set r : Multiset (GluedSurface L H) := hfin.toFinset.val
  have hsum : ∀ z : (leftBased L H i).Generator,
      SymmetricProductSpace.points (join z).1 = r + SymmetricProductSpace.points z.1 := by
    intro z
    obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective z.1
    obtain ⟨t', ht'⟩ := SymmetricProductSpace.mk_surjective (join z).1
    have h := heC z t ht
    have h' := heG _ t' ht'
    rw [hjoin, Equiv.apply_symm_apply] at h'
    simp only at h'
    rw [← h, union_comm] at h'
    refine points_eq_add ht ht' hfin h' (disjoint_left.2 ?_)
      (nodup_points (P := Q) z.2.1) (nodup_points (P := P) (join z).2.1)
    rintro _ ⟨b, hb, rfl⟩ hpz
    obtain ⟨a, ha, he⟩ := h.subset hpz
    exact left_ne_right L H (crossings_notMem L (generator_subset L (eC z).1 ha)) (mem_piece' L H
      (notMem_disc H (crossings_notMem H (generator_subset H η hb))
        (ball_subset_ball (by norm_num)))) he
  refine ⟨join, r, hsum, fun p hp => ?_⟩
  obtain ⟨b, hb, rfl⟩ := hfin.mem_toFinset.1 hp
  exact right_mem_interior_rightCore L H (notMem_disc H (crossings_notMem H
    (generator_subset H η hb)) (closedBall_subset_ball (by norm_num)))

/-- At a crossing in the interior of the right core such a function has point measure zero in the
glued diagram. -/
theorem pointMeasureAt_eq_zero_of_rightCore (hd : 0 < L.genus + H.genus) {i : Fin 2}
    {f : GluedSurface L H → ℤ}
    (hf : (FarFloer.Based.Cells.cellPair (leftBased L H i)).IsRegionConstant f)
    (hw : f (gluedBasepoint L H) = 0) {p : GluedSurface L H}
    (hp : p ∈ (Cells.cellPair (gluedDiagram L H hd)).crossings)
    (hR : p ∈ interior (rightCore L H)) :
    pointMeasureAt ((Cells.cellPair (gluedDiagram L H hd)).circles false)
      ((Cells.cellPair (gluedDiagram L H hd)).circles true) f p = 0 := by
  obtain ⟨ι, hι⟩ := exists_leftCurves (L := L) (H := H) hd i
  set P := Cells.cellPair (gluedDiagram L H hd)
  have hP := Subfamily.isRegionConstant hι hf
  rw [show pointMeasureAt (P.circles false) (P.circles true) f p = _ from
    CurvePair.pointMeasureAt_eq hP ⟨p, hp⟩, Finset.sum_eq_zero fun j _ => ?_]
  · simp
  obtain ⟨v, hvO, hv⟩ := mem_closure_iff.1 (P.mem_closure_cornerRegion (⟨p, hp⟩, j))
    _ isOpen_interior hR
  exact (hP _ (P.cornerPoint_mem_off _) v hv).symm.trans (eq_zero_of_notMem_interior_leftCore hf
    hw (Subfamily.off_subset hι (connectedComponentIn_subset _ _ hv))
    fun h => disjoint_left.1 (disjoint_interior_cores i) hvO h)

/-- At the marks such a function vanishes. -/
theorem apply_eq_zero_of_mem_leftMarks (hd : 0 < L.genus + H.genus) {i : Fin 2}
    {f : GluedSurface L H → ℤ}
    (hf : (FarFloer.Based.Cells.cellPair (leftBased L H i)).IsRegionConstant f)
    (hw : f (gluedBasepoint L H) = 0) {q : GluedSurface L H} (hq : q ∈ leftMarks L H hd) :
    f q = 0 := by
  obtain ⟨ι, hι⟩ := exists_leftCurves (L := L) (H := H) hd i
  rcases hq with ⟨m, rfl⟩ | ⟨hq, hqK⟩
  · exact hw
  · exact eq_zero_of_notMem_interior_leftCore hf hw (Subfamily.off_subset hι hq) hqK

/-- **Free domains of a capped left piece.**  When the left piece is nice, a non-negative domain
of the capped left piece that is zero at the basepoint is zero for index at most zero, and a bigon
or a square for index one. -/
theorem eq_zero_or_polygon_leftBased {i : Fin 2} (hL : IsNiceBordered L)
    (hcap : ∃ y : H.Generator, i ∈ H.occupied y) {x y : (leftBased L H i).Generator}
    {ψ : WhitneyClass (torus (range ∘ (leftBased L H i).lower))
      (torus (range ∘ (leftBased L H i).upper)) x.1 y.1}
    {f : GluedSurface L H → ℤ}
    (hdom : IsDomain (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper) ψ f)
    (hpos : ∀ q ∈ offCurves (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper),
      0 ≤ f q)
    (hw : f (gluedBasepoint L H) = 0) {μ : ℤ}
    (hind : IsMaslovIndex (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper) ψ μ)
    (hμ : μ ≤ 1) :
    (∀ q ∈ offCurves (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper), f q = 0) ∨
      μ = 1 ∧
        (IsPolygonDomain (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper) 1
            x.1 y.1 f ∨
          IsPolygonDomain (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper) 2
            x.1 y.1 f) := by
  classical
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  have : Nonempty (leftBased L H i).Surface := ⟨gluedBasepoint L H⟩
  set D := gluedDiagram L H hd
  set P := Cells.cellPair D
  set Q := FarFloer.Based.Cells.cellPair (leftBased L H i)
  have hQf : Q.IsRegionConstant f := CurvePair.isRegionConstant_of_isDomain hdom
  obtain ⟨ι, hι⟩ : ∃ ι : Bool → Fin L.genus → Fin (L.genus + H.genus),
      ∀ c k, Q.curve c k = P.curve c (ι c k) := exists_leftCurves hd i
  obtain ⟨η, hη⟩ := hcap
  obtain ⟨join, r, hsum, hr⟩ := exists_leftJoin hd hη
  have hzero : ∀ p ∈ r, pointMeasureAt (P.circles false) (P.circles true) f p = 0 := fun p hp =>
    pointMeasureAt_eq_zero_of_rightCore hd hQf hw (CurvePair.mem_crossings_of_mem_points (P := P)
      (z := (join x).1) (join x).2 (by rw [hsum x]; exact Multiset.mem_add.2 (.inl hp))) (hr p hp)
  -- a bigon or a square
  exact Subfamily.eq_zero_or_polygon (P := P) (Q := Q) hι hdom
      (fun c k => by
        cases c
        exacts [(gluedBased L H).contMDiff_lower k, (gluedBased L H).contMDiff_upper k])
      (M := leftMarks L H hd) (isNice_leftMarks hd hL)
      (union_subset (range_w_subset_off D) sdiff_subset)
      (fun c q hq => (exists_w_mem_component D c q hq).imp fun w h => ⟨.inl h.1, h.2⟩)
      x.2 y.2 (join x).2 (join y).2
      (hsum x) (hsum y) hzero (fun q hq => hpos q hq)
      (fun q hq => apply_eq_zero_of_mem_leftMarks hd hQf hw hq)
      hind hμ

/-- A class of a capped left piece with domain zero has index zero. -/
theorem index_eq_zero_leftBased {i : Fin 2} {x y : (leftBased L H i).Generator}
    {ψ : WhitneyClass (torus (range ∘ (leftBased L H i).lower))
      (torus (range ∘ (leftBased L H i).upper)) x.1 y.1}
    {f : GluedSurface L H → ℤ}
    (hdom : IsDomain (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper) ψ f)
    (h0 : ∀ q ∈ offCurves (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper),
      f q = 0)
    {μ : ℤ}
    (hind : IsMaslovIndex (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper) ψ μ) :
    μ = 0 := by
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  have : Nonempty (leftBased L H i).Surface := ⟨gluedBasepoint L H⟩
  obtain ⟨ι, hι⟩ := exists_leftCurves (L := L) (H := H) hd i
  have h := Subfamily.maslovIndex_eq (P := Cells.cellPair (gluedDiagram L H hd))
    (Q := FarFloer.Based.Cells.cellPair (leftBased L H i)) hι hdom
    (fun c k => by
      cases c
      exacts [(gluedBased L H).contMDiff_lower k, (gluedBased L H).contMDiff_upper k]) x.2 y.2 hind
  set P := Cells.cellPair (gluedDiagram L H hd)
  set Q := FarFloer.Based.Cells.cellPair (leftBased L H i)
  have he : eulerMeasure (P.circles false) (P.circles true) f = 0 :=
    (eulerMeasure_congr (g := fun _ => (0 : ℤ)) fun q hq => h0 q (Subfamily.off_subset hι hq)).trans
      (by simp [eulerMeasure, regionValue])
  have hm : ∀ z : SymmetricProductSpace (GluedSurface L H) L.genus,
      pointMeasure (Q.circles false) (Q.circles true) f z = 0 := fun z =>
    (pointMeasure_congr (g := fun _ => (0 : ℤ)) (fun q hq => h0 q hq) z).trans
      (Multiset.sum_eq_zero fun v hv => by
        obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hv
        simp [pointMeasureAt])
  have h' : (μ : ℚ) = 0 + 0 + 0 :=
    h.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) he (hm x.1)) (hm y.1))
  simpa using h'

/-- **The free discs of a capped left piece are regular** at the complex structure, when the left
piece is nice and the right one has a generator at the arc. -/
theorem isFreeRegular_leftBased (L : AnalyticBorderedDiagram W.reverse)
    (H : AnalyticBorderedDiagram W) (i : Fin 2) (hL : IsNiceBordered L)
    (hcap : ∃ y : H.Generator, i ∈ H.occupied y) :
    IsFreeRegular (leftBased L H i)
      (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus)) := by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  intro x y ψ μ hμ hfree hind u hu hne
  obtain ⟨A⟩ := nonempty_analyticData (leftBased L H i)
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le (leftBased L H i)
  obtain ⟨f, hf, hpos, hconst⟩ := (hG A _ A.isPath_complexStructurePath x y ψ).1 u hu
  have hw : f (gluedBasepoint L H) = 0 :=
    (hf.isWFree_iff fun m => (leftBased L H i).w_notMem m).1 hfree ⟨0, Nat.one_pos⟩
  rcases eq_zero_or_polygon_leftBased hL hcap hf (fun q hq => hpos q hq) hw hind hμ
      with hf0 | ⟨-, hpoly⟩
  · obtain ⟨z, z', hzz⟩ := hne
    exact absurd ((hconst fun q hq => hf0 q hq) z |>.trans ((hconst fun q hq => hf0 q hq) z').symm)
      hzz
  · exact (FarFloer.Based.NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A hp hp'
      (FarFloer.Based.TR.hasDiscIndex_of_smooth hp hp' (FarFloer.Based.TR.hasSmoothDiscs A))
      hpoly).2 ψ hf u hu

end FloerTheory.BorderedUniqueness

end
