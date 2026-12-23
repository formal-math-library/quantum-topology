/-
The rectangle at the puncture cut from a polygon by the neck.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.FloerTheory.BorderedNice.Cell
import Canon.Lemmas.FloerTheory.BorderedPairing.CellOfGlued.Disc
import Canon.Lemmas.FloerAnalysis.NICE.PolygonModel

/-!
# The rectangle of a piece

A polygon with at most four corners that reads the sectors of one chord in a piece, with a corner
in the piece and one elsewhere, has exactly two corners in the piece, one on each end.  The side
between them is on the upper circles and the rest of the boundary of the cut disc on the lower
curves, so the piece of the domain is a cell once its index is one.

## Main results

* `FloerTheory.BorderedPairing.exists_cell_of_arcs`: a cell with one corner at each end.
* `FloerTheory.BorderedPairing.PiecePolygon.exists_corner`: a corner in the piece.
* `FloerTheory.BorderedPairing.PiecePolygon.exists_cell`: the two corners and the cell.
-/

open scoped Manifold Topology Real ComplexConjugate
open Set Filter Metric HeegaardFloer SymmetricProductSpace FloerAnalysis BorderedFloer
  BorderedFloer.Gluing FloerAnalysis.Cells
open FloerAnalysis.NICE (circlePoint arc norm_circlePoint circlePoint_ne circlePoint_add_two_pi
  continuous_circlePoint exists_circlePoint_eq)

noncomputable section

namespace FloerTheory.BorderedPairing

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {c : Fin (4 * k) × Fin (4 * k)}

/-- A disc with one corner at each end, reaching the puncture on the arc after the lower one, is
a cell of index one. -/
theorem exists_cell_of_arcs {x y : H.Generator} {n : H.Surface → ℤ} {p : ℂ → H.Surface}
    {c₀ c₁ : ℝ} (h01 : c₀ < c₁) (h10 : c₁ < c₀ + 2 * π) (hc : c.1 < c.2)
    (hcont : ContinuousOn p (closedBall 0 1)) (hinj : InjOn p (closedBall 0 1))
    (hopen : IsOpen (p '' ball 0 1))
    (hdom : ∀ a ∉ H.alphaSet ∪ H.betaSet, n a = (p '' ball 0 1).indicator 1 a)
    (hbot : x.1 \ y.1 = {p (circlePoint c₀)}) (htop : y.1 \ x.1 = {p (circlePoint c₁)})
    (hα : ∀ u ∈ Icc c₀ c₁, p (circlePoint u) ∈ H.alphaSet)
    (hβ : ∀ u ∈ Icc c₁ (c₀ + 2 * π), p (circlePoint u) ∈ H.betaSet)
    (hconvex : ∀ a ∈ x.1 \ y.1 ∪ y.1 \ x.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n a = 1 / 4)
    (hcommon : ∀ a ∈ x.1 ∩ y.1, a ∉ p '' closedBall 0 1)
    (hbase : ∀ a ∈ H.baseRay, n a = 0)
    (hpunct : ∃ u ∈ Ioo c₀ c₁, p (circlePoint u) = H.puncture)
    (hsec : p '' ball 0 1 ∩ H.endChart.symm '' ball 0 (1 / 2) =
      (fun q : ℝ × ℝ => H.endChart.symm ((q.1 : ℂ) * circlePoint q.2)) ''
        Ioo 0 (1 / 2) ×ˢ Ioo (H.angle c.2) (H.angle c.1))
    (hindex : H.embeddedIndex x y n [{c}] = 1) :
    Nonempty (BorderedNice.Cell H x y [{c}] n) := by
  set θ : ℕ → ℝ := fun i => if i = 0 then c₀ else if i = 1 then c₁ else c₀ + 2 * π
  have h1 : Iio 1 = ({0} : Set ℕ) := by
    ext i
    simp
  refine ⟨⟨1, .inl rfl, p, hcont, hinj, hopen, hdom, θ, ?_, rfl, ?_, ?_, ?_, ?_, hconvex, hcommon,
    hbase, .inr ⟨c, hc, rfl, rfl, hpunct, 1 / 2, ⟨by norm_num, by norm_num⟩, hsec⟩, hindex⟩⟩
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [θ, h01, h10]
  · rw [h1, image_singleton, hbot]
    rfl
  · rw [h1, image_singleton, htop]
    rfl
  · intro i hi t ht
    obtain rfl : i = 0 := by omega
    exact hα t ht
  · intro i hi t ht
    obtain rfl : i = 0 := by omega
    exact hβ t ht

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {d : ℕ}

variable (H) in
/-- A polygon disc in a surface with a piece, reading the sectors of a chord there, with ends
that restrict to generators of the piece. -/
structure PiecePolygon (ι : OpenPartialHomeomorph H.Surface Y) (P : CurvePair Y d) (f : Y → ℤ)
    (c : Fin (4 * k) × Fin (4 * k)) (e : ℂ → Y) (x y : SymmetricProductSpace Y d)
    (x₁ y₁ : H.Generator) : Prop where
  /-- The piece reads the chord. -/
  chord : ChordAt H ι P f c
  /-- The polygon. -/
  disc : P.IsPolygonDisc f e
  /-- The first end is a tuple on both families. -/
  first_mem : x ∈ torus (P.circles false) ∩ torus (P.circles true)
  /-- So is the second. -/
  second_mem : y ∈ torus (P.circles false) ∩ torus (P.circles true)
  /-- The corners are those of a domain. -/
  defect : P.HasDefect x y f
  /-- No point of the ends is inside. -/
  empty : ∀ q, q ∈ points x ∨ q ∈ points y → q ∉ interior (P.polygonSet f)
  /-- The first end in the piece. -/
  first_iff : ∀ q ∈ H.alphaSet ∩ H.betaSet, (ι q ∈ points x ↔ q ∈ x₁.1)
  /-- The second end in the piece. -/
  second_iff : ∀ q ∈ H.alphaSet ∩ H.betaSet, (ι q ∈ points y ↔ q ∈ y₁.1)
  /-- The basepoint is not covered. -/
  base : ∀ a ∈ H.baseRay, pieceDomain H ι f a = 0

namespace PiecePolygon

variable {ι : OpenPartialHomeomorph H.Surface Y} {P : CurvePair Y d} {f : Y → ℤ} {e : ℂ → Y}
  {x y : SymmetricProductSpace Y d} {x₁ y₁ : H.Generator}
  (h : PiecePolygon H ι P f c e x y x₁ y₁)
include h

/-- A crossing of the surface outside the disc is a crossing of the diagram. -/
theorem crossing_of_outer {a : H.Surface} (ha : a ∈ outerClosed H) (hq : ι a ∈ P.crossings) :
    a ∈ H.alphaSet ∩ H.betaSet :=
  ⟨(h.chord.piece.mem_lower a (outerClosed_notMem H ha)).1 hq.1,
    (h.chord.piece.mem_upper a (outerClosed_notMem H ha)).1 hq.2⟩

/-- A crossing of the diagram is outside the disc and in the piece. -/
theorem crossing_spec {q : H.Surface} (hq : q ∈ H.alphaSet ∩ H.betaSet) :
    q ∈ ι.source ∧ ι q ∈ ι '' outerOpen H ∧ ι q ∈ P.crossings :=
  ⟨h.chord.piece.mem_source q (outerClosed_notMem H
      (outerOpen_subset H (crossing_mem_outerOpen H (notMem_source_of_crossing hq)))),
    mem_image_of_mem ι (crossing_mem_outerOpen H (notMem_source_of_crossing hq)),
    h.chord.piece.mem_crossing hq⟩

/-- The boundary of the cut disc outside the circle, on a side of the lower family, runs on the
α-curves. -/
theorem mem_alphaSet_of_union {p : ℂ → H.Surface} {u : ℝ}
    (hp : ∃ a ∈ outerClosed H, ι a = e (circlePoint u) ∧
      (a ∉ H.endChart.source → p (circlePoint u) = a) ∧
      (a ∈ H.endChart.source → p (circlePoint u) ∈ H.endChart.source ∧
        p (circlePoint u) ∈ H.alphaSet))
    (hu : e (circlePoint u) ∈ P.union false) : p (circlePoint u) ∈ H.alphaSet := by
  obtain ⟨a, ha, he, h1, h2⟩ := hp
  by_cases hs : a ∈ H.endChart.source
  · exact (h2 hs).2
  · rw [h1 hs]
    exact (h.chord.piece.mem_lower a (outerClosed_notMem H ha)).1 (he ▸ hu)

/-- A point of the circle of radius `5/8` is off the upper family. -/
theorem notMem_upper_of_circle {u : ℝ} (hA : e (circlePoint u) ∈ ι '' outerClosed H)
    (hU : e (circlePoint u) ∉ ι '' outerOpen H) : e (circlePoint u) ∉ P.union true := by
  obtain ⟨a, ha, he⟩ := hA
  rcases outerClosed_cases H ha with ha' | ⟨w, hw, rfl⟩
  · exact absurd ⟨a, ha', he⟩ hU
  · exact fun hu => symm_notMem_betaSet H (by rw [hw]; norm_num)
      ((h.chord.piece.mem_upper _ (outerClosed_notMem H ha)).1 (he ▸ hu))

/-- **There is a corner in the piece.**  Otherwise the boundary of the cut disc is on the α-curves
and the disc covers their connected complement, with the basepoint. -/
theorem exists_corner :
    ∃ q ∈ H.alphaSet ∩ H.betaSet, ∃ p : P.Crossing, P.IsCorner f p ∧ (p : Y) = ι q := by
  by_contra hno
  obtain ⟨p, s, t, hst, hts, hpc, -, hpo, hdom, houter, hinner, -, -, -⟩ :=
    h.chord.exists_disc h.disc
  have hcor : ∀ u ∈ Icc s t, ¬ P.IsCornerAt f e u := by
    rintro u hu ⟨q, hq, he⟩
    obtain ⟨a, ha, hae, -, -⟩ := houter u hu
    exact hno ⟨a, h.crossing_of_outer ha (by rw [hae, he]; exact q.2), q, hq, (hae.trans he).symm⟩
  obtain ⟨b, i, hside⟩ := h.disc.exists_side hst fun u hu => hcor u (Ioo_subset_Icc_self hu)
  have hs : e (circlePoint s) ∉ P.union true := by
    obtain ⟨a, ha, hae, -, -⟩ := houter s (left_mem_Icc.2 hst.le)
    refine h.notMem_upper_of_circle ⟨a, ha, hae⟩ ?_
    rw [← circlePoint_add_two_pi s]
    exact (hinner _ (right_mem_Icc.2 hts.le)).1
  have hb : b = false := by
    cases b
    · rfl
    · exact absurd (CurvePair.IsPolygonDisc.mem_union_of_mem_circles
        (hside _ ⟨s, left_mem_Icc.2 hst.le, rfl⟩)) hs
  subst hb
  have hsph : p '' sphere 0 1 ⊆ H.alphaSet := by
    rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨u, hu, rfl⟩ := exists_circlePoint_eq s (mem_sphere_zero_iff_norm.1 hξ)
    rcases le_or_gt u t with hut | hut
    · exact h.mem_alphaSet_of_union (houter u ⟨hu.1, hut⟩)
        (CurvePair.IsPolygonDisc.mem_union_of_mem_circles (hside _ ⟨u, ⟨hu.1, hut⟩, rfl⟩))
    · exact (hinner u ⟨hut.le, hu.2.le⟩).2.2
  set j : Fin (4 * k + 1) := ⟨c.2, by omega⟩
  have hj : pieceDomain H ι f (H.sectorPoint j) = 1 := by
    rw [h.chord.profile, sectorProfile_singleton, if_pos ⟨h.chord.lt, le_rfl⟩]
    rfl
  have hjW : H.sectorPoint j ∈ p '' ball 0 1 := by
    classical
    by_contra hW
    rw [hdom _ (H.sectorPoint_notMem j), indicator_of_notMem hW] at hj
    exact zero_ne_one hj
  have hK : IsClosed (p '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hpc).isClosed
  have hcov : H.alphaSetᶜ ⊆ p '' ball 0 1 ∪ (p '' closedBall 0 1)ᶜ := fun a ha => by
    by_contra hn
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
    obtain ⟨ξ, hξ, rfl⟩ := hn.2
    exact ha (hsph ⟨ξ, closedBall_sdiff_ball (x := (0 : ℂ)) (ε := 1) ▸
      ⟨hξ, fun hξ' => hn.1 (mem_image_of_mem p hξ')⟩, rfl⟩)
  have hall : H.alphaSetᶜ ⊆ p '' ball 0 1 := by
    have hconn : IsPreconnected H.alphaSetᶜ := H.connected.1.isPreconnected
    refine (hconn.subset_or_subset hpo hK.isOpen_compl (disjoint_left.2 fun a ha ha' =>
      ha' (image_mono ball_subset_closedBall ha)) hcov).resolve_right fun hsub => ?_
    exact hsub (fun ha => H.sectorPoint_notMem j (.inl ha))
      (image_mono ball_subset_closedBall hjW)
  have ha : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hα := (DomainFiniteness.baseRay_subset H ha).2
  have hβ : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∉ H.betaSet :=
    symm_notMem_betaSet H (by rw [Complex.norm_real]; norm_num)
  have h0 := h.base _ ha
  rw [hdom _ (fun hu => hu.elim hα hβ), indicator_of_mem (hall hα)] at h0
  exact one_ne_zero h0

/-- **The corners and the cell.**  With at most four corners, one of them outside the piece, the
piece has one corner at each end, the common points are off the polygon, and the piece of the
domain is a cell if its index is one. -/
theorem exists_cell {N : ℕ} (hN : N ≤ 4) (hm : {p : P.Crossing | P.IsCorner f p}.ncard = N)
    (hout : ∃ p : P.Crossing, P.IsCorner f p ∧ ∀ q ∈ H.alphaSet ∩ H.betaSet, ι q ≠ p)
    (hquarter : ∀ q ∈ H.alphaSet ∩ H.betaSet, ∀ p : P.Crossing, P.IsCorner f p → (p : Y) = ι q →
      pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet)
        (pieceDomain H ι f) q = 1 / 4) :
    ∃ a b, x₁.1 \ y₁.1 = {a} ∧ y₁.1 \ x₁.1 = {b} ∧
      (∀ q ∈ ({a, b} : Set H.Surface), pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) (pieceDomain H ι f) q = 1 / 4) ∧
      (∀ q ∈ x₁.1 ∩ y₁.1, ι q ∉ P.polygonSet f) ∧
      (H.embeddedIndex x₁ y₁ (pieceDomain H ι f) [{c}] = 1 →
        Nonempty (BorderedNice.Cell H x₁ y₁ [{c}] (pieceDomain H ι f))) := by
  obtain ⟨q₀, hq₀, p₀, hp₀, hp₀e⟩ := h.exists_corner
  obtain ⟨p, s, t, hst, hts, hpc, hpi, hpo, hdom, houter, hinner, hpunct, hsec, hcl⟩ :=
    h.chord.exists_disc h.disc
  have hd := h.disc
  obtain ⟨θ, hθ, hrange⟩ := hd.exists_angles hm s
  have hmem : ∀ i, θ i ∈ Ico s (s + 2 * π) ∧ P.IsCornerAt f e (θ i) := fun i => by
    have := mem_range_self (f := θ) i
    rwa [hrange] at this
  have hA : ∀ u ∈ Icc s t, e (circlePoint u) ∈ ι '' outerClosed H := fun u hu => by
    obtain ⟨a, ha, he, -, -⟩ := houter u hu
    exact ⟨a, ha, he⟩
  have hend : ∀ u, u = s ∨ u = t → e (circlePoint u) ∉ P.union true := by
    rintro u (rfl | rfl)
    · refine h.notMem_upper_of_circle (hA _ (left_mem_Icc.2 hst.le)) ?_
      rw [← circlePoint_add_two_pi u]
      exact (hinner _ (right_mem_Icc.2 hts.le)).1
    · exact h.notMem_upper_of_circle (hA _ (right_mem_Icc.2 hst.le))
        (hinner _ (left_mem_Icc.2 hts.le)).1
  have hne_st : ∀ i, θ i ≠ s ∧ θ i ≠ t := fun i => by
    obtain ⟨q, -, he⟩ := (hmem i).2
    exact ⟨fun hu => hend _ (.inl rfl) (hu ▸ he ▸ q.2.2),
      fun hu => hend _ (.inr rfl) (hu ▸ he ▸ q.2.2)⟩
  have hin_iff : ∀ i, θ i < t ↔ ∃ q ∈ H.alphaSet ∩ H.betaSet, e (circlePoint (θ i)) = ι q := by
    intro i
    constructor
    · intro hi
      obtain ⟨a, ha, he, -, -⟩ := houter (θ i) ⟨(hmem i).1.1, hi.le⟩
      obtain ⟨q, -, hqe⟩ := (hmem i).2
      exact ⟨a, h.crossing_of_outer ha (by rw [he, hqe]; exact q.2), he.symm⟩
    · rintro ⟨q, hq, he⟩
      by_contra hi
      exact (hinner (θ i) ⟨not_lt.1 hi, (hmem i).1.2.le⟩).1 (he ▸ (h.crossing_spec hq).2.1)
  have hidx : ∀ q : P.Crossing, P.IsCorner f q → ∃ i, e (circlePoint (θ i)) = q := fun q hq => by
    obtain ⟨u, hu, he⟩ := hd.exists_angle_of_isCorner s hq
    obtain ⟨i, rfl⟩ : u ∈ range θ := hrange ▸ ⟨hu, q, hq, he⟩
    exact ⟨i, he⟩
  obtain ⟨i₀, hi₀⟩ := hidx p₀ hp₀
  have hlow : θ i₀ < t := (hin_iff i₀).2 ⟨q₀, hq₀, hi₀.trans hp₀e⟩
  obtain ⟨pe, hpe, hpe'⟩ := hout
  obtain ⟨i₁, hi₁⟩ := hidx pe hpe
  have hhigh : t < θ i₁ := lt_of_le_of_ne (not_lt.1 fun hi => by
    obtain ⟨q, hq, he⟩ := (hin_iff i₁).1 hi
    exact hpe' q hq (he.symm.trans hi₁)) (hne_st i₁).2.symm
  -- a side through an end of the arc is on the lower family
  have hside_false : ∀ {A B u : ℝ}, A < B → (∀ v ∈ Ioo A B, ¬ P.IsCornerAt f e v) →
      u ∈ Icc A B → e (circlePoint u) ∉ P.union true →
      ∀ ζ ∈ arc A B, e ζ ∈ P.union false := by
    intro A B u hAB hno hu hnu
    obtain ⟨b, i, hside⟩ := hd.exists_side hAB hno
    cases b
    · exact fun ζ hζ => CurvePair.IsPolygonDisc.mem_union_of_mem_circles (hside ζ hζ)
    · exact absurd (CurvePair.IsPolygonDisc.mem_union_of_mem_circles (hside _ ⟨u, hu, rfl⟩)) hnu
  have hperiodic : ∀ v, P.IsCornerAt f e (v + 2 * π) ↔ P.IsCornerAt f e v := fun v => by
    simp only [CurvePair.IsCornerAt, circlePoint_add_two_pi]
  have hbetween : ∀ {A B : ℝ}, s ≤ A → B ≤ s + 2 * π → (∀ i, θ i ∉ Ioo A B) →
      ∀ v ∈ Ioo A B, ¬ P.IsCornerAt f e v := fun hA hB hno v hv hvc => by
    obtain ⟨i, rfl⟩ : v ∈ range θ := hrange ▸ ⟨⟨hA.trans hv.1.le, hv.2.trans_le hB⟩, hvc⟩
    exact hno i hv
  have hN2 : 2 ≤ N := by
    have hne : i₀ ≠ i₁ := fun hi => (lt_asymm hlow) (hi ▸ hhigh)
    have h1 := i₀.2
    have h2 := i₁.2
    by_contra hlt
    exact hne (Fin.ext (by omega))
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  set l : Fin (M + 2) := Fin.last _
  have h0 : θ 0 < t := (hθ.monotone (Fin.zero_le i₀)).trans_lt hlow
  have hl : t < θ l := hhigh.trans_le (hθ.monotone (Fin.le_last i₁))
  have hs0 : s < θ 0 := lt_of_le_of_ne (hmem 0).1.1 (hne_st 0).1.symm
  -- the side across the lower end
  have hwrap : ∀ ζ ∈ arc (θ l - 2 * π) (θ 0), e ζ ∈ P.union false := by
    refine hside_false (by linarith [(hmem l).1.2]) ?_ ⟨by linarith [(hmem l).1.2], hs0.le⟩
      (hend s (.inl rfl))
    intro v hv hvc
    rcases lt_or_ge v s with hvs | hvs
    · obtain ⟨i, hi⟩ : v + 2 * π ∈ range θ :=
        hrange ▸ ⟨⟨by linarith [hv.1, (hmem l).1.1], by linarith⟩, (hperiodic v).2 hvc⟩
      have := hθ.monotone (Fin.le_last i)
      linarith [hv.1]
    · obtain ⟨i, hi⟩ : v ∈ range θ :=
        hrange ▸ ⟨⟨hvs, hv.2.trans ((hmem 0).1.2)⟩, hvc⟩
      have := hθ.monotone (Fin.zero_le i)
      linarith [hv.2]
  have h1t : θ 1 < t := by
    by_contra hge
    have ht1 : t < θ 1 := lt_of_le_of_ne (not_lt.1 hge) (hne_st 1).2.symm
    have hno : ∀ i, θ i ∉ Ioo (θ 0) (θ 1) := fun i hi => by
      have a := hθ.lt_iff_lt.1 hi.1
      have b := hθ.lt_iff_lt.1 hi.2
      rw [Fin.lt_def] at a b
      simp only [Fin.val_zero, Fin.val_one] at a b
      omega
    have := hd.family_ne (by linarith [(hmem l).1.2] : θ l - 2 * π < θ 0) (h0.trans ht1) (hmem 0).2
      hwrap (hside_false (h0.trans ht1) (hbetween hs0.le (hmem 1).1.2.le hno) ⟨h0.le, ht1.le⟩
        (hend t (.inr rfl)))
    exact Bool.false_ne_true this
  have hM : M = 2 := by
    have hne1 : (1 : Fin (M + 2)) ≠ l := fun he => by rw [← he] at hl; linarith
    have hM0 : M ≠ 0 := fun hM0 => hne1 (Fin.ext (by simp [l, hM0]))
    have hM1 : M ≠ 1 := fun hM1 => by
      subst hM1
      have hno : ∀ i, θ i ∉ Ioo (θ 1) (θ l) := fun i hi => by
        have a := hθ.lt_iff_lt.1 hi.1
        have b := hθ.lt_iff_lt.1 hi.2
        rw [Fin.lt_def] at a b
        simp only [l, Fin.val_one, Fin.val_last] at a b
        omega
      have h1s : s ≤ θ 1 := (hmem 1).1.1
      have hlast : ∀ ζ ∈ arc (θ l) (θ 0 + 2 * π), e ζ ∈ P.union false := by
        rintro _ ⟨v, hv, rfl⟩
        refine hwrap _ ⟨v - 2 * π, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
        rw [← circlePoint_add_two_pi (v - 2 * π), sub_add_cancel]
      have := hd.family_ne (h1t.trans hl) (by linarith [(hmem l).1.2] : θ l < θ 0 + 2 * π)
        (hmem l).2 (hside_false (h1t.trans hl) (hbetween h1s (hmem l).1.2.le hno)
          ⟨h1t.le, hl.le⟩ (hend t (.inr rfl))) hlast
      exact Bool.false_ne_true this
    omega
  subst hM
  have hl3 : l = 3 := rfl
  rw [hl3] at hl hwrap
  have h2t : t < θ 2 := by
    by_contra hge
    have ht2 : θ 2 < t := lt_of_le_of_ne (not_lt.1 hge) (hne_st 2).2
    have hno : ∀ i, θ i ∉ Ioo (θ 2) (θ 3) := fun i hi => by
      have a := hθ.lt_iff_lt.1 hi.1
      have b := hθ.lt_iff_lt.1 hi.2
      rw [Fin.lt_def] at a b
      change 2 < (i : ℕ) at a
      change (i : ℕ) < 3 at b
      omega
    have hlast : ∀ ζ ∈ arc (θ 3) (θ 0 + 2 * π), e ζ ∈ P.union false := by
      rintro _ ⟨v, hv, rfl⟩
      refine hwrap _ ⟨v - 2 * π, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
      rw [← circlePoint_add_two_pi (v - 2 * π), sub_add_cancel]
    have := hd.family_ne (ht2.trans hl) (by linarith [(hmem 3).1.2] : θ 3 < θ 0 + 2 * π)
      (hmem 3).2 (hside_false (ht2.trans hl) (hbetween (hmem 2).1.1 (hmem 3).1.2.le hno)
        ⟨ht2.le, hl.le⟩ (hend t (.inr rfl))) hlast
    exact Bool.false_ne_true this
  have h01 : θ 0 < θ 1 := hθ (by decide)
  have hno01 : ∀ i, θ i ∉ Ioo (θ 0) (θ 1) := fun i hi => by
    have a := hθ.lt_iff_lt.1 hi.1
    have b := hθ.lt_iff_lt.1 hi.2
    rw [Fin.lt_def] at a b
    change 0 < (i : ℕ) at a
    change (i : ℕ) < 1 at b
    omega
  obtain ⟨b, iu, hmid, -, hxy, hyx⟩ := hd.exists_side_ends h.first_mem h.second_mem h.defect h01
    (by linarith [(hmem 1).1.2]) (hmem 0).2 (hmem 1).2
    (hbetween hs0.le (hmem 1).1.2.le hno01)
  have hb : b = true := by
    have := hd.family_ne (by linarith [(hmem 3).1.2] : θ 3 - 2 * π < θ 0) h01 (hmem 0).2 hwrap
      fun ζ hζ => CurvePair.IsPolygonDisc.mem_union_of_mem_circles (hmid ζ hζ)
    simpa using this
  subst hb
  have hrest : ∀ ζ ∈ arc (θ 1) (θ 2), e ζ ∈ P.union false := by
    refine hside_false (h1t.trans h2t) (hbetween (hmem 1).1.1 (hmem 2).1.2.le fun i hi => ?_)
      ⟨h1t.le, h2t.le⟩ (hend t (.inr rfl))
    have a := hθ.lt_iff_lt.1 hi.1
    have b := hθ.lt_iff_lt.1 hi.2
    rw [Fin.lt_def] at a b
    change 1 < (i : ℕ) at a
    change (i : ℕ) < 2 at b
    omega
  -- the two corners in the piece
  have hat : ∀ i, θ i < t → ∃ q ∈ H.alphaSet ∩ H.betaSet, ∃ r : P.Crossing, P.IsCorner f r ∧
      (r : Y) = ι q ∧ e (circlePoint (θ i)) = ι q ∧ p (circlePoint (θ i)) = q := fun i hi => by
    obtain ⟨a, ha, he, h1, -⟩ := houter (θ i) ⟨(hmem i).1.1, hi.le⟩
    obtain ⟨r, hr, hre⟩ := (hmem i).2
    have hq := h.crossing_of_outer ha (by rw [he, hre]; exact r.2)
    exact ⟨a, hq, r, hr, (he.trans hre).symm, he.symm, h1 (notMem_source_of_crossing hq)⟩
  obtain ⟨a₀, ha₀, r₀, hr₀, hr₀e, he₀, hp₀'⟩ := hat 0 h0
  obtain ⟨a₁, ha₁, r₁, hr₁, hr₁e, he₁, hp₁'⟩ := hat 1 h1t
  rw [he₀, he₁, h.first_iff a₀ ha₀, h.second_iff a₁ ha₁] at hxy
  rw [he₀, he₁, h.first_iff a₁ ha₁, h.second_iff a₀ ha₀] at hyx
  have hone₀ := hd.mem_iff_of_isCorner h.first_mem.1 h.second_mem.1 h.defect hr₀
  rw [hr₀e, h.first_iff a₀ ha₀, h.second_iff a₀ ha₀] at hone₀
  have hone₁ := hd.mem_iff_of_isCorner h.first_mem.1 h.second_mem.1 h.defect hr₁
  rw [hr₁e, h.first_iff a₁ ha₁, h.second_iff a₁ ha₁] at hone₁
  have honly : ∀ q ∈ H.alphaSet ∩ H.betaSet, ∀ r : P.Crossing, P.IsCorner f r →
      (r : Y) = ι q → q = a₀ ∨ q = a₁ := by
    intro q hq r hr hre
    obtain ⟨i, hi⟩ := hidx r hr
    have hit := (hin_iff i).2 ⟨q, hq, hi.trans hre⟩
    obtain ⟨a, ha, r', -, -, he', -⟩ := hat i hit
    have hqa : q = a := ι.injOn (h.crossing_spec hq).1 (h.crossing_spec ha).1
      (hre.symm.trans (hi.symm.trans he'))
    have hi2 : i < 2 := hθ.lt_iff_lt.1 (hit.trans h2t)
    rcases (by decide : ∀ j : Fin (2 + 2), j < 2 → j = 0 ∨ j = 1) i hi2 with rfl | rfl
    · exact .inl (hqa.trans (ι.injOn (h.crossing_spec ha).1 (h.crossing_spec ha₀).1
        (he'.symm.trans he₀)))
    · exact .inr (hqa.trans (ι.injOn (h.crossing_spec ha).1 (h.crossing_spec ha₁).1
        (he'.symm.trans he₁)))
  have hcommon : ∀ q ∈ x₁.1 ∩ y₁.1, ι q ∉ P.polygonSet f := fun q hq hK => by
    have hqc : q ∈ H.alphaSet ∩ H.betaSet :=
      ⟨(x₁.2.1 hq.1).1.1, (x₁.2.1 hq.1).2⟩
    have hr := hd.isCorner_of_mem_points (p := ⟨ι q, (h.crossing_spec hqc).2.2⟩) h.first_mem
      h.second_mem h.defect h.empty ⟨p₀, hp₀⟩ (.inl ((h.first_iff q hqc).2 hq.1)) hK
    exact (hd.mem_iff_of_isCorner h.first_mem.1 h.second_mem.1 h.defect hr).1
      ((h.first_iff q hqc).2 hq.1) ((h.second_iff q hqc).2 hq.2)
  have hsdiff : ∀ q ∈ x₁.1 \ y₁.1 ∪ y₁.1 \ x₁.1, q = a₀ ∨ q = a₁ := fun q hq => by
    have hqc : q ∈ H.alphaSet ∩ H.betaSet := by
      rcases hq with hq | hq
      exacts [⟨(x₁.2.1 hq.1).1.1, (x₁.2.1 hq.1).2⟩,
        ⟨(y₁.2.1 hq.1).1.1, (y₁.2.1 hq.1).2⟩]
    by_cases hr : P.IsCorner f ⟨ι q, (h.crossing_spec hqc).2.2⟩
    · exact honly q hqc _ hr rfl
    · have hiff := hd.mem_iff_of_not_isCorner h.defect hr
      rw [show ((⟨ι q, (h.crossing_spec hqc).2.2⟩ : P.Crossing) : Y) = ι q from rfl,
        h.first_iff q hqc, h.second_iff q hqc] at hiff
      rcases hq with hq | hq
      exacts [absurd (hiff.1 hq.1) hq.2, absurd (hiff.2 hq.1) hq.2]
  have hconv : ∀ q ∈ ({a₀, a₁} : Set H.Surface), pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) (pieceDomain H ι f) q = 1 / 4 := by
    rintro q (rfl | rfl)
    exacts [hquarter _ ha₀ r₀ hr₀ hr₀e, hquarter _ ha₁ r₁ hr₁ hr₁e]
  -- the boundary of the disc
  have hwrap' : ∀ u ∈ Icc s (θ 0), p (circlePoint u) ∈ H.alphaSet := fun u hu =>
    h.mem_alphaSet_of_union (houter u ⟨hu.1, hu.2.trans h0.le⟩)
      (hwrap _ ⟨u, ⟨by linarith [hu.1, (hmem 3).1.2], hu.2⟩, rfl⟩)
  have hα : ∀ u ∈ Icc (θ 1) (θ 0 + 2 * π), p (circlePoint u) ∈ H.alphaSet := fun u hu => by
    rcases le_or_gt u t with hut | hut
    · exact h.mem_alphaSet_of_union (houter u ⟨(hmem 1).1.1.trans hu.1, hut⟩)
        (hrest _ ⟨u, ⟨hu.1, hut.trans h2t.le⟩, rfl⟩)
    rcases le_or_gt u (s + 2 * π) with hus | hus
    · exact (hinner u ⟨hut.le, hus⟩).2.2
    · rw [← sub_add_cancel u (2 * π), circlePoint_add_two_pi]
      exact hwrap' _ ⟨by linarith, by linarith [hu.2]⟩
  have hβ : ∀ u ∈ Icc (θ 0) (θ 1), p (circlePoint u) ∈ H.betaSet := fun u hu => by
    obtain ⟨a, ha, he, h1, -⟩ := houter u ⟨hs0.le.trans hu.1, hu.2.trans h1t.le⟩
    have hau : a ∈ H.betaSet := (h.chord.piece.mem_upper a (outerClosed_notMem H ha)).1
      (he ▸ CurvePair.IsPolygonDisc.mem_union_of_mem_circles (hmid _ ⟨u, hu, rfl⟩))
    rw [h1 fun hs => symm_notMem_betaSet H (norm_chart_lt hs)
      (by rw [H.endChart.left_inv hs]; exact hau)]
    exact hau
  obtain ⟨u₀, hu₀, hu₀e⟩ := hpunct
  have hcommon' : ∀ q ∈ x₁.1 ∩ y₁.1, q ∉ p '' closedBall 0 1 := fun q hq hqp =>
    hcommon q hq (hcl q (notMem_source_of_crossing
      ⟨(x₁.2.1 hq.1).1.1, (x₁.2.1 hq.1).2⟩) hqp)
  by_cases hx₀ : a₀ ∈ x₁.1
  · have hy₁ : a₁ ∈ y₁.1 := hxy.1 hx₀
    have hy₀ : a₀ ∉ y₁.1 := hone₀.1 hx₀
    have hx₁ : a₁ ∉ x₁.1 := fun hc => hone₁.1 hc hy₁
    have hbot : x₁.1 \ y₁.1 = {a₀} := Subset.antisymm
      (fun q hq => (hsdiff q (.inl hq)).resolve_right fun he => hx₁ (he ▸ hq.1))
      (singleton_subset_iff.2 ⟨hx₀, hy₀⟩)
    have htop : y₁.1 \ x₁.1 = {a₁} := Subset.antisymm
      (fun q hq => (hsdiff q (.inr hq)).resolve_left fun he => hy₀ (he ▸ hq.1))
      (singleton_subset_iff.2 ⟨hy₁, hx₁⟩)
    refine ⟨a₀, a₁, hbot, htop, hconv, hcommon, fun hindex => ?_⟩
    have hcpconj : ∀ u, conj (circlePoint u) = circlePoint (-u) :=
      CurvePair.IsPolygonDisc.conj_circlePoint
    have hcb : ∀ z ∈ closedBall (0 : ℂ) 1, conj z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
      simpa using hz
    have hball : ∀ S : Set ℂ, (∀ z, conj z ∈ S ↔ z ∈ S) →
        (fun z => p (conj z)) '' S = p '' S := fun S hS => Subset.antisymm
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨conj z, (hS z).2 hz, rfl⟩)
      (by rintro _ ⟨z, hz, rfl⟩; exact ⟨conj z, (hS z).2 hz, by simp⟩)
    have hb' := hball (ball 0 1) fun z => by simp
    refine exists_cell_of_arcs (p := fun z => p (conj z)) (c₀ := -θ 0) (c₁ := -θ 1 + 2 * π)
      (by linarith [(hmem 1).1.2]) (by linarith) h.chord.lt
      (hpc.comp Complex.continuous_conj.continuousOn hcb)
      (fun z hz w hw he => (starRingEnd ℂ).injective (hpi (hcb z hz) (hcb w hw) he))
      (hb'.symm ▸ hpo) (fun a ha => hb'.symm ▸ hdom a ha) ?_ ?_ ?_ ?_
      (fun q hq => hconv q (by rw [hbot, htop] at hq; exact hq))
      (fun q hq => hball (closedBall 0 1) (fun z => by simp) ▸ hcommon' q hq) h.base ?_
      (hb'.symm ▸ hsec) hindex
    · rw [hbot, hcpconj, neg_neg, hp₀']
    · rw [htop, hcpconj, neg_add, neg_neg, ← circlePoint_add_two_pi (θ 1 + -(2 * π)),
        neg_add_cancel_right, hp₁']
    · intro u hu
      rw [hcpconj, ← circlePoint_add_two_pi (-u)]
      exact hα _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · intro u hu
      rw [hcpconj, ← circlePoint_add_two_pi (-u)]
      exact hβ _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · refine ⟨-u₀ + 2 * π, ⟨by linarith [hu₀.2, hs0], by linarith [hu₀.1]⟩, ?_⟩
      rw [circlePoint_add_two_pi, hcpconj, neg_neg, hu₀e]
  · have hy₀ : a₀ ∈ y₁.1 := by tauto
    have hx₁ : a₁ ∈ x₁.1 := hyx.1 hy₀
    have hy₁ : a₁ ∉ y₁.1 := hone₁.1 hx₁
    have hbot : x₁.1 \ y₁.1 = {a₁} := Subset.antisymm
      (fun q hq => (hsdiff q (.inl hq)).resolve_left fun he => hx₀ (he ▸ hq.1))
      (singleton_subset_iff.2 ⟨hx₁, hy₁⟩)
    have htop : y₁.1 \ x₁.1 = {a₀} := Subset.antisymm
      (fun q hq => (hsdiff q (.inr hq)).resolve_right fun he => hy₁ (he ▸ hq.1))
      (singleton_subset_iff.2 ⟨hy₀, hx₀⟩)
    refine ⟨a₁, a₀, hbot, htop, fun q hq => hconv q (by rwa [pair_comm] at hq), hcommon,
      fun hindex => ?_⟩
    refine exists_cell_of_arcs (p := p) (c₀ := θ 1) (c₁ := θ 0 + 2 * π)
      (by linarith [(hmem 1).1.2]) (by linarith) h.chord.lt hpc hpi hpo hdom ?_ ?_ hα ?_
      (fun q hq => hconv q (by rw [hbot, htop] at hq; rwa [union_comm] at hq)) hcommon' h.base
      ⟨u₀, ⟨h1t.trans hu₀.1, by linarith [hu₀.2]⟩, hu₀e⟩ hsec hindex
    · rw [hbot, hp₁']
    · rw [htop, circlePoint_add_two_pi, hp₀']
    · intro u hu
      rw [← sub_add_cancel u (2 * π), circlePoint_add_two_pi]
      exact hβ _ ⟨by linarith [hu.1], by linarith [hu.2]⟩

end PiecePolygon

end FloerTheory.BorderedPairing
