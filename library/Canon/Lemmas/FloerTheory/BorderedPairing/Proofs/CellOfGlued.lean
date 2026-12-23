/-
An empty polygon of a glued diagram gives cells of the two pieces.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.EulerMeasure
import Canon.Lemmas.FloerTheory.BorderedPairing.CellOfGlued.Missing
import Canon.Lemmas.FloerTheory.BorderedPairing.GluedEuler
import Canon.Lemmas.FloerTheory.BorderedPairing.Split
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.CountAtProduct

/-!
# Cells of the pieces of a glued polygon

In a nice glued diagram an empty bigon or square of index one either lies in one piece, where it
is a cell without chords, or reads the profile of one chord in the sectors, and then it is cut at
the neck into two cells with one chord each, the chord read backwards in the second piece.

## Main results

* `FloerTheory.BorderedPairing.nonempty_cell_left`, `nonempty_cell_right`: away from the neck.
* `FloerTheory.BorderedPairing.nonempty_cells_of_chord`: cut at the neck.
-/

open scoped Manifold Topology Real
open Set Filter Metric HeegaardFloer SymmetricProductSpace Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing FloerAnalysis.Cells

noncomputable section

namespace FloerTheory.BorderedPairing

section

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A point measure outside the closure of the value one is zero. -/
theorem pointMeasureAt_eq_zero_of_notMem {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {d : ℕ} {P : CurvePair S d} {f : S → ℤ} {e : ℂ → S}
    (hd : P.IsPolygonDisc f e) {p : P.Crossing} (hp : (p : S) ∉ P.polygonSet f) :
    pointMeasureAt (P.circles false) (P.circles true) f p = 0 := by
  have hzero : ∀ j, P.dartValue f (p, j) = 0 := fun j =>
    (hd.zero_or_one _ (P.cornerPoint_mem_off _)).resolve_right fun h1 => hp (by
      have hcl := P.axis_mem_closure_quarter p j j (Or.inl rfl) le_rfl one_pos
      rw [Complex.ofReal_zero, zero_mul, (P.frame p).symm_zero] at hcl
      exact closure_mono (fun r hr => (⟨P.quarter_subset_off _ hr,
        (P.eq_dartValue_of_mem_quarter hd.const hr).trans h1⟩ : r ∈ P.off ∧ f r = 1)) hcl)
  rw [CurvePair.pointMeasureAt_eq hd.const]
  simp only [CurvePair.dartValue] at hzero
  simp [CurvePair.dartValue, hzero]

/-- With one point of measure one quarter at each end and measure zero at the common points, the
index without chords is the Euler measure and one half. -/
theorem embeddedIndex_nil_of_corners {x y : H.Generator} {n : H.Surface → ℤ} {a b : H.Surface}
    (hx : x.1 \ y.1 = {a}) (hy : y.1 \ x.1 = {b})
    (hq : ∀ q ∈ ({a, b} : Set H.Surface), pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n q = 1 / 4)
    (h0 : ∀ q ∈ x.1 ∩ y.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) n q = 0) :
    H.embeddedIndex x y n [] = H.eulerMeasure n + 1 / 2 := by
  classical
  have key : ∀ (z w : H.Generator) (c : H.Surface), z.1 \ w.1 = {c} →
      (∀ q ∈ z.1 ∩ w.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) n q = 0) →
      pointMeasureAt (fun _ : Fin 1 => H.alphaSet) (fun _ : Fin 1 => H.betaSet) n c = 1 / 4 →
      (∑ᶠ q ∈ z.1, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) n q) = 1 / 4 := by
    intro z w c hzc hz0 hc
    have hfin : z.1.Finite := (BorderedFloer.finite_crossings (H := H)).subset fun q hq =>
      ⟨(z.2.1 hq).1.1, (z.2.1 hq).2⟩
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_eq_single c]
    · exact hc
    · intro q hq hne
      rw [Set.Finite.mem_toFinset] at hq
      refine hz0 q ⟨hq, by_contra fun hw => hne ?_⟩
      exact mem_singleton_iff.1 (hzc.subset ⟨hq, hw⟩)
    · intro hne
      exact absurd (hfin.mem_toFinset.2 (hzc.symm ▸ mem_singleton c : c ∈ z.1 \ w.1).1) hne
  rw [embeddedIndex_nil, key x y a hx h0 (hq a (.inl rfl)),
    key y x b hy (fun q hq' => h0 q hq'.symm) (hq b (.inr rfl))]
  ring

/-- A domain of a piece is not negative if the function takes the values zero and one. -/
theorem pieceDomain_nonneg {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    {d : ℕ} {P : CurvePair Y d} {f : Y → ℤ} {ι : OpenPartialHomeomorph H.Surface Y}
    (hι : IsPieceOf H ι (P.union false) (P.union true))
    (h01 : ∀ q ∈ P.off, f q = 0 ∨ f q = 1) {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    0 ≤ pieceDomain H ι f a := by
  rw [pieceDomain_apply ha]
  have hoff : ι (radialPush H a) ∈ P.off := by
    have := restrict_notMem H ι hι.mem_lower hι.mem_upper ha
    exact (CurvePair.mem_off_iff (P := P)).2 fun b hb => this (by
      cases b
      exacts [.inl hb, .inr hb])
  rcases h01 _ hoff with h | h <;> omega

end

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W) (hd : 0 < H₁.genus + H₂.genus)

/-- The first diagram is a piece for the curves of the glued diagram. -/
theorem isPieceOf_left_glued : IsPieceOf H₁ (left H₁ H₂)
    ((cellPair (gluedDiagram H₁ H₂ hd)).union false)
    ((cellPair (gluedDiagram H₁ H₂ hd)).union true) := by
  have h1 : (cellPair (gluedDiagram H₁ H₂ hd)).union false = circleSet (lowerCircle H₁ H₂) :=
    circleSet_lower_eq H₁ H₂ hd
  have h2 : (cellPair (gluedDiagram H₁ H₂ hd)).union true = circleSet (upperCircle H₁ H₂) :=
    circleSet_upper_eq H₁ H₂ hd
  rw [h1, h2]
  exact isPieceOf_left H₁ H₂

/-- So is the second. -/
theorem isPieceOf_right_glued : IsPieceOf H₂ (right H₁ H₂)
    ((cellPair (gluedDiagram H₁ H₂ hd)).union false)
    ((cellPair (gluedDiagram H₁ H₂ hd)).union true) := by
  have h1 : (cellPair (gluedDiagram H₁ H₂ hd)).union false = circleSet (lowerCircle H₁ H₂) :=
    circleSet_lower_eq H₁ H₂ hd
  have h2 : (cellPair (gluedDiagram H₁ H₂ hd)).union true = circleSet (upperCircle H₁ H₂) :=
    circleSet_upper_eq H₁ H₂ hd
  rw [h1, h2]
  exact isPieceOf_right H₁ H₂

variable {H₁ H₂ hd}

/-- The points of a generator of the glued diagram in the two pieces. -/
theorem mem_points_glued_iff {z : (gluedDiagram H₁ H₂ hd).Generator} {x₁ : H₁.Generator}
    {x₂ : H₂.Generator} (hz : ∀ t, SymmetricProductSpace.mk t = z.1 →
      range t = left H₁ H₂ '' x₁.1 ∪ right H₁ H₂ '' x₂.1) :
    (∀ q ∈ H₁.alphaSet ∩ H₁.betaSet, (left H₁ H₂ q ∈ points z.1 ↔ q ∈ x₁.1)) ∧
      ∀ q ∈ H₂.alphaSet ∩ H₂.betaSet, (right H₁ H₂ q ∈ points z.1 ↔ q ∈ x₂.1) := by
  obtain ⟨t, ht, -, -⟩ := CurvePair.exists_lift_of_mem_torus
    (P := cellPair (gluedDiagram H₁ H₂ hd)) false z.2.1
  have hmem : ∀ q, q ∈ points z.1 ↔ q ∈ left H₁ H₂ '' x₁.1 ∪ right H₁ H₂ '' x₂.1 := fun q => by
    rw [← hz t ht, ← ht]
    exact mem_points_mk
  obtain ⟨e1, e2⟩ := preimage_left_union H₁ H₂ (generator_subset H₁ x₁) (generator_subset H₂ x₂)
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · refine (hmem _).trans ⟨fun h => ?_, fun h => .inl (mem_image_of_mem _ h)⟩
    rw [← e1]
    exact ⟨⟨⟨hq.1, fun hp => notMem_source_of_crossing hq
      (mem_singleton_iff.1 hp ▸ H₁.endChart_spec.1)⟩, hq.2⟩, h⟩
  · refine (hmem _).trans ⟨fun h => ?_, fun h => .inr (mem_image_of_mem _ h)⟩
    rw [← e2]
    exact ⟨⟨⟨hq.1, fun hp => notMem_source_of_crossing hq
      (mem_singleton_iff.1 hp ▸ H₂.endChart_spec.1)⟩, hq.2⟩, h⟩

variable {f : GluedSurface H₁ H₂ → ℤ} {n : ℕ} {z w : (gluedDiagram H₁ H₂ hd).Generator}

/-- The facts about an empty polygon of the glued diagram that are used below. -/
theorem polygon_facts
    (hpoly : IsEmptyPolygon (range ∘ (gluedDiagram H₁ H₂ hd).lower)
      (range ∘ (gluedDiagram H₁ H₂ hd).upper) (gluedDiagram H₁ H₂ hd).w n z.1 w.1 f) :
    let P := cellPair (gluedDiagram H₁ H₂ hd)
    f (gluedBasepoint H₁ H₂) = 0 ∧
    (∀ p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂),
      ∀ p' ∈ connectedComponentIn
        (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ p, f p' = f p) ∧
    P.HasDefect z.1 w.1 f ∧
    (∃ (C : NICE.DiscChart (GluedSurface H₁ H₂)) (e : ℂ → GluedSurface H₁ H₂),
      P.IsPolygonDisc f e ∧ NICE.IsParametrisationOf C e ∧
      {p : P.Crossing | P.IsCorner f p}.ncard = 2 * n ∧
      ∀ q, q ∈ points z.1 ∨ q ∈ points w.1 → q ∉ interior (P.polygonSet f)) ∧
    ∀ p : P.Crossing, P.IsCorner f p → pointMeasureAt (range ∘ (gluedDiagram H₁ H₂ hd).lower)
      (range ∘ (gluedDiagram H₁ H₂ hd).upper) f p = 1 / 4 := by
  intro P
  have hE := hpoly.1
  obtain ⟨φ, hφ, hfree⟩ := hpoly.2
  have hconst : P.IsRegionConstant f := CurvePair.isRegionConstant_of_isDomain hφ
  have hoff := offCurves_glued_eq H₁ H₂ hd
  have hw : f (gluedBasepoint H₁ H₂) = 0 :=
    (hfree ⟨0, Nat.one_pos⟩ _).1
      ((hφ _ (range_w_subset_off (gluedDiagram H₁ H₂ hd) ⟨⟨0, Nat.one_pos⟩, rfl⟩) _).2 rfl)
  refine ⟨hw, fun p hp p' hp' => ?_, P.hasDefect_of_isDomain hφ,
    P.exists_polygonDisc_of_isEmptyPolygon hE, fun p hp => ?_⟩
  · refine hconst p ?_ p' ?_
    · show p ∈ offCurves _ _
      exact hoff ▸ hp
    · rw [← hoff] at hp'
      exact hp'
  · obtain ⟨-, h01, -, -, h3, -⟩ := hE
    have := (P.corners_eq hconst h01 h3).1 ▸ mem_image_of_mem Subtype.val hp
    exact this.2

section

variable {x₁ y₁ : H₁.Generator} {x₂ y₂ : H₂.Generator} (h₁ : IsNiceBordered H₁)
  (h₂ : IsNiceBordered H₂) (hn : n = 1 ∨ n = 2)
  (hz : ∀ t, SymmetricProductSpace.mk t = z.1 →
    range t = left H₁ H₂ '' x₁.1 ∪ right H₁ H₂ '' x₂.1)
  (hz' : ∀ t, SymmetricProductSpace.mk t = w.1 →
    range t = left H₁ H₂ '' y₁.1 ∪ right H₁ H₂ '' y₂.1)
  (hpoly : IsEmptyPolygon (range ∘ (gluedDiagram H₁ H₂ hd).lower)
    (range ∘ (gluedDiagram H₁ H₂ hd).upper) (gluedDiagram H₁ H₂ hd).w n z.1 w.1 f)
  (hindex : eulerMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
      (range ∘ (gluedDiagram H₁ H₂ hd).upper) f +
    FloerAnalysis.pointMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
      (range ∘ (gluedDiagram H₁ H₂ hd).upper) f z.1 +
    FloerAnalysis.pointMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
      (range ∘ (gluedDiagram H₁ H₂ hd).upper) f w.1 = 1)
include h₁ h₂ hn hz hz' hpoly hindex

omit h₁ h₂ hz hz' hindex in
/-- A polygon without coefficients outside a piece and in its sectors is a cell of that piece. -/
theorem nonempty_cell_of_missing {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
    {ι : OpenPartialHomeomorph H.Surface (GluedSurface H₁ H₂)} {x y : H.Generator}
    (hι : IsPieceOf H ι ((cellPair (gluedDiagram H₁ H₂ hd)).union false)
      ((cellPair (gluedDiagram H₁ H₂ hd)).union true))
    (hm : ∀ q ∈ H.alphaSet ∩ H.betaSet, pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
      (fun _ : Fin 1 => H.betaSet) (pieceDomain H ι f) q =
        pointMeasureAt (range ∘ (gluedDiagram H₁ H₂ hd).lower)
          (range ∘ (gluedDiagram H₁ H₂ hd).upper) f (ι q))
    (hsupp : ∀ q ∈ (cellPair (gluedDiagram H₁ H₂ hd)).off, f q ≠ 0 →
      ∃ a ∉ H.endChart.symm '' ball 0 (1 / 2), ι a = q)
    (hprof : ∀ j, pieceDomain H ι f (H.sectorPoint j) = 0)
    (hbase : ∀ a ∈ H.baseRay, pieceDomain H ι f a = 0)
    (hxi : ∀ q ∈ H.alphaSet ∩ H.betaSet, (ι q ∈ points z.1 ↔ q ∈ x.1))
    (hyi : ∀ q ∈ H.alphaSet ∩ H.betaSet, (ι q ∈ points w.1 ↔ q ∈ y.1))
    (hI : H.embeddedIndex x y (pieceDomain H ι f) [] = 1) :
    Nonempty (BorderedNice.Cell H x y [] (pieceDomain H ι f)) := by
  set P := cellPair (gluedDiagram H₁ H₂ hd)
  obtain ⟨-, -, hdef, ⟨C, e, he, hp, hcard, hempty⟩, hquarter⟩ := polygon_facts hpoly
  have : Nonempty (GluedSurface H₁ H₂) := ⟨gluedBasepoint H₁ H₂⟩
  have hC : P.IsPolygonDisc f C.param :=
    { he with
      continuousOn := C.continuous_param.continuousOn
      injOn := C.injOn
      image_closedBall := hp.image_closedBall.trans he.image_closedBall
      image_sphere := hp.image_sphere.trans he.image_sphere }
  have hquarter' : ∀ q ∈ H.alphaSet ∩ H.betaSet, ∀ p : P.Crossing, P.IsCorner f p →
      p.1 = ι q → pointMeasureAt (fun _ : Fin 1 => H.alphaSet)
        (fun _ : Fin 1 => H.betaSet) (pieceDomain H ι f) q = 1 / 4 := fun q hq p hp' hpe => by
    rw [hm q hq, ← hpe]
    exact hquarter p hp'
  have hM : MissingPolygon H
      (id ι : OpenPartialHomeomorph H.Surface (gluedDiagram H₁ H₂ hd).Surface)
      P f C.param z.1 w.1 x y :=
    ⟨hι, hC, z.2, w.2, hdef, hsupp, hprof, hxi, hyi, hbase⟩
  rcases hn with rfl | rfl
  · obtain ⟨M, hMC⟩ := he.exists_bigonModel hp z.2 w.2 hdef hempty hcard
    subst hMC
    refine hM.exists_cell (s := 1) (.inl rfl)
      (θ := fun i => if i = 0 then M.φ₀ else if i = 1 then M.φ₁ else M.φ₀ + 2 * π)
      (R := M.rest) ?_ rfl ?_ ?_ ?_ ?_ ?_ hquarter' hI
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [M.lt, M.lt']
    · exact fun q hq => hC.image_closedBall ▸ M.rest_notMem q hq
    · intro q
      rw [M.points_eq, Multiset.mem_cons]
      simp
    · intro q
      rw [M.points_eq', Multiset.mem_cons]
      simp
    · intro i hi t ht
      obtain rfl : i = 0 := by omega
      exact mem_iUnion.2 ⟨M.i, M.side _ ⟨t, ht, rfl⟩⟩
    · intro i hi t ht
      obtain rfl : i = 0 := by omega
      exact mem_iUnion.2 ⟨M.j, M.side' _ ⟨t, ht, rfl⟩⟩
  · obtain ⟨M, hMC⟩ := he.exists_squareModel hp z.2 w.2 hdef hempty hcard
    subst hMC
    set K := M.corners
    refine hM.exists_cell (s := 2) (.inr rfl)
      (θ := fun i => if i = 0 then K.θ₀ else if i = 1 then K.θ₁ else if i = 2 then K.θ₂
        else if i = 3 then K.θ₃ else K.θ₀ + 2 * π)
      (R := M.rest) ?_ rfl ?_ ?_ ?_ ?_ ?_ hquarter' hI
    · intro i hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp [K.h01, K.h12, K.h23, K.h30]
    · exact fun q hq => hC.image_closedBall ▸ M.rest_notMem q hq
    · intro q
      rw [M.points_eq, Multiset.mem_cons, Multiset.mem_cons, ← or_assoc]
      refine or_congr_left ⟨fun h => h.elim (fun h => ⟨0, by omega, by simpa using h⟩)
        fun h => ⟨1, by omega, by simpa using h⟩, ?_⟩
      rintro ⟨i, hi, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [K]
    · intro q
      rw [M.points_eq', Multiset.mem_cons, Multiset.mem_cons, ← or_assoc]
      refine or_congr_left ⟨fun h => h.elim (fun h => ⟨0, by omega, by simpa using h⟩)
        fun h => ⟨1, by omega, by simpa using h⟩, ?_⟩
      rintro ⟨i, hi, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [K]
    · intro i hi t ht
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact mem_iUnion.2 ⟨M.i, M.side₀ _ ⟨t, ht, rfl⟩⟩
      · exact mem_iUnion.2 ⟨M.j, M.side₂ _ ⟨t, ht, rfl⟩⟩
    · intro i hi t ht
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact mem_iUnion.2 ⟨M.k, M.side₁ _ ⟨t, ht, rfl⟩⟩
      · exact mem_iUnion.2 ⟨M.l, M.side₃ _ ⟨t, ht, rfl⟩⟩

/-- **A polygon in the first piece** is a cell of it. -/
theorem nonempty_cell_left (h0 : pieceDomain H₂ (right H₁ H₂) f = 0) :
    Nonempty (BorderedNice.Cell H₁ x₁ y₁ [] (pieceDomain H₁ (left H₁ H₂) f)) := by
  obtain ⟨hw, hf, -, -, -⟩ := polygon_facts hpoly
  have hprof : ∀ j, pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint j) = 0 := fun j => by
    rw [← pieceDomain_sectorPoint_rev H₁ H₂ hf j, h0]
    rfl
  refine nonempty_cell_of_missing hn hpoly (isPieceOf_left_glued H₁ H₂ hd)
    (fun q hq => (pointMeasureAt_left H₁ H₂ hd hf hq).symm) (fun p hp hne => ?_) hprof
    (pieceDomain_baseRay H₁ H₂ hf hw).1 (mem_points_glued_iff hz).1 (mem_points_glued_iff hz').1 ?_
  · have hp' : p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂) :=
      (offCurves_glued_eq H₁ H₂ hd ▸ hp :
        p ∈ (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ)
    rcases exists_piece_or_neck H₁ H₂ hp' with
      ⟨a, ha, -, he⟩ | ⟨b, hb, hb', rfl⟩ | ⟨r, hr, θ, -, j, hj, rfl⟩
    · exact ⟨a, ha, he⟩
    · refine absurd ?_ hne
      rw [← pieceDomain_of_notMem (f := f) hb' hb, h0]
      rfl
    · refine absurd ?_ hne
      rw [apply_neck H₁ H₂ hf ⟨by linarith [hr.1], by linarith [hr.2]⟩ hj, hprof]
  · have := index_glued H₁ H₂ hd hf hw h₁ h₂ z w hz hz'
    rw [hindex, h0] at this
    exact (this.trans ((congrArg (_ + ·) (embeddedIndex_zero x₂ y₂)).trans (add_zero _))).symm

/-- **A polygon in the second piece** is a cell of it. -/
theorem nonempty_cell_right (h0 : pieceDomain H₁ (left H₁ H₂) f = 0) :
    Nonempty (BorderedNice.Cell H₂ x₂ y₂ [] (pieceDomain H₂ (right H₁ H₂) f)) := by
  obtain ⟨hw, hf, -, -, -⟩ := polygon_facts hpoly
  have hprof : ∀ j, pieceDomain H₂ (right H₁ H₂) f (H₂.sectorPoint j) = 0 := fun j => by
    rw [← Fin.rev_rev j, pieceDomain_sectorPoint_rev H₁ H₂ hf, h0]
    rfl
  refine nonempty_cell_of_missing hn hpoly (isPieceOf_right_glued H₁ H₂ hd)
    (fun q hq => (pointMeasureAt_right H₁ H₂ hd hf hq).symm) (fun p hp hne => ?_) hprof
    (pieceDomain_baseRay H₁ H₂ hf hw).2 (mem_points_glued_iff hz).2 (mem_points_glued_iff hz').2 ?_
  · have hp' : p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂) :=
      (offCurves_glued_eq H₁ H₂ hd ▸ hp :
        p ∈ (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ)
    rcases exists_piece_or_neck H₁ H₂ hp' with
      ⟨a, ha, ha', rfl⟩ | ⟨b, hb, -, he⟩ | ⟨r, hr, θ, -, j, hj, rfl⟩
    · refine absurd ?_ hne
      rw [← pieceDomain_of_notMem (f := f) ha' ha, h0]
      rfl
    · exact ⟨b, hb, he⟩
    · refine absurd ?_ hne
      rw [apply_neck H₁ H₂ hf ⟨by linarith [hr.1], by linarith [hr.2]⟩ hj, h0]
      rfl
  · have := index_glued H₁ H₂ hd hf hw h₁ h₂ z w hz hz'
    rw [hindex, h0] at this
    exact (this.trans ((congrArg (· + _) (embeddedIndex_zero x₁ y₁)).trans (zero_add _))).symm

/-- **A polygon across the neck is cut into two cells**, one of each piece, the chord read
backwards in the second. -/
theorem nonempty_cells_of_chord {c : Fin (4 * k) × Fin (4 * k)} (hc : c.1 < c.2)
    (hsec : ∀ j, pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint j) = sectorProfile [{c}] j) :
    Nonempty (BorderedNice.Cell H₁ x₁ y₁ [{c}] (pieceDomain H₁ (left H₁ H₂) f)) ∧
      Nonempty (BorderedNice.Cell H₂ x₂ y₂ [{(c.2.rev, c.1.rev)}]
        (pieceDomain H₂ (right H₁ H₂) f)) := by
  set P := cellPair (gluedDiagram H₁ H₂ hd)
  obtain ⟨hw, hf, hdef, ⟨C, e, he, -, hcard, hempty⟩, hquarter⟩ := polygon_facts hpoly
  have hc' : c.2.rev < c.1.rev := Fin.rev_lt_rev.2 hc
  have hsec' : ∀ j, pieceDomain H₂ (right H₁ H₂) f (H₂.sectorPoint j) =
      sectorProfile [{(c.2.rev, c.1.rev)}] j := fun j => by
    rw [← Fin.rev_rev j, pieceDomain_sectorPoint_rev H₁ H₂ hf, hsec, sectorProfile_rev]
  obtain ⟨hb₁, hb₂⟩ := pieceDomain_baseRay H₁ H₂ hf hw
  have P₁ : PiecePolygon H₁
      (id (left H₁ H₂) :
        OpenPartialHomeomorph H₁.Surface (gluedDiagram H₁ H₂ hd).Surface)
      P f c e z.1 w.1 x₁ y₁ :=
    ⟨⟨isPieceOf_left_glued H₁ H₂ hd, he.const, hc, hsec⟩, he, z.2, w.2, hdef, hempty,
      (mem_points_glued_iff hz).1, (mem_points_glued_iff hz').1, hb₁⟩
  have P₂ : PiecePolygon H₂
      (id (right H₁ H₂) :
        OpenPartialHomeomorph H₂.Surface (gluedDiagram H₁ H₂ hd).Surface)
      P f (c.2.rev, c.1.rev) e z.1 w.1 x₂ y₂ :=
    ⟨⟨isPieceOf_right_glued H₁ H₂ hd, he.const, hc', hsec'⟩, he, z.2, w.2, hdef, hempty,
      (mem_points_glued_iff hz).2, (mem_points_glued_iff hz').2, hb₂⟩
  have hne : ∀ q₁ ∈ H₁.alphaSet ∩ H₁.betaSet, ∀ q₂ ∈ H₂.alphaSet ∩ H₂.betaSet,
      left H₁ H₂ q₁ ≠ right H₁ H₂ q₂ := fun q₁ hq₁ q₂ hq₂ =>
    left_ne_right H₁ H₂ (notMem_source_of_crossing hq₁) (P₂.crossing_spec hq₂).1
  have hN : 2 * n ≤ 4 := by omega
  obtain ⟨q₁, hq₁, r₁, hr₁, he₁⟩ := P₁.exists_corner
  obtain ⟨q₂, hq₂, r₂, hr₂, he₂⟩ := P₂.exists_corner
  obtain ⟨a₁, b₁, hx₁, hy₁, hm₁, hc₁, hcell₁⟩ := P₁.exists_cell hN hcard
    ⟨r₂, hr₂, fun q hq => he₂ ▸ hne q hq q₂ hq₂⟩ fun q hq p hp hpe => by
      refine (pointMeasureAt_left H₁ H₂ hd hf hq).symm.trans ?_
      exact (congrArg _ hpe).symm.trans (hquarter p hp)
  obtain ⟨a₂, b₂, hx₂, hy₂, hm₂, hc₂, hcell₂⟩ := P₂.exists_cell hN hcard
    ⟨r₁, hr₁, fun q hq => he₁ ▸ (hne q₁ hq₁ q hq).symm⟩ fun q hq p hp hpe => by
      refine (pointMeasureAt_right H₁ H₂ hd hf hq).symm.trans ?_
      exact (congrArg _ hpe).symm.trans (hquarter p hp)
  have hI₁ : H₁.embeddedIndex x₁ y₁ (pieceDomain H₁ (left H₁ H₂) f) [] =
      H₁.eulerMeasure (pieceDomain H₁ (left H₁ H₂) f) + 1 / 2 :=
    embeddedIndex_nil_of_corners hx₁ hy₁ hm₁ fun q hq => by
    have hqc : q ∈ H₁.alphaSet ∩ H₁.betaSet := mem_curves_of_mem hq.1
    refine (pointMeasureAt_left H₁ H₂ hd hf hqc).symm.trans ?_
    exact pointMeasureAt_eq_zero_of_notMem he (p := ⟨_, (P₁.crossing_spec hqc).2.2⟩) (hc₁ q hq)
  have hI₂ : H₂.embeddedIndex x₂ y₂ (pieceDomain H₂ (right H₁ H₂) f) [] =
      H₂.eulerMeasure (pieceDomain H₂ (right H₁ H₂) f) + 1 / 2 :=
    embeddedIndex_nil_of_corners hx₂ hy₂ hm₂ fun q hq => by
    have hqc : q ∈ H₂.alphaSet ∩ H₂.betaSet := mem_curves_of_mem hq.1
    refine (pointMeasureAt_right H₁ H₂ hd hf hqc).symm.trans ?_
    exact pointMeasureAt_eq_zero_of_notMem he (p := ⟨_, (P₂.crossing_spec hqc).2.2⟩) (hc₂ q hq)
  obtain ⟨N₁, hN₁⟩ := BorderedNice.exists_two_mul_eulerMeasure 
    (n := pieceDomain H₁ (left H₁ H₂) f) h₁
    (P₁.chord.piece.pieceDomain_eq_on_regions he.const)
    (fun a ha => pieceDomain_nonneg P₁.chord.piece he.zero_or_one ha) hb₁
  obtain ⟨N₂, hN₂⟩ := BorderedNice.exists_two_mul_eulerMeasure 
    (n := pieceDomain H₂ (right H₁ H₂) f) h₂
    (P₂.chord.piece.pieceDomain_eq_on_regions he.const)
    (fun a ha => pieceDomain_nonneg P₂.chord.piece he.zero_or_one ha) hb₂
  have htotal := index_glued H₁ H₂ hd hf hw h₁ h₂ z w hz hz'
  rw [hindex, hI₁, hI₂] at htotal
  have h₁0 : (0 : ℚ) ≤ N₁ := Nat.cast_nonneg _
  have h₂0 : (0 : ℚ) ≤ N₂ := Nat.cast_nonneg _
  refine ⟨hcell₁ ?_, hcell₂ ?_⟩
  · show H₁.embeddedIndex x₁ y₁ (pieceDomain H₁ (left H₁ H₂) f) [{c}] = 1
    rw [embeddedIndex_singleton x₁ y₁ _ hc, hI₁]
    linarith
  · show H₂.embeddedIndex x₂ y₂ (pieceDomain H₂ (right H₁ H₂) f) [{(c.2.rev, c.1.rev)}] = 1
    rw [embeddedIndex_singleton x₂ y₂ _ hc', hI₂]
    linarith

end

end FloerTheory.BorderedPairing
