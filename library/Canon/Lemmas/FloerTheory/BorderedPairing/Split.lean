/-
A domain of index one of a glued nice diagram in its two pieces.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.GluedEuler
import Canon.Lemmas.FloerTheory.BorderedPairing.NeckRays
import Canon.Lemmas.FloerAnalysis.HS.DomainCorners

/-!
# Splitting at the neck

A domain of index one with coefficients zero and one, away from the basepoint, of the diagram glued
from two nice bordered diagrams is either a rigid domain without chords in one piece, with nothing
in the other, or two rigid domains with one chord and its reverse (Lipshitz, Ozsváth and Thurston,
pairing through nice diagrams).

## Main results

* `FloerTheory.BorderedPairing.eulerMeasure_zero`: the zero domain.
* `FloerTheory.BorderedPairing.exists_split`: the splitting.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedPairing

section

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The zero domain has Euler measure zero. -/
theorem eulerMeasure_zero : H.eulerMeasure (fun _ => 0) = 0 := by
  rw [BorderedNice.eulerMeasure_eq_sum fun _ _ _ _ => rfl]
  exact Finset.sum_eq_zero fun R _ => by simp [regionValue]

/-- The zero domain has index zero without chords. -/
theorem embeddedIndex_zero (x y : H.Generator) : H.embeddedIndex x y (fun _ => 0) [] = 0 := by
  rw [embeddedIndex_nil, eulerMeasure_zero, finsum_mem_of_eqOn_zero, finsum_mem_of_eqOn_zero]
  · norm_num
  all_goals exact fun p _ => by simp [pointMeasureAt]

end

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W) (hd : 0 < H₁.genus + H₂.genus)

/-- The point of a crossing that makes a dart has the sum of its four values. -/
theorem vertexSum_eq_of_fst_eq {f : GluedSurface H₁ H₂ → ℤ}
    {g g' : (gluedPair H₁ H₂ hd).Dart} (h : g.1 = g'.1) :
    DartMap.vertexSum (gluedPair H₁ H₂ hd).dartMap ((gluedPair H₁ H₂ hd).dartValue f) g =
      DartMap.vertexSum (gluedPair H₁ H₂ hd).dartMap ((gluedPair H₁ H₂ hd).dartValue f) g' := by
  obtain ⟨p, i⟩ := g
  obtain ⟨p', j⟩ := g'
  obtain rfl : p = p' := h
  simp only [DartMap.vertexSum, Cells.CurvePair.dartMap_rot]
  rcases Manifold3.quarter_cases i with rfl | rfl | rfl | rfl <;>
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
    simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
      show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl] <;> ring

variable {z w : (gluedDiagram H₁ H₂ hd).Generator} {x₁ y₁ : H₁.Generator} {x₂ y₂ : H₂.Generator}
  (hz : ∀ t, SymmetricProductSpace.mk t = z.1 →
    range t = left H₁ H₂ '' x₁.1 ∪ right H₁ H₂ '' x₂.1)
  (hw : ∀ t, SymmetricProductSpace.mk t = w.1 →
    range t = left H₁ H₂ '' y₁.1 ∪ right H₁ H₂ '' y₂.1)
include hz hw

section

variable {a b : H₁.Surface} {a' b' : H₂.Surface} (hA : x₁.1 \ y₁.1 = {a})
  (hB : y₁.1 \ x₁.1 = {b}) (hA' : x₂.1 \ y₂.1 = {a'}) (hB' : y₂.1 \ x₂.1 = {b'})
include hA hA'

/-- The corners of the first kind. -/
theorem eq_of_mem_points_notMem {v : (gluedDiagram H₁ H₂ hd).Surface}
    (h : v ∈ SymmetricProductSpace.points z.1) (h' : v ∉ SymmetricProductSpace.points w.1) :
    v = left H₁ H₂ a ∨ v = right H₁ H₂ a' := by
  rcases (mem_points_iff H₁ H₂ hd z hz v).1 h with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have : x ∈ x₁.1 \ y₁.1 :=
      ⟨hx, fun hy => h' ((left_mem_points_iff H₁ H₂ hd w hw (mem_curves_of_mem hx)).2 hy)⟩
    rw [hA] at this
    exact .inl (this ▸ rfl)
  · have : x ∈ x₂.1 \ y₂.1 :=
      ⟨hx, fun hy => h' ((right_mem_points_iff H₁ H₂ hd w hw (mem_curves_of_mem hx)).2 hy)⟩
    rw [hA'] at this
    exact .inr (this ▸ rfl)

include hB hB'

/-- The corners. -/
theorem corners_cases {v : (gluedDiagram H₁ H₂ hd).Surface}
    (h : ¬ (v ∈ SymmetricProductSpace.points z.1 ↔ v ∈ SymmetricProductSpace.points w.1)) :
    v = left H₁ H₂ a ∨ v = left H₁ H₂ b ∨ v = right H₁ H₂ a' ∨ v = right H₁ H₂ b' := by
  by_cases hv : v ∈ SymmetricProductSpace.points z.1
  · rcases eq_of_mem_points_notMem H₁ H₂ hd hz hw hA hA' hv fun hv' => h (iff_of_true hv hv') with
      e | e
    exacts [.inl e, .inr (.inr (.inl e))]
  · rcases eq_of_mem_points_notMem H₁ H₂ hd hw hz hB hB' (by tauto) hv with e | e
    exacts [.inr (.inl e), .inr (.inr (.inr e))]

/-- **The lower circles through the corners run into the other piece.** -/
theorem exists_crossed_circles {f : GluedSurface H₁ H₂ → ℤ}
    [Fintype (gluedPair H₁ H₂ hd).Dart] {Ws : Set (gluedDiagram H₁ H₂ hd).Surface}
    (hN : (gluedPair H₁ H₂ hd).dartMap.IsNiceDomain ((gluedPair H₁ H₂ hd).IsMarked Ws)
      ((gluedPair H₁ H₂ hd).vertexSet z.1) ((gluedPair H₁ H₂ hd).vertexSet w.1)
      ((gluedPair H₁ H₂ hd).dartValue f))
    (h4 : DartMap.indexSum (gluedPair H₁ H₂ hd).dartMap ((gluedPair H₁ H₂ hd).vertexSet z.1)
      ((gluedPair H₁ H₂ hd).vertexSet w.1) ((gluedPair H₁ H₂ hd).dartValue f) = 4) :
    ∃ l l', l ≠ l' ∧
      (left H₁ H₂ a ∈ range ((gluedDiagram H₁ H₂ hd).lower l) ∧
        right H₁ H₂ b' ∈ range ((gluedDiagram H₁ H₂ hd).lower l)) ∧
      (left H₁ H₂ b ∈ range ((gluedDiagram H₁ H₂ hd).lower l') ∧
        right H₁ H₂ a' ∈ range ((gluedDiagram H₁ H₂ hd).lower l')) := by
  obtain ⟨ha, han⟩ : a ∈ x₁.1 \ y₁.1 := hA ▸ mem_singleton a
  obtain ⟨hb, hbn⟩ : b ∈ y₁.1 \ x₁.1 := hB ▸ mem_singleton b
  obtain ⟨ha', han'⟩ : a' ∈ x₂.1 \ y₂.1 := hA' ▸ mem_singleton a'
  obtain ⟨hb', hbn'⟩ : b' ∈ y₂.1 \ x₂.1 := hB' ▸ mem_singleton b'
  have hca := mem_curves_of_mem ha
  have hcb := mem_curves_of_mem hb
  have hca' := mem_curves_of_mem ha'
  have hcb' := mem_curves_of_mem hb'
  have haz := (left_mem_points_iff H₁ H₂ hd z hz hca).2 ha
  have haw := mt (left_mem_points_iff H₁ H₂ hd w hw hca).1 han
  have hbw := (left_mem_points_iff H₁ H₂ hd w hw hcb).2 hb
  have hbz := mt (left_mem_points_iff H₁ H₂ hd z hz hcb).1 hbn
  have haz' := (right_mem_points_iff H₁ H₂ hd z hz hca').2 ha'
  have haw' := mt (right_mem_points_iff H₁ H₂ hd w hw hca').1 han'
  have hbw' := (right_mem_points_iff H₁ H₂ hd w hw hcb').2 hb'
  have hout : ∀ {p : H₁.Surface}, p ∈ H₁.alphaSet ∩ H₁.betaSet →
      p ∉ H₁.endChart.symm '' ball 0 (1 / 2) := fun hp =>
    notMem_disc H₁ (notMem_source_of_crossing hp) (ball_subset_ball (by norm_num))
  have hout' : ∀ {p : H₂.Surface}, p ∈ H₂.alphaSet ∩ H₂.betaSet →
      p ∉ H₂.endChart.symm '' ball 0 (1 / 2) := fun hp =>
    notMem_disc H₂ (notMem_source_of_crossing hp) (ball_subset_ball (by norm_num))
  have huniq : ∀ (u : (gluedDiagram H₁ H₂ hd).Generator) (c : Bool) {i}
      {p q : (gluedDiagram H₁ H₂ hd).Surface}, p ∈ SymmetricProductSpace.points u.1 →
      q ∈ SymmetricProductSpace.points u.1 → p ∈ range ((gluedPair H₁ H₂ hd).curve c i) →
      q ∈ range ((gluedPair H₁ H₂ hd).curve c i) → p = q := fun u c i p q h1 h2 h3 h4 =>
    (existsUnique_mem_circle (P := gluedPair H₁ H₂ hd) u.2 c i).unique ⟨h1, h3⟩ ⟨h2, h4⟩
  -- the point of the second generator on a circle through a corner of the first
  have hpartner : ∀ (c : Bool) {i} {v : (gluedDiagram H₁ H₂ hd).Surface},
      v ∈ SymmetricProductSpace.points z.1 → v ∉ SymmetricProductSpace.points w.1 →
      v ∈ range ((gluedPair H₁ H₂ hd).curve c i) →
      left H₁ H₂ b ∈ range ((gluedPair H₁ H₂ hd).curve c i) ∨
        right H₁ H₂ b' ∈ range ((gluedPair H₁ H₂ hd).curve c i) := fun c i v hvz hvw hv => by
    obtain ⟨p, ⟨hp, hpi⟩, -⟩ := existsUnique_mem_circle (P := gluedPair H₁ H₂ hd) w.2 c i
    rcases eq_of_mem_points_notMem H₁ H₂ hd hw hz hB hB' hp
      (fun h => hvw (huniq z c hvz h hv hpi ▸ hp)) with rfl | rfl
    exacts [.inl hpi, .inr hpi]
  obtain ⟨l, hl⟩ : ∃ l, left H₁ H₂ a ∈ range ((gluedDiagram H₁ H₂ hd).lower l) := by
    have h := ((isPieceOf_left H₁ H₂).mem_crossing hca).1
    rw [← circleSet_lower_eq H₁ H₂ hd] at h
    exact mem_iUnion.1 h
  obtain ⟨l', hl'⟩ : ∃ l, right H₁ H₂ a' ∈ range ((gluedDiagram H₁ H₂ hd).lower l) := by
    have h := ((isPieceOf_right H₁ H₂).mem_crossing hca').1
    rw [← circleSet_lower_eq H₁ H₂ hd] at h
    exact mem_iUnion.1 h
  have hne : l ≠ l' := fun e => left_ne_right_of_notMem H₁ H₂ (hout hca) (hout' hca')
    (huniq z false haz haz' hl (e ▸ hl'))
  -- the upper circles stay in their pieces
  obtain ⟨j, hj⟩ := mem_iUnion.1 hca.2
  obtain ⟨j', hj'⟩ := mem_iUnion.1 hca'.2
  obtain ⟨m, hm⟩ := exists_upper_left H₁ H₂ hd j
  obtain ⟨m', hm'⟩ := exists_upper_right H₁ H₂ hd j'
  have hout₁ : ∀ {p : H₁.Surface}, p ∈ range (H₁.beta j) →
      p ∉ H₁.endChart.symm '' ball 0 (1 / 2) := fun hp =>
    notMem_disc H₁ (disjoint_left.1 (H₁.circle_spec.1 j).2 hp) (ball_subset_ball (by norm_num))
  have hout₂ : ∀ {p : H₂.Surface}, p ∈ range (H₂.beta j') →
      p ∉ H₂.endChart.symm '' ball 0 (1 / 2) := fun hp =>
    notMem_disc H₂ (disjoint_left.1 (H₂.circle_spec.1 j').2 hp) (ball_subset_ball (by norm_num))
  have hab : left H₁ H₂ b ∈ range ((gluedPair H₁ H₂ hd).curve true m) := by
    refine (hpartner true haz haw (hm.symm ▸ mem_image_of_mem _ hj)).resolve_right fun h => ?_
    obtain ⟨p, hp, he⟩ := hm ▸ h
    exact left_ne_right_of_notMem H₁ H₂ (hout₁ hp) (hout' hcb') he
  have hab' : right H₁ H₂ b' ∈ range ((gluedPair H₁ H₂ hd).curve true m') := by
    refine (hpartner true haz' haw' (hm'.symm ▸ mem_image_of_mem _ hj')).resolve_left fun h => ?_
    obtain ⟨p, hp, he⟩ := hm' ▸ h
    exact left_ne_right_of_notMem H₁ H₂ (hout hcb) (hout₂ hp) he.symm
  rcases hpartner false haz haw hl with h | h
  · exfalso
    have h' : right H₁ H₂ b' ∈ range ((gluedDiagram H₁ H₂ hd).lower l') :=
      (hpartner false haz' haw' hl').resolve_left fun h' =>
        disjoint_left.1 (((gluedPair H₁ H₂ hd).isCurveFamily false).disjoint hne) h h'
    refine not_shared_circles (P := gluedPair H₁ H₂ hd) hN h4 z.2 w.2 haz hbw haz' hbw' haw hbz
      haw' (left_ne_right_of_notMem H₁ H₂ (hout hca) (hout' hca')) (fun c => ?_) (fun c => ?_)
      fun p hp => corners_cases H₁ H₂ hd hz hw hA hB hA' hB' hp |>.imp_right fun h => ?_
    · cases c
      exacts [⟨l, hl, h⟩, ⟨m, hm.symm ▸ mem_image_of_mem _ hj, hab⟩]
    · cases c
      exacts [⟨l', hl', h'⟩, ⟨m', hm'.symm ▸ mem_image_of_mem _ hj', hab'⟩]
    · exact h
  · refine ⟨l, l', hne, ⟨hl, h⟩, ?_, hl'⟩
    exact (hpartner false haz' haw' hl').resolve_right fun h' =>
      disjoint_left.1 (((gluedPair H₁ H₂ hd).isCurveFamily false).disjoint hne) h h'

open Classical in
/-- **The chord in the neck**: with one convex corner of each kind on either side the sectors
carry the profile of one chord. -/
theorem exists_chord {f : GluedSurface H₁ H₂ → ℤ} [Fintype (gluedPair H₁ H₂ hd).Dart]
    {Ws : Set (gluedDiagram H₁ H₂ hd).Surface} (hrc : (gluedPair H₁ H₂ hd).IsRegionConstant f)
    (hN : (gluedPair H₁ H₂ hd).dartMap.IsNiceDomain ((gluedPair H₁ H₂ hd).IsMarked Ws)
      ((gluedPair H₁ H₂ hd).vertexSet z.1) ((gluedPair H₁ H₂ hd).vertexSet w.1)
      ((gluedPair H₁ H₂ hd).dartValue f))
    (h4 : DartMap.indexSum (gluedPair H₁ H₂ hd).dartMap ((gluedPair H₁ H₂ hd).vertexSet z.1)
      ((gluedPair H₁ H₂ hd).vertexSet w.1) ((gluedPair H₁ H₂ hd).dartValue f) = 4)
    (hma : ∀ g : (gluedPair H₁ H₂ hd).Dart,
      (g.1 : (gluedDiagram H₁ H₂ hd).Surface) = left H₁ H₂ a →
        DartMap.vertexSum (gluedPair H₁ H₂ hd).dartMap ((gluedPair H₁ H₂ hd).dartValue f) g = 1)
    (hmb : ∀ g : (gluedPair H₁ H₂ hd).Dart,
      (g.1 : (gluedDiagram H₁ H₂ hd).Surface) = left H₁ H₂ b →
        DartMap.vertexSum (gluedPair H₁ H₂ hd).dartMap ((gluedPair H₁ H₂ hd).dartValue f) g = 1)
    (hm0 : pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint 0) = 0)
    (hm01 : ∀ j, pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint j) = 0 ∨
      pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint j) = 1) :
    ∃ c : Fin (4 * k) × Fin (4 * k), c.1 < c.2 ∧
      ∀ j, pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint j) = sectorProfile [{c}] j := by
  have hx₁ := fun p hp => left_mem_points_iff H₁ H₂ hd z hz (p := p) hp
  have hy₁ := fun p hp => left_mem_points_iff H₁ H₂ hd w hw (p := p) hp
  have hx₂ := fun p hp => right_mem_points_iff H₁ H₂ hd z hz (p := p) hp
  have hy₂ := fun p hp => right_mem_points_iff H₁ H₂ hd w hw (p := p) hp
  obtain ⟨l, l', hne, ⟨hal, hbl⟩, hbl', hal'⟩ :=
    exists_crossed_circles H₁ H₂ hd hz hw hA hB hA' hB' hN h4
  obtain ⟨ha, han⟩ : a ∈ x₁.1 \ y₁.1 := hA ▸ mem_singleton a
  obtain ⟨hb, hbn⟩ : b ∈ y₁.1 \ x₁.1 := hB ▸ mem_singleton b
  obtain ⟨ha', han'⟩ : a' ∈ x₂.1 \ y₂.1 := hA' ▸ mem_singleton a'
  obtain ⟨hb', hbn'⟩ : b' ∈ y₂.1 \ x₂.1 := hB' ▸ mem_singleton b'
  have hca := mem_curves_of_mem ha
  have hcb := mem_curves_of_mem hb
  have honly : ∀ {i : Fin (gluedDiagram H₁ H₂ hd).d} {p q : (gluedDiagram H₁ H₂ hd).Surface},
      p ∈ SymmetricProductSpace.points z.1 → q ∈ SymmetricProductSpace.points w.1 →
      p ∈ range ((gluedDiagram H₁ H₂ hd).lower i) → q ∈ range ((gluedDiagram H₁ H₂ hd).lower i) →
      ∀ v ∈ range ((gluedDiagram H₁ H₂ hd).lower i),
        ¬ (v ∈ SymmetricProductSpace.points z.1 ↔ v ∈ SymmetricProductSpace.points w.1) →
          v = p ∨ v = q := fun {i p q} hpz hqw hp hq v hv hvc => by
    by_cases h : v ∈ SymmetricProductSpace.points z.1
    · exact .inl ((existsUnique_mem_circle (P := gluedPair H₁ H₂ hd) z.2 false i).unique
        ⟨h, hv⟩ ⟨hpz, hp⟩)
    · exact .inr ((existsUnique_mem_circle (P := gluedPair H₁ H₂ hd) w.2 false i).unique
        ⟨by tauto, hv⟩ ⟨hqw, hq⟩)
  obtain ⟨q₁, q₁', hq₁, hq₁', hjq₁, hjq₁'⟩ := exists_neck_rays H₁ H₂ hd hrc hN hca
    (mem_curves_of_mem hb') hal hbl (fun h => hbn' ((hx₂ _ (mem_curves_of_mem hb')).1
      (h.2 ((hy₂ _ (mem_curves_of_mem hb')).2 hb'))))
    (honly ((hx₁ a hca).2 ha) ((hy₂ _ (mem_curves_of_mem hb')).2 hb') hal hbl) hma
  obtain ⟨q₂, q₂', hq₂, hq₂', hjq₂, hjq₂'⟩ := exists_neck_rays H₁ H₂ hd hrc hN hcb
    (mem_curves_of_mem ha') hbl' hal' (fun h => han' ((hy₂ _ (mem_curves_of_mem ha')).1
      (h.1 ((hx₂ _ (mem_curves_of_mem ha')).2 ha'))))
    (fun v hv hvc => (honly ((hx₂ _ (mem_curves_of_mem ha')).2 ha') ((hy₁ b hcb).2 hb) hal' hbl'
      v hv hvc).symm) hmb
  -- the jumps are along the two curves
  have hsame : ∀ {q q₀ q₀' : Fin (4 * k)},
      W.reverse.matching q = W.reverse.matching q₀ →
      W.reverse.matching q₀' = W.reverse.matching q₀ →
      pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.castSucc) ≠
        pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.succ) →
      pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q₀.castSucc) ≠
        pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q₀.succ) →
      pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q₀'.castSucc) =
        pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q₀'.succ) → q = q₀ :=
    fun {q q₀ q₀'} h h' hj hj₀ hj₀' => by
    rcases W.reverse.eq_or_eq_partner h with e | e
    · exact e
    · rcases W.reverse.eq_or_eq_partner h' with e' | e'
      · exact absurd (e' ▸ hj₀') hj₀
      · exact absurd ((e.trans e'.symm) ▸ hj₀') hj
  have hjumps : ∀ q : Fin (4 * k), pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.castSucc) ≠
      pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.succ) ↔ q = q₁ ∨ q = q₂ := by
    refine fun q => ⟨fun hq => ?_, by rintro (rfl | rfl) <;> assumption⟩
    obtain ⟨i, v, hi, hv, hvz, hvw⟩ := exists_corner_of_neck_jump H₁ H₂ hd hrc hN h4 hq
    rcases eq_of_mem_points_notMem H₁ H₂ hd hz hw hA hA' hvz hvw with rfl | rfl
    · obtain rfl : i = l := by
        by_contra h
        exact disjoint_left.1 (((gluedPair H₁ H₂ hd).isCurveFamily false).disjoint h) hv hal
      exact .inl (hsame (Sum.inr.inj (hi.symm.trans hq₁)) (Sum.inr.inj (hq₁'.symm.trans hq₁)) hq
        hjq₁ hjq₁')
    · obtain rfl : i = l' := by
        by_contra h
        exact disjoint_left.1 (((gluedPair H₁ H₂ hd).isCurveFamily false).disjoint h) hv hal'
      exact .inr (hsame (Sum.inr.inj (hi.symm.trans hq₂)) (Sum.inr.inj (hq₂'.symm.trans hq₂)) hq
        hjq₂ hjq₂')
  have hne' : q₁ ≠ q₂ := fun e => hne ((lowerIndex H₁ H₂).injective
    (hq₁.trans (e ▸ hq₂.symm)))
  -- the chord
  obtain ⟨c, hc, hcJ⟩ : ∃ c : Fin (4 * k) × Fin (4 * k), c.1 < c.2 ∧
      ∀ q, pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.castSucc) ≠
        pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.succ) ↔ q = c.1 ∨ q = c.2 := by
    rcases hne'.lt_or_gt with h | h
    exacts [⟨(q₁, q₂), h, hjumps⟩, ⟨(q₂, q₁), h, fun q => (hjumps q).trans or_comm⟩]
  exact ⟨c, hc,
    eq_sectorProfile_of_jumps (m := fun j => pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint j))
      hm0 hm01 hc hcJ⟩

end

variable (h₁ : IsNiceBordered H₁) (h₂ : IsNiceBordered H₂) {f : GluedSurface H₁ H₂ → ℤ}
  {φ : WhitneyClass (torus (range ∘ (gluedDiagram H₁ H₂ hd).lower))
    (torus (range ∘ (gluedDiagram H₁ H₂ hd).upper)) z.1 w.1}
  (hf : FloerAnalysis.IsDomain (range ∘ (gluedDiagram H₁ H₂ hd).lower)
    (range ∘ (gluedDiagram H₁ H₂ hd).upper) φ f)
  (h01 : ∀ p ∈ offCurves (range ∘ (gluedDiagram H₁ H₂ hd).lower)
    (range ∘ (gluedDiagram H₁ H₂ hd).upper), f p = 0 ∨ f p = 1)
  (hbp : f (gluedBasepoint H₁ H₂) = 0)
  (hμ : FloerAnalysis.eulerMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
      (range ∘ (gluedDiagram H₁ H₂ hd).upper) f +
      FloerAnalysis.pointMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
        (range ∘ (gluedDiagram H₁ H₂ hd).upper) f z.1 +
      FloerAnalysis.pointMeasure (range ∘ (gluedDiagram H₁ H₂ hd).lower)
        (range ∘ (gluedDiagram H₁ H₂ hd).upper) f w.1 = 1)
include h₁ h₂ hf h01 hbp hμ

/-- **Splitting at the neck.** -/
theorem exists_split :
    (x₂ = y₂ ∧ (∀ p, pieceDomain H₂ (right H₁ H₂) f p = 0) ∧
        pieceDomain H₁ (left H₁ H₂) f ∈ rigidDomains H₁ x₁ y₁ []) ∨
      (x₁ = y₁ ∧ (∀ p, pieceDomain H₁ (left H₁ H₂) f p = 0) ∧
        pieceDomain H₂ (right H₁ H₂) f ∈ rigidDomains H₂ x₂ y₂ []) ∨
      ∃ c : Fin (4 * k) × Fin (4 * k), c.1 < c.2 ∧
        pieceDomain H₁ (left H₁ H₂) f ∈ rigidDomains H₁ x₁ y₁ [{c}] ∧
        pieceDomain H₂ (right H₁ H₂) f ∈ rigidDomains H₂ x₂ y₂ [{(c.2.rev, c.1.rev)}] := by
  classical
  -- the domain on the regions and on the darts
  have hrc : (gluedPair H₁ H₂ hd).IsRegionConstant f :=
    Cells.CurvePair.isRegionConstant_of_isDomain hf
  have hoff : (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ =
      offCurves (range ∘ (gluedDiagram H₁ H₂ hd).lower) (range ∘ (gluedDiagram H₁ H₂ hd).upper) :=
    (offCurves_glued_eq H₁ H₂ hd).symm
  have hreg : ∀ p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂),
      ∀ p' ∈ connectedComponentIn
        (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ p, f p' = f p :=
    fun p hp p' hp' => hrc p (hoff.subset hp) p' (by
      have h := hp'
      rw [hoff] at h
      exact h)
  have h0 : ∀ p ∈ offCurves (range ∘ (gluedDiagram H₁ H₂ hd).lower)
      (range ∘ (gluedDiagram H₁ H₂ hd).upper), 0 ≤ f p := fun p hp => by
    rcases h01 p hp with h | h <;> simp [h]
  have hK : DomainBoundary.HasCorners (circleSet (gluedDiagram H₁ H₂ hd).lower)
      (circleSet (gluedDiagram H₁ H₂ hd).upper) f z.1 w.1 :=
    hf.hasCorners (gluedDiagram H₁ H₂ hd).isCurveFamily_lower
      (gluedDiagram H₁ H₂ hd).isCurveFamily_upper (gluedDiagram H₁ H₂ hd).crosses
  have hnice := isNiceDiagram_gluedDiagram H₁ H₂ hd h₁ h₂
  have hN := Cells.isNiceDomain hnice hf h0 (fun _ => hbp)
  have : Fintype (gluedPair H₁ H₂ hd).Dart := Fintype.ofFinite _
  have h4 : DartMap.indexSum (gluedPair H₁ H₂ hd).dartMap
      ((gluedPair H₁ H₂ hd).vertexSet z.1) ((gluedPair H₁ H₂ hd).vertexSet w.1)
      ((gluedPair H₁ H₂ hd).dartValue f) = 4 := by
    have h := Cells.indexSum_eq_of_isRegionConstant (x := z) (y := w) hnice hrc fun _ => hbp
    rw [hμ, mul_one] at h
    exact_mod_cast h
  -- the pieces
  obtain ⟨hbase₁, hbase₂⟩ := pieceDomain_baseRay H₁ H₂ hreg hbp
  have he₁ : IsPieceOf H₁ (left H₁ H₂) (circleSet (gluedDiagram H₁ H₂ hd).lower)
      (circleSet (gluedDiagram H₁ H₂ hd).upper) := by
    have h := isPieceOf_left H₁ H₂
    rw [← circleSet_lower_eq H₁ H₂ hd, ← circleSet_upper_eq H₁ H₂ hd] at h
    exact h
  have he₂ : IsPieceOf H₂ (right H₁ H₂) (circleSet (gluedDiagram H₁ H₂ hd).lower)
      (circleSet (gluedDiagram H₁ H₂ hd).upper) := by
    have h := isPieceOf_right H₁ H₂
    rw [← circleSet_lower_eq H₁ H₂ hd, ← circleSet_upper_eq H₁ H₂ hd] at h
    exact h
  have hreg' : ∀ p ∉ circleSet (gluedDiagram H₁ H₂ hd).lower ∪
      circleSet (gluedDiagram H₁ H₂ hd).upper, ∀ p' ∈ connectedComponentIn
        (circleSet (gluedDiagram H₁ H₂ hd).lower ∪ circleSet (gluedDiagram H₁ H₂ hd).upper)ᶜ p,
      f p' = f p := hrc
  have hpos' : ∀ p ∉ circleSet (gluedDiagram H₁ H₂ hd).lower ∪
      circleSet (gluedDiagram H₁ H₂ hd).upper, 0 ≤ f p := h0
  have hx₁ := fun p hp => left_mem_points_iff H₁ H₂ hd z hz (p := p) hp
  have hy₁ := fun p hp => left_mem_points_iff H₁ H₂ hd w hw (p := p) hp
  have hx₂ := fun p hp => right_mem_points_iff H₁ H₂ hd z hz (p := p) hp
  have hy₂ := fun p hp => right_mem_points_iff H₁ H₂ hd w hw (p := p) hp
  have hP₁ : Boundedness.IsPositiveDomain H₁ x₁ y₁ (pieceDomain H₁ (left H₁ H₂) f) :=
    he₁.isPositiveDomain hreg' hx₁ hy₁ hpos' hbase₁ hK
  have hP₂ : Boundedness.IsPositiveDomain H₂ x₂ y₂ (pieceDomain H₂ (right H₁ H₂) f) :=
    he₂.isPositiveDomain hreg' hx₂ hy₂ hpos' hbase₂ hK
  have hle₁ : ∀ p, pieceDomain H₁ (left H₁ H₂) f p ≤ 1 := fun p => by
    by_cases hp : p ∈ H₁.alphaSet ∪ H₁.betaSet
    · rw [pieceDomain_eq_zero hp]; exact zero_le_one
    · rw [pieceDomain_apply hp]
      rcases h01 _ (hoff.subset (restrict_notMem H₁ (left H₁ H₂) (isPieceOf_left H₁ H₂).mem_lower
        (isPieceOf_left H₁ H₂).mem_upper hp)) with h | h <;> simp [h]
  have hrev := pieceDomain_sectorPoint_rev H₁ H₂ hreg
  -- the indices
  have hsum := index_glued H₁ H₂ hd hreg hbp h₁ h₂ z w hz hw
  rw [hμ] at hsum
  by_cases hxy₁ : x₁ = y₁
  · refine .inr (.inl ?_)
    have hz₁ : ∀ p, pieceDomain H₁ (left H₁ H₂) f p = 0 :=
      he₁.pieceDomain_eq_zero_of_eq hreg' hx₁ hy₁ hN h4 (exists_upper_left H₁ H₂ hd) hbase₁ hxy₁
    refine ⟨hxy₁, hz₁, fun p hp => pieceDomain_eq_zero hp, hP₂, fun j => ?_, ?_⟩
    · have h := hrev j.rev
      rw [Fin.rev_rev, hz₁] at h
      rw [h]
      rfl
    · rw [show pieceDomain H₁ (left H₁ H₂) f = fun _ => 0 from funext hz₁, embeddedIndex_zero,
        zero_add] at hsum
      exact hsum.symm
  by_cases hxy₂ : x₂ = y₂
  · refine .inl ?_
    have hz₂ : ∀ p, pieceDomain H₂ (right H₁ H₂) f p = 0 :=
      he₂.pieceDomain_eq_zero_of_eq hreg' hx₂ hy₂ hN h4 (exists_upper_right H₁ H₂ hd) hbase₂ hxy₂
    refine ⟨hxy₂, hz₂, fun p hp => pieceDomain_eq_zero hp, hP₁, fun j => ?_, ?_⟩
    · rw [← hrev j, hz₂]
      rfl
    · rw [show pieceDomain H₂ (right H₁ H₂) f = fun _ => 0 from funext hz₂, embeddedIndex_zero,
        add_zero] at hsum
      exact hsum.symm
  -- two halves
  refine .inr (.inr ?_)
  obtain ⟨N₁, hN₁⟩ := BorderedNice.exists_two_mul_eulerMeasure h₁ hP₁.eq_on_regions hP₁.nonneg
    hP₁.baseRay
  obtain ⟨N₂, hN₂⟩ := BorderedNice.exists_two_mul_eulerMeasure h₂ hP₂.eq_on_regions hP₂.nonneg
    hP₂.baseRay
  have hY₁ : pieceDomain (Y := (gluedDiagram H₁ H₂ hd).Surface) H₁ (left H₁ H₂) f =
      pieceDomain H₁ (left H₁ H₂) f := rfl
  obtain ⟨hhalf₁, hcor₁⟩ :
      1 / 2 ≤ H₁.embeddedIndex x₁ y₁ (pieceDomain H₁ (left H₁ H₂) f) [] ∧
        (H₁.embeddedIndex x₁ y₁ (pieceDomain H₁ (left H₁ H₂) f) [] ≤ 1 / 2 → ∃ a b,
          x₁.1 \ y₁.1 = {a} ∧ y₁.1 \ x₁.1 = {b} ∧
          pointMeasureAt (fun _ : Fin 1 => H₁.alphaSet) (fun _ : Fin 1 => H₁.betaSet)
            (pieceDomain H₁ (left H₁ H₂) f) a = 1 / 4 ∧
          pointMeasureAt (fun _ : Fin 1 => H₁.alphaSet) (fun _ : Fin 1 => H₁.betaSet)
            (pieceDomain H₁ (left H₁ H₂) f) b = 1 / 4) :=
    by
      have he0 : 0 ≤ H₁.eulerMeasure (pieceDomain H₁ (left H₁ H₂) f) := by
        linarith [show (0 : ℚ) ≤ N₁ from Nat.cast_nonneg N₁]
      have hq := he₁.exists_corners hreg' hx₁ hy₁ hN h4 hxy₁
      have hq' := hq (le_of_le_of_eq he0 (congrArg H₁.eulerMeasure hY₁.symm))
      rw [← hY₁]
      exact hq'
  have hY₂ : pieceDomain (Y := (gluedDiagram H₁ H₂ hd).Surface) H₂ (right H₁ H₂) f =
      pieceDomain H₂ (right H₁ H₂) f := rfl
  obtain ⟨hhalf₂, hcor₂⟩ :
      1 / 2 ≤ H₂.embeddedIndex x₂ y₂ (pieceDomain H₂ (right H₁ H₂) f) [] ∧
        (H₂.embeddedIndex x₂ y₂ (pieceDomain H₂ (right H₁ H₂) f) [] ≤ 1 / 2 → ∃ a' b',
          x₂.1 \ y₂.1 = {a'} ∧ y₂.1 \ x₂.1 = {b'} ∧
          pointMeasureAt (fun _ : Fin 1 => H₂.alphaSet) (fun _ : Fin 1 => H₂.betaSet)
            (pieceDomain H₂ (right H₁ H₂) f) a' = 1 / 4 ∧
          pointMeasureAt (fun _ : Fin 1 => H₂.alphaSet) (fun _ : Fin 1 => H₂.betaSet)
            (pieceDomain H₂ (right H₁ H₂) f) b' = 1 / 4) :=
    by
      have he0 : 0 ≤ H₂.eulerMeasure (pieceDomain H₂ (right H₁ H₂) f) := by
        linarith [show (0 : ℚ) ≤ N₂ from Nat.cast_nonneg N₂]
      have hq := he₂.exists_corners hreg' hx₂ hy₂ hN h4 hxy₂
      have hq' := hq (le_of_le_of_eq he0 (congrArg H₂.eulerMeasure hY₂.symm))
      rw [← hY₂]
      exact hq'
  obtain ⟨a, b, hA, hB, hma, hmb⟩ := hcor₁ (by linarith)
  obtain ⟨a', b', hA', hB', -, -⟩ := hcor₂ (by linarith)
  obtain ⟨ha, -⟩ : a ∈ x₁.1 \ y₁.1 := hA ▸ mem_singleton a
  obtain ⟨hb, -⟩ : b ∈ y₁.1 \ x₁.1 := hB ▸ mem_singleton b
  have hvsum : ∀ {p : H₁.Surface} (hp : p ∈ H₁.alphaSet ∩ H₁.betaSet),
      pointMeasureAt (fun _ : Fin 1 => H₁.alphaSet) (fun _ : Fin 1 => H₁.betaSet)
        (pieceDomain H₁ (left H₁ H₂) f) p = 1 / 4 →
      ∀ g : (gluedPair H₁ H₂ hd).Dart, (g.1 : (gluedDiagram H₁ H₂ hd).Surface) = left H₁ H₂ p →
        DartMap.vertexSum (gluedPair H₁ H₂ hd).dartMap ((gluedPair H₁ H₂ hd).dartValue f) g = 1 :=
    fun {p} hp hm g hg => by
    have hm' := (he₁.pointMeasureAt_eq_vertexSum hreg' hp).symm.trans hm
    rw [vertexSum_eq_of_fst_eq H₁ H₂ hd (g' := (⟨left H₁ H₂ p, he₁.mem_crossing hp⟩, 0))
      (Subtype.ext hg)]
    have h1 : ((DartMap.vertexSum (gluedPair H₁ H₂ hd).dartMap
      ((gluedPair H₁ H₂ hd).dartValue f) (⟨left H₁ H₂ p, he₁.mem_crossing hp⟩, 0) : ℤ) : ℚ) / 4 =
        1 / 4 := hm'
    rw [div_left_inj' four_ne_zero] at h1
    exact_mod_cast h1
  have hm0 : pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint 0) = 0 := by
    obtain ⟨p, hp⟩ : H₁.baseRay.Nonempty := ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    rw [← apply_baseRay H₁ hP₁.eq_on_regions hp]
    exact hbase₁ p hp
  have hm01 : ∀ j, pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint j) = 0 ∨
      pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint j) = 1 := fun j => by
    have := hP₁.nonneg _ (H₁.sectorPoint_notMem j)
    have := hle₁ (H₁.sectorPoint j)
    omega
  obtain ⟨c, hc, hprof⟩ := exists_chord H₁ H₂ hd hz hw hA hB hA' hB' hrc hN h4
    (hvsum (mem_curves_of_mem ha) hma) (hvsum (mem_curves_of_mem hb) hmb) hm0 hm01
  refine ⟨c, hc, ⟨fun p hp => pieceDomain_eq_zero hp, hP₁, hprof, ?_⟩,
    fun p hp => pieceDomain_eq_zero hp, hP₂, fun j => ?_, ?_⟩
  · rw [embeddedIndex_singleton _ _ _ hc]
    linarith
  · have h := hrev j.rev
    rw [Fin.rev_rev] at h
    rw [h, hprof j.rev, ← sectorProfile_rev c j.rev, Fin.rev_rev]
  · rw [embeddedIndex_singleton _ _ _ (c := (c.2.rev, c.1.rev)) (Fin.rev_lt_rev.2 hc)]
    linarith

end FloerTheory.BorderedPairing
