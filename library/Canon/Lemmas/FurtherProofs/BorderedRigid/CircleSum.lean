/-
The corners of a function along a circle of the first family.
-/
import Canon.Lemmas.BorderedFloer.Boundedness.PositiveDomains
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.FurtherProofs.BorderedRigid.ClosingCorners

/-!
# Corners along a lower circle

The jump of a function across a circle changes at the crossings with the other family, by the
alternating sum of the four values there.  Going once round the circle these changes cancel.  In a
closed up bordered diagram the changes are those at the points of the generators and those at the
ends of the arc, so the sectors at the ends determine which generator has a point on the arc.

## Main results

* `FurtherProofs.BorderedRigid.sum_corners_eq_zero`: the corners along a circle cancel.
* `FurtherProofs.BorderedRigid.IsClosing.occupied_sub`: the arcs with points of the generators.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Cells
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedPairing

noncomputable section

namespace FurtherProofs.BorderedRigid

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {d : ℕ}
  {P : CurvePair Y d}

open Classical in
/-- **The corners along a circle cancel.** -/
theorem sum_corners_eq_zero [Fintype P.Crossing] {f : Y → ℤ} (hf : P.IsRegionConstant f)
    (i : Fin d) :
    ∑ p ∈ Finset.univ.filter fun p : P.Crossing => (p : Y) ∈ P.circles false i,
      (P.dartValue f (p, 1) + P.dartValue f (p, 3) - P.dartValue f (p, 0) -
        P.dartValue f (p, 2)) = 0 := by
  set D := P.dartValue f
  set M := P.dartMap
  have hD : M.IsFaceConstant D := hf.isFaceConstant
  set T : Finset P.Dart := Finset.univ.filter fun e : P.Dart =>
    P.family e = false ∧ P.forward e = true ∧ P.curveIndex e = i
  have hT : ∀ e, e ∈ T ↔ M.east e ∈ T := fun e => by
    obtain ⟨h1, h2, h3, -⟩ := P.east_spec e
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, h3, M]
  have hsum : ∑ e ∈ T, (D (M.east e) - D (M.rot (M.rot (M.rot (M.east e))))) =
      ∑ e ∈ T, (D e - D (M.rot (M.rot (M.rot e)))) :=
    Finset.sum_equiv M.east hT fun e _ => rfl
  have hcorner : ∑ e ∈ T, (D e + D (M.rot (M.rot e)) - D (M.rot e) -
      D (M.rot (M.rot (M.rot e)))) = 0 := by
    rw [← Finset.sum_equiv M.east hT (f := fun e => D (M.east e) + D (M.rot (M.rot (M.east e))) -
      D (M.rot (M.east e)) - D (M.rot (M.rot (M.rot (M.east e))))) fun e _ => rfl]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [DartMap.apply_rot_east hD, DartMap.apply_rot_rot_east hD]
    ring
  rw [← neg_eq_zero, ← hcorner, ← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
  · intro e he
    obtain ⟨h1, -, h3⟩ := (Finset.mem_filter.1 he).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [← P.path_angleOf e, h1, h3]
    exact mem_range_self _
  · intro e he e' he' h
    obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.1 he).2
    obtain ⟨h1', h2', -⟩ := (Finset.mem_filter.1 he').2
    exact P.dart_ext (congrArg Subtype.val h) (h1.trans h1'.symm) (h2.trans h2'.symm)
  · intro p hp
    obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have hc : P.path false i θ ∈ P.crossings := by
      rw [show P.path false i θ = p from hu]
      exact p.2
    obtain ⟨h1, h2, h3, -⟩ := P.endAt_spec false i θ true hc
    exact ⟨P.endAt false i θ true hc, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩,
      Subtype.ext hu⟩
  · rintro ⟨p, j⟩ he
    have h1 : endFamily j = false := (Finset.mem_filter.1 he).2.1
    simp only [M, CurvePair.dartMap_rot]
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
    · simp only [show (0 : ZMod 4) + 1 = 1 from rfl, show (1 : ZMod 4) + 1 = 2 from rfl,
        show (2 : ZMod 4) + 1 = 3 from rfl]
      ring
    · exact absurd h1 (by decide)
    · simp only [show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl,
        show (0 : ZMod 4) + 1 = 1 from rfl]
      ring
    · exact absurd h1 (by decide)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The number of the points of a generator on an arc. -/
theorem finsum_indicator_arc (x : H.Generator) (m : Fin (2 * k)) :
    ∑ᶠ a ∈ H.alphaSet ∩ H.betaSet, ((x.1 ∩ range (H.arc m)).indicator 1 a : ℚ) =
      if m ∈ H.occupied x then 1 else 0 := by
  classical
  have hsub := x.2.2.2.2 m
  by_cases hne : (x.1 ∩ range (H.arc m)).Nonempty
  · rw [if_pos (by simpa [AnalyticBorderedDiagram.occupied] using hne)]
    obtain ⟨a, ha⟩ := hne
    rw [(hsub.eq_singleton_of_mem ha),
      finsum_mem_eq_finite_toFinset_sum _ (BorderedFloer.finite_crossings (H := H)),
      Finset.sum_eq_single a fun b _ hb => indicator_of_notMem (by simpa using hb) _]
    · simp
    · intro h
      exact absurd ((BorderedFloer.finite_crossings (H := H)).mem_toFinset.2
        (mem_curves_of_mem ha.1)) h
  · rw [if_neg (by simpa [AnalyticBorderedDiagram.occupied] using hne),
      not_nonempty_iff_eq_empty.1 hne]
    simp

/-- **The sectors at the ends of an arc** determine which generator has a point on it. -/
theorem IsClosing.occupied_sub {s e : OpenPartialHomeomorph H.Surface Y} {c : Fin (4 * k) → Y}
    (h : IsClosing H s e P c) {n : H.Surface → ℤ} {x y : H.Generator}
    (hn : Boundedness.IsPositiveDomain H x y n) (h0 : ∀ a ∈ H.alphaSet ∪ H.betaSet, n a = 0)
    {i : Fin d} {m : Fin (2 * k)}
    (hp : ∀ a ∈ H.alphaSet ∩ H.betaSet, (e a ∈ P.circles false i ↔ a ∈ range (H.arc m)))
    (hc : ∀ q, c q ∈ P.circles false i ↔ Z.matching q = m) :
    ((if m ∈ H.occupied y then 1 else 0) - if m ∈ H.occupied x then 1 else 0 : ℤ) =
      ∑ q with Z.matching q = m, (n (H.sectorPoint q.castSucc) - n (H.sectorPoint q.succ)) := by
  classical
  have : Fintype P.Crossing := Fintype.ofFinite _
  have hf := h.isRegionConstant hn.eq_on_regions
  set D : P.Crossing → ℤ := fun p => P.dartValue (extend s n) (p, 1) +
    P.dartValue (extend s n) (p, 3) - P.dartValue (extend s n) (p, 0) -
      P.dartValue (extend s n) (p, 2) with hD
  set g : Y → ℚ := fun p => if h : p ∈ P.crossings ∧ p ∈ P.circles false i then D ⟨p, h.1⟩ else 0
  have hsum : ∑ᶠ p ∈ P.crossings, g p = 0 := by
    have h1 := congrArg (fun z : ℤ => (z : ℚ)) (sum_corners_eq_zero hf i)
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, ← Int.cast_zero, ← h1,
      Finset.sum_filter, Int.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpi : (p : Y) ∈ P.circles false i
    · rw [if_pos hpi]
      exact dif_pos ⟨p.2, hpi⟩
    · rw [if_neg hpi, Int.cast_zero]
      exact dif_neg fun h' => hpi h'.2
  rw [h.finsum_crossings fun p hp hcl => ?_] at hsum
  · have h1 : ∑ᶠ a ∈ H.alphaSet ∩ H.betaSet, g (e a) =
        (if m ∈ H.occupied y then 1 else 0) - if m ∈ H.occupied x then 1 else 0 := by
      rw [← finsum_indicator_arc, ← finsum_indicator_arc,
        ← finsum_mem_sub_distrib _ _ (BorderedFloer.finite_crossings (H := H))]
      refine finsum_mem_congr rfl fun a ha => ?_
      by_cases hai : e a ∈ P.circles false i
      · refine (dif_pos ⟨h.piece.mem_crossing ha, hai⟩).trans ?_
        rw [hD]
        simp only
        rw [h.defect_piece hn.eq_on_regions h0 hn.corners ha rfl]
        have := (hp a ha).1 hai
        simp only [indicator_apply, mem_inter_iff, this, and_true]
        split_ifs <;> simp
      · refine (dif_neg fun h' => hai h'.2).trans ?_
        have := mt (hp a ha).2 hai
        simp [this]
    have h2 : ∑ q, g (c q) = ((∑ q with Z.matching q = m,
        (n (H.sectorPoint q.succ) - n (H.sectorPoint q.castSucc)) : ℤ) : ℚ) := by
      rw [Finset.sum_filter, Int.cast_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : Z.matching q = m
      · rw [if_pos hq]
        refine (dif_pos ⟨h.end_mem_crossings q, (hc q).2 hq⟩).trans ?_
        rw [hD]
        simp only
        rw [h.defect_end hn.eq_on_regions rfl]
      · rw [if_neg hq, Int.cast_zero]
        exact dif_neg fun h' => hq ((hc q).1 h'.2)
    rw [h1, h2] at hsum
    have h3 : ((if m ∈ H.occupied y then 1 else 0) - (if m ∈ H.occupied x then 1 else 0) : ℤ) +
        ∑ q with Z.matching q = m, (n (H.sectorPoint q.succ) - n (H.sectorPoint q.castSucc)) =
          0 := by
      have := hsum
      push_cast at this ⊢
      exact_mod_cast this
    rw [eq_neg_of_add_eq_zero_left h3, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  · by_cases hpi : p ∈ P.circles false i
    · refine (dif_pos ⟨hp, hpi⟩).trans ?_
      simp [D, h.dartValue_eq_zero hn.eq_on_regions (p := ⟨p, hp⟩) hcl]
    · exact dif_neg fun h' => hpi h'.2

end FurtherProofs.BorderedRigid
