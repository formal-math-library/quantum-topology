/-
The levels along a piece near the ends.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.Landing

/-!
# Levels along a piece

Along a trajectory in the complement the height and the level increase together.  A piece near an
end meets the region in the points at the levels up to the edge, one at each level, and a point of
it is the point of its segment at its relative height.

## Main results

* `FarFloer.Sutured.CutData.eq_or_lt_of_pieceParam_eq`: the order on a piece.
* `FarFloer.Sutured.CutData.exists_level_point`: the point at a level.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured _root_.Sutured.BalancedDiagram

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

namespace CutData

variable (K : CutData D C S)

/-- Later on a trajectory in the complement the height and the level are greater. -/
theorem height_level_lt {c : ℝ → M} {r r' : ℝ} (hlt : r < r')
    (hc : IsMIntegralCurveOn c D.field (Icc r r'))
    (hU : ∀ s ∈ Icc r r', c s ∈ (𝓡∂ 3).interior M \ S.carrier)
    (hR : K.width / 2 < K.radius (c r)) (hne : D.field (c r) ≠ 0) :
    D.height (c r) < D.height (c r') ∧ K.level (c r) < K.level (c r') := by
  refine ⟨?_, K.isCutModel.height_lt c r r' hlt hc (fun s hs => ⟨hU s hs, ?_⟩) hne⟩
  · exact height_lt_of_reaches (show 0 < r' - r by linarith) hne
      (CurveReaches.of_curve hc ordConnected_Icc (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le))
  · rwa [← K.isCutModel.apply_eq c r s hs.1 (hc.mono (Icc_subset_Icc_right hs.2))
      fun u hu => hU u ⟨hu.1, hu.2.trans hs.2⟩]

/-- A point near the ends is reached from the base of its segment. -/
theorem exists_base_reaches {x : M} (hx : x ∈ K.innerSet) :
    ∃ t, D.IsOnPiece C S (K.lineAt (K.pieceParam x)) t x ∧
      CurveReaches D.field (K.base (K.pieceParam x)) t x ∧
      t ∈ Ioo (K.lowerTime (K.pieceParam x)) (K.upperTime (K.pieceParam x)) := by
  obtain ⟨t, ht, -⟩ := K.exists_onPiece hx
  rw [← K.lineAt_pieceParam hx] at ht
  have hb := K.pieceParam_mem hx
  exact ⟨t, ht, by rw [K.base_of_pos hb.2.1]; exact ht.1, (K.isSegment_endTimes hb).mem_Ioo ht⟩

/-- A point near the ends is on its segment. -/
theorem exists_isSegmentPoint_self {x : M} (hx : x ∈ K.innerSet) :
    ∃ u ∈ Icc (0 : ℝ) 1, K.IsSegmentPoint (K.pieceParam x) u x := by
  obtain ⟨t, -, hr, ht⟩ := K.exists_base_reaches hx
  have hb := K.pieceParam_mem hx
  have hpos := K.segmentLength_pos_of_pos hb
  have hh := K.height_mem_Ioo hx
  set u := (D.height x - D.height (K.lowerEnd (K.pieceParam x))) /
    K.segmentLength (K.pieceParam x) with hu
  refine ⟨u, ⟨div_nonneg (by linarith [hh.1]) hpos.le,
    (div_le_one hpos).2 (by rw [segmentLength]; linarith [hh.2])⟩, t, Ioo_subset_Icc_self ht, hr,
    ?_⟩
  have := div_mul_cancel₀ (D.height x - D.height (K.lowerEnd (K.pieceParam x))) hpos.ne'
  rw [← hu] at this
  rw [segmentHeight]
  rw [segmentLength] at this
  linarith

/-- Two points of a piece are joined along it in the complement, where the line is the same. -/
theorem exists_piece_path {b : C.Decomposed × ℝ} (hb : b ∈ K.lineParams) {x x' : M} {t t' : ℝ}
    (hx : D.IsOnPiece C S (K.lineAt b) t x) (hx' : D.IsOnPiece C S (K.lineAt b) t' x') :
    ∃ c : ℝ → M, IsMIntegralCurveOn c D.field (uIcc t t') ∧ c t = x ∧ c t' = x' ∧
      ∀ s ∈ uIcc t t', c s ∈ K.innerSet ∧ K.pieceParam (c s) = b := by
  obtain ⟨c, hc, hct, hct', hP⟩ := hx.exists_curve hx'
  exact ⟨c, hc, hct, hct', fun s hs => K.pieceParam_eq hb (hP s hs)⟩

theorem field_ne_zero_of_inner {x : M} (hx : x ∈ K.innerSet) : D.field x ≠ 0 := by
  obtain ⟨t, -, hr, -⟩ := K.exists_base_reaches hx
  exact field_ne_zero_of_reaches
    (K.field_base_ne_zero (K.lineParams_subset_endParams (K.pieceParam_mem hx))) hr

/-- **The order on a piece.** -/
theorem eq_or_lt_of_pieceParam_eq {x x' : M} (hx : x ∈ K.innerSet) (hx' : x' ∈ K.innerSet)
    (hδ : K.width ≤ K.radius x) (he : K.pieceParam x = K.pieceParam x') :
    x = x' ∨ (D.height x < D.height x' ∧ K.level x < K.level x') ∨
      (D.height x' < D.height x ∧ K.level x' < K.level x) := by
  obtain ⟨t, ht, hr, -⟩ := K.exists_base_reaches hx
  obtain ⟨t', ht', hr', -⟩ := K.exists_base_reaches hx'
  rw [← he] at ht' hr'
  have hb := K.pieceParam_mem hx
  obtain ⟨c, hc, hct, hct', hP⟩ := K.exists_piece_path hb ht ht'
  have hR : ∀ s ∈ uIcc t t', K.width / 2 < K.radius (c s) := fun s hs => by
    have : K.radius (c s) = K.radius x := congrArg Prod.snd (hP s hs).2
    linarith [K.isCutModel.delta_mem.1]
  rcases lt_trichotomy t t' with h | h | h
  · rw [uIcc_of_le h.le] at hc hP hR
    have := K.height_level_lt h hc (fun s hs => (hP s hs).1.1) (hR _ (left_mem_Icc.2 h.le))
      (hct.symm ▸ K.field_ne_zero_of_inner hx)
    rw [hct, hct'] at this
    exact Or.inr (Or.inl this)
  · subst h
    exact Or.inl (hr.eq D.isGradientLike.1 hr')
  · rw [uIcc_of_ge h.le] at hc hP hR
    have := K.height_level_lt h hc (fun s hs => (hP s hs).1.1) (hR _ (left_mem_Icc.2 h.le))
      (hct'.symm ▸ K.field_ne_zero_of_inner hx')
    rw [hct, hct'] at this
    exact Or.inr (Or.inr this)

/-- **The point of a piece at a level.** -/
theorem exists_level_point {b : C.Decomposed × ℝ} (hb : b ∈ K.lineParams) (hw : K.width ≤ b.2)
    {v : ℝ} (hv : |v| ≤ profileHeight K.width K.profile b.2) :
    ∃ x ∈ K.region, x ∈ K.innerSet ∧ K.pieceParam x = b ∧ K.level x = v := by
  obtain ⟨t, x, hx, h0⟩ := K.isCutModel.exists_apply_eq_zero (K.lineAt b)
    (by rw [K.rho_lineAt hb]; exact hw)
  obtain ⟨hxI, hxb⟩ := K.pieceParam_eq hb hx
  have hxR : K.radius x = b.2 := congrArg Prod.snd hxb
  have hrm : b.2 ∈ Icc K.width 1 := ⟨hw, by linarith [hb.2.2]⟩
  have hxreg : x ∈ K.region :=
    ⟨hxI.1, by rw [h0, K.isBandProfile.steepProfile_zero, hxR]; exact hw⟩
  obtain ⟨σ, hσ, hσv⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * |v| = v := by
    rcases le_total 0 v with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨t', -, h1, h2⟩ := K.exits_pieceParam hxI
  obtain ⟨τ, y, hE⟩ : ∃ τ y, IsExit D S σ x τ y := by
    rcases hσ with rfl | rfl
    exacts [⟨_, _, h2⟩, ⟨_, _, h1⟩]
  obtain ⟨r, hr, hne, p, hp, hpv⟩ := K.exists_level_eq hσ hxreg hE (v := |v|)
    (by rw [h0, mul_zero]; exact abs_nonneg v) (by rw [hxR]; exact hv)
  have hpU := hE.inside r hr hne p hp
  obtain ⟨hR, hP⟩ := K.eq_on_exit hE hr hne hσ hp
  have hlev : K.level p = v := by
    rcases hσ with rfl | rfl <;> linarith
  refine ⟨p, ⟨hpU, ?_⟩, ⟨hpU, hR.trans_le hxI.2⟩, (hP hxI).trans hxb, hlev⟩
  rw [hR, hxR, hlev]
  exact (K.isBandProfile.steepProfile_le_iff hrm v).2 hv

/-- A point of a segment that is not a point determines the relative height. -/
theorem eq_of_isSegmentPoint {b : C.Decomposed × ℝ} (hpos : 0 < K.segmentLength b) {u u' : ℝ}
    {p : M} (h : K.IsSegmentPoint b u p) (h' : K.IsSegmentPoint b u' p) : u = u' := by
  obtain ⟨s, -, -, hh⟩ := h
  obtain ⟨s', -, -, hh'⟩ := h'
  rw [hh', segmentHeight, segmentHeight] at hh
  refine mul_right_cancel₀ hpos.ne' ?_
  rw [segmentLength]
  linarith

/-- The ends of a segment are its points at the relative heights zero and one. -/
theorem isSegmentPoint_ends {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams) :
    K.IsSegmentPoint b 0 (K.lowerEnd b) ∧ K.IsSegmentPoint b 1 (K.upperEnd b) := by
  obtain ⟨h0, h1, hle⟩ := K.reaches_ends hb
  exact ⟨⟨_, left_mem_Icc.2 hle, h0, by rw [segmentHeight]; ring⟩,
    ⟨_, right_mem_Icc.2 hle, h1, by rw [segmentHeight]; ring⟩⟩

end CutData

end FarFloer.Sutured

end
