/-
Where the cut map lands.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.InnerMap

/-!
# Landings

A point to which the region is moved is in the complement of the surface, or is an exit of a point
there, or is on the segment at the end of a line.  The first two determine the radius, and near the
ends the line, of the trajectory, and none of them is of the third kind.

## Main results

* `FarFloer.Sutured.CutData.segmentPoint_witness`, `FarFloer.Sutured.CutData.outerPoint_witness`
* `FarFloer.Sutured.CutData.witness_eq`: a landing determines the trajectory.
* `FarFloer.Sutured.CutData.end_ne_witness`, `FarFloer.Sutured.CutData.end_eq`: the ends.
* `FarFloer.Sutured.CutData.targetHeight_lt`: the target height increases.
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

/-- The point `p` with the side `s` is carried to the landing of the trajectory of `w`. -/
def IsWitness (w p : M) (s : ℝ) : Prop :=
  w ∈ (𝓡∂ 3).interior M \ S.carrier ∧ (p = w ∨ ∃ σ t, (σ = 1 ∨ σ = -1) ∧ IsExit D S σ w t p ∧
    (p ∈ S.carrier → s = -σ)) ∧ 0 < K.radius w

theorem pieceParam_eq {b : C.Decomposed × ℝ} (hb : b ∈ K.lineParams) {t : ℝ} {w : M}
    (h : D.IsOnPiece C S (K.lineAt b) t w) : w ∈ K.innerSet ∧ K.pieceParam w = b := by
  have hρ := K.rho_lineAt hb
  have hR : K.radius w = b.2 := by
    rw [K.isCutModel.eq_end _ t w h (by rw [hρ]; exact hb.2.2), hρ]
  refine ⟨⟨h.2.1, hR ▸ hb.2.2⟩, Prod.ext ?_ hR⟩
  show K.line (K.pieceAt w) 1 = b.1
  rw [K.pieceAt_eq h]
  show K.line (K.line b.1 b.2) 1 = b.1
  have h2 : K.rho b.1 < 2 := by rw [hb.1]; norm_num
  rw [K.isEndFunction.line_line _ h2 _ ⟨hb.2.1, by linarith [hb.2.2]⟩ 1 ⟨one_pos, one_lt_two⟩]
  have := K.isEndFunction.line_self b.1 h2
  rwa [hb.1] at this

/-- A point of a segment of a line lands on it. -/
theorem segmentPoint_witness {b : C.Decomposed × ℝ} (hb : b ∈ K.lineParams) {u : ℝ} {p : M}
    (hp : K.IsSegmentPoint b u p) :
    ∃ w, K.IsWitness w p (K.side b) ∧ w ∈ K.innerSet ∧ K.pieceParam w = b := by
  obtain ⟨s, hs, hr, -⟩ := hp
  have hseg := K.isSegment_endTimes hb
  have hb' := K.lineParams_subset_endParams hb
  obtain ⟨t, x, hx⟩ := hseg.exists_point
  obtain ⟨hxI, hxb⟩ := K.pieceParam_eq hb hx
  have hpos : 0 < K.radius x := (K.isCutModel.mem_Ioc x hx.2.1).1
  rw [K.base_of_pos hb.2.1] at hr
  rcases hs.1.eq_or_lt with h0 | h0
  · obtain rfl : p = K.lowerEnd b := hr.eq D.isGradientLike.1 (h0 ▸ hseg.reaches_lower)
    refine ⟨x, ⟨hx.2.1, Or.inr ⟨-1, _, Or.inr rfl, (hseg.exit t x hx).1, fun hS => ?_⟩, hpos⟩,
      hxI, hxb⟩
    rw [neg_neg]
    exact K.side_of_lower_mem hb' hseg.lt hS
  rcases hs.2.eq_or_lt with h1 | h1
  · obtain rfl : p = K.upperEnd b := hr.eq D.isGradientLike.1 (h1 ▸ hseg.reaches_upper)
    exact ⟨x, ⟨hx.2.1, Or.inr ⟨1, _, Or.inl rfl, (hseg.exit t x hx).2,
      fun hS => K.side_of_upper_mem hb' hseg.lt hS⟩, hpos⟩, hxI, hxb⟩
  · have hpp := hseg.isOnPiece ⟨h0, h1⟩ hr
    obtain ⟨hI, hpb⟩ := K.pieceParam_eq hb hpp
    exact ⟨p, ⟨hpp.2.1, Or.inl rfl, (K.isCutModel.mem_Ioc p hpp.2.1).1⟩, hI, hpb⟩

/-- Along a trajectory in the complement the radius, and near the ends the line, are constant. -/
theorem radius_and_param {c : ℝ → M} {r : ℝ} (hc : IsMIntegralCurveOn c D.field (uIcc 0 r))
    (hU : ∀ s ∈ uIcc 0 r, c s ∈ (𝓡∂ 3).interior M \ S.carrier) :
    K.radius (c r) = K.radius (c 0) ∧
      (c 0 ∈ K.innerSet → K.pieceParam (c r) = K.pieceParam (c 0)) := by
  have hR : K.radius (c r) = K.radius (c 0) := by
    rcases le_total 0 r with h | h
    · rw [uIcc_of_le h] at hc hU
      exact (K.isCutModel.apply_eq c 0 r h hc hU).symm
    · rw [uIcc_of_ge h] at hc hU
      exact K.isCutModel.apply_eq c r 0 h hc hU
  refine ⟨hR, fun h0 => ?_⟩
  obtain ⟨t, ht, -⟩ := K.exists_onPiece h0
  have := IsOnPiece.of_curve ordConnected_uIcc hc hU left_mem_uIcc right_mem_uIcc ht
  rw [pieceParam, pieceParam, lineEnd, lineEnd, K.pieceAt_eq this, hR]

/-- A point beyond `x` in the direction of an exit of `x`, before it. -/
theorem eq_on_exit {σ t r : ℝ} {x y p : M} (h : IsExit D S σ x t y) (hr : r ∈ uIcc 0 t)
    (hne : r ≠ t) (hσ : σ = 1 ∨ σ = -1) (hp : CurveReaches D.field x r p) :
    K.radius p = K.radius x ∧ (x ∈ K.innerSet → K.pieceParam p = K.pieceParam x) := by
  obtain ⟨c, hc, rfl, rfl⟩ := hp
  refine K.radius_and_param hc fun s hs => h.inside s (uIcc_subset_uIcc_left hr hs) (fun he => ?_)
    (c s) ⟨c, hc.mono (uIcc_subset_uIcc_left hs), rfl, rfl⟩
  subst he
  obtain ⟨h1, h2⟩ := (mem_uIcc_zero_iff hσ h.mul_pos.le).1 hr
  exact hne (mul_left_cancel₀ (by rcases hσ with rfl | rfl <;> norm_num)
    (le_antisymm h2 ((mem_uIcc_zero_iff hσ h1).1 hs).2))

/-- A point moved away from the ends lands on its trajectory. -/
theorem outerPoint_witness {x p : M} (hx : x ∈ K.region) (hp : K.IsOuterPoint x p) :
    ∃ w, K.IsWitness w p (K.outerSide x) ∧ K.radius w = K.radius x := by
  have hpos : 0 < K.radius x := (K.isCutModel.mem_Ioc x hx.1).1
  rcases hp with ⟨-, rfl⟩ | ⟨σ, hσ, hlev, r, hr, hrp, -⟩
  · exact ⟨p, ⟨hx.1, Or.inl rfl, hpos⟩, rfl⟩
  have hE := isExit_exitTime hσ (K.exit_of_level hσ hx hlev.le)
  by_cases hre : r = (exitTime D S σ x).1
  · obtain rfl : p = (exitTime D S σ x).2 := (hre ▸ hrp).eq D.isGradientLike.1 hE.reaches
    exact ⟨x, ⟨hx.1, Or.inr ⟨σ, _, hσ, hE, fun _ => K.outerSide_eq hσ (by linarith)⟩, hpos⟩, rfl⟩
  · have hR := (K.eq_on_exit hE hr hre hσ hrp).1
    exact ⟨p, ⟨hE.inside r hr hre p hrp, Or.inl rfl, hR ▸ hpos⟩, hR⟩

/-- **A landing determines the trajectory.** -/
theorem witness_eq {w w' p : M} {s s' : ℝ} (h : K.IsWitness w p s) (h' : K.IsWitness w' p s')
    (hs : p ∈ S.carrier → s = s') :
    K.radius w = K.radius w' ∧ (w ∈ K.innerSet → K.pieceParam w = K.pieceParam w') := by
  obtain ⟨hw, hw' | ⟨σ, t, hσ, hE, hside⟩, -⟩ := h <;>
    obtain ⟨hv, hv' | ⟨σ', t', hσ', hE', hside'⟩, -⟩ := h'
  · exact ⟨by rw [← hw', hv'], fun _ => by rw [← hw', hv']⟩
  · exact absurd (hw' ▸ hw) (hE'.notMem hσ')
  · exact absurd (hv' ▸ hv) (hE.notMem hσ)
  obtain rfl : σ = σ' := by
    by_cases hS : p ∈ S.carrier
    · exact neg_injective ((hside hS).symm.trans ((hs hS).trans (hside' hS)))
    · exact (hE.out.resolve_left hS).symm.trans (hE'.out.resolve_left hS)
  rcases le_total (σ * t') (σ * t) with hle | hle
  · obtain ⟨h1, h2, h3⟩ := hE.between hσ hE' hle
    obtain ⟨hR, hP⟩ := K.eq_on_exit hE h1 h2 hσ h3
    exact ⟨hR.symm, fun hI => (hP hI).symm⟩
  · obtain ⟨h1, h2, h3⟩ := hE'.between hσ hE hle
    obtain ⟨hR, hP⟩ := K.eq_on_exit hE' h1 h2 hσ h3
    exact ⟨hR, fun hI => hP ⟨hv, hR ▸ hI.2⟩⟩

theorem base_interior_of_end {l : C.Decomposed} (hl : K.rho l = 1)
    (hb : K.endPoint l ∉ (𝓡∂ 3).boundary M) :
    (K.side (l, 0) = -1 ∧ D.height (K.upperEnd (l, 0)) = -1 ∧ K.segmentLength (l, 0) = 0) ∨
      (K.side (l, 0) = 1 ∧ D.height (K.lowerEnd (l, 0)) = 1 ∧ K.segmentLength (l, 0) = 0) := by
  classical
  have hmem : ((l, (0 : ℝ)) : C.Decomposed × ℝ) ∈ K.endParams := ⟨hl, le_rfl, by norm_num⟩
  obtain ⟨h0, h1, -⟩ := K.reaches_ends hmem
  rw [K.base_of_zero] at h0 h1
  have hside : ∀ {v : ℝ}, K.side (l, 0) = v → v = (if ∀ᶠ r in 𝓝[>] 0, K.line l r ∈ D.firstSheet C
      then -1 else if ∀ᶠ r in 𝓝[>] 0, K.line l r ∈ D.secondSheet C then 1 else 0) := fun h => by
    rw [← h, side, if_neg (lt_irrefl _)]
  rcases K.isEndFunction.end_cases l (by rw [hl]; norm_num) with
    ⟨-, ⟨hev, hE⟩ | ⟨hev, hE⟩⟩ | ⟨hE, -⟩
  · obtain ⟨p, hp, he⟩ := hE.resolve_left hb
    obtain ⟨-, T, y, hy, hr, hh⟩ := (edge_crossing K.adapted).2 p hp
    rcases K.side_spec hmem with ⟨hs, hu, hlo⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
    · obtain ⟨-, rfl⟩ := K.adapted.crossing_unique hu hy h1 (he ▸ hr)
      exact Or.inl ⟨hs, hh, by rw [segmentLength, hh, hlo, sub_self]⟩
    all_goals
      have := hside hs
      rw [if_pos hev] at this
      norm_num at this
  · obtain ⟨p, hp, he⟩ := hE.resolve_left hb
    obtain ⟨-, T, y, hy, hr, hh⟩ := (edge_crossing K.adapted).1 p hp
    have hnot : ¬ ∀ᶠ r in 𝓝[>] (0 : ℝ), K.line l r ∈ D.firstSheet C := fun h => by
      obtain ⟨r, hr1, hr2⟩ := (h.and hev).exists
      exact disjoint_left.1 (IsAdaptedTo.isOpen_sheets (D := D) (C := C)).2.2 hr1 hr2
    rcases K.side_spec hmem with ⟨hs, -⟩ | ⟨hs, hlo, hu⟩ | ⟨hs, -⟩
    rotate_left
    · obtain ⟨-, rfl⟩ := K.adapted.crossing_unique hlo hy h0 (he ▸ hr)
      exact Or.inr ⟨hs, hh, by rw [segmentLength, hh, hu, sub_self]⟩
    all_goals
      have := hside hs
      rw [if_neg hnot, if_pos hev] at this
      norm_num at this
  · exact absurd hE.1 hb

/-- A point of a segment at an end with an interior end is one of its ends. -/
theorem segmentPoint_eq_of_length_zero {b : C.Decomposed × ℝ} (hb : b ∈ K.endParams)
    (h : K.segmentLength b = 0) {u : ℝ} {p : M} (hp : K.IsSegmentPoint b u p) :
    p = K.lowerEnd b ∧ p = K.upperEnd b := by
  obtain ⟨s, hs, hr, -⟩ := hp
  obtain ⟨ht, he⟩ := K.segmentLength_eq_zero hb h
  have : p = K.lowerEnd b := by
    refine hr.eq D.isGradientLike.1 ?_
    rw [show s = K.lowerTime b from le_antisymm (hs.2.trans ht.ge) hs.1]
    exact (K.reaches_ends hb).1
  exact ⟨this, this.trans he⟩

/-- **The segments at the ends are not landings of trajectories in the complement.** -/
theorem end_ne_witness {l : C.Decomposed} (hl : K.rho l = 1) {u : ℝ} {p w : M} {s : ℝ}
    (hp : K.IsSegmentPoint (l, 0) u p) (h : K.IsWitness w p s)
    (hs : p ∈ S.carrier → K.side (l, 0) = s) : False := by
  have hmem : ((l, (0 : ℝ)) : C.Decomposed × ℝ) ∈ K.endParams := ⟨hl, le_rfl, by norm_num⟩
  obtain ⟨hw, hcase, -⟩ := h
  by_cases hb : K.endPoint l ∈ (𝓡∂ 3).boundary M
  · obtain ⟨r, -, hr, -⟩ := hp
    rw [K.base_of_zero] at hr
    have hreach : ∃ t, CurveReaches D.field w t (K.endPoint l) := by
      rcases hcase with rfl | ⟨σ, t, -, hE, -⟩
      · exact ⟨_, hr.symm⟩
      · exact ⟨_, hE.reaches.trans D.isGradientLike.1 hr.symm⟩
    obtain ⟨t, ht⟩ := hreach
    exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((mem_interior_iff_of_reaches ht (D.abs_height_lt_one_of_interior hw.1)
        (by rw [K.endPoint_height hl]; norm_num)).1 hw.1) hb
  rcases K.base_interior_of_end hl hb with ⟨hsd, hh, hl0⟩ | ⟨hsd, hh, hl0⟩
  · obtain ⟨hlo, hup⟩ := K.segmentPoint_eq_of_length_zero hmem hl0 hp
    rcases K.side_spec hmem with ⟨-, hu, -⟩ | ⟨h', -⟩ | ⟨h', -⟩
    · rcases hcase with rfl | ⟨σ, t, hσ, hE, hside⟩
      · exact hw.2 (hup.symm ▸ hu)
      · have h1 := hsd.symm.trans ((hs (hup ▸ hu)).trans (hside (hup ▸ hu)))
        obtain rfl : σ = 1 := by linarith
        have := hE.height_lt (Or.inl rfl)
        rw [hup, hh] at this
        linarith [(abs_lt.1 (D.abs_height_lt_one_of_interior hw.1)).1]
    all_goals rw [h'] at hsd; norm_num at hsd
  · obtain ⟨hlo, hup⟩ := K.segmentPoint_eq_of_length_zero hmem hl0 hp
    rcases K.side_spec hmem with ⟨h', -⟩ | ⟨-, hu, -⟩ | ⟨h', -⟩
    rotate_left
    · rcases hcase with rfl | ⟨σ, t, hσ, hE, hside⟩
      · exact hw.2 (hlo.symm ▸ hu)
      · have h1 := hsd.symm.trans ((hs (hlo ▸ hu)).trans (hside (hlo ▸ hu)))
        obtain rfl : σ = -1 := by linarith
        have := hE.height_lt (Or.inr rfl)
        rw [hlo, hh] at this
        linarith [(abs_lt.1 (D.abs_height_lt_one_of_interior hw.1)).2]
    all_goals rw [h'] at hsd; norm_num at hsd

/-- **The segments at two ends do not meet.** -/
theorem end_eq {l l' : C.Decomposed} (hl : K.rho l = 1) (hl' : K.rho l' = 1) {u u' : ℝ} {p : M}
    (hp : K.IsSegmentPoint (l, 0) u p) (hp' : K.IsSegmentPoint (l', 0) u' p)
    (hs : p ∈ S.carrier → K.side (l, 0) = K.side (l', 0)) : l = l' := by
  have hmem : ∀ {l}, K.rho l = 1 → ((l, (0 : ℝ)) : C.Decomposed × ℝ) ∈ K.endParams := fun h =>
    ⟨h, le_rfl, by norm_num⟩
  have hw := D.isGradientLike.1
  obtain ⟨r, hrI, hr, -⟩ := hp
  obtain ⟨r', hrI', hr', -⟩ := hp'
  rw [K.base_of_zero] at hr hr'
  obtain ⟨he0, he⟩ := eq_of_reaches_level (K.endPoint_height hl) (K.endPoint_height hl')
    (hr.trans hw hr'.symm)
  obtain rfl : r = r' := by linarith
  have hbase : ∀ {t : ℝ} {y : M}, CurveReaches D.field (K.base (l', 0)) t y →
      CurveReaches D.field (K.base (l, 0)) t y := fun {t y} h => by
    rw [K.base_of_zero, he]
    rwa [K.base_of_zero] at h
  have hsd : K.side (l, 0) = K.side (l', 0) := by
    by_cases hS : p ∈ S.carrier
    · exact hs hS
    obtain ⟨h0, h1, -⟩ := K.reaches_ends (hmem hl)
    obtain ⟨h0', h1', -⟩ := K.reaches_ends (hmem hl')
    have hno : ∀ {t : ℝ} {y : M}, y ∈ S.carrier → CurveReaches D.field (K.base (l, 0)) t y →
        r ≠ t := fun {t y} hy ht he' => hS <| by
      rw [K.base_of_zero] at ht
      rw [hr.eq hw (he' ▸ ht)]
      exact hy
    rcases K.side_spec (hmem hl) with ⟨e1, hu, -⟩ | ⟨e1, hlo, -⟩ | ⟨e1, -, -, hn⟩ <;>
      rcases K.side_spec (hmem hl') with ⟨e2, hu', -⟩ | ⟨e2, hlo', -⟩ | ⟨e2, -, -, hn'⟩ <;>
      rw [e1, e2]
    · exfalso
      exact hno hu h1 (le_antisymm hrI.2
        ((K.adapted.crossing_unique hu hlo' h1 (hbase h0')).1.trans_le hrI'.1))
    · exact (hn' _ _ (by rw [K.base_of_zero, ← he]; rwa [K.base_of_zero] at h1) hu).elim
    · exfalso
      exact hno hlo h0 (le_antisymm
        (hrI'.2.trans_eq (K.adapted.crossing_unique hu' hlo (hbase h1') h0).1) hrI.1)
    · exact (hn' _ _ (by rw [K.base_of_zero, ← he]; rwa [K.base_of_zero] at h0) hlo).elim
    · exact (hn _ _ (hbase h1') hu').elim
    · exact (hn _ _ (hbase h0') hlo').elim
  refine K.isEndFunction.eq_of_end_eq l l' hl hl' he ?_
  have key : ∀ l, (∀ᶠ r in 𝓝[>] (0 : ℝ), K.line l r ∈ D.firstSheet C) ↔ K.side (l, 0) = -1 := by
    intro l
    rw [side, if_neg (lt_irrefl _)]
    by_cases h : ∀ᶠ r in 𝓝[>] (0 : ℝ), K.line l r ∈ D.firstSheet C
    · simp [h]
    · rw [if_neg h]
      refine iff_of_false h ?_
      split_ifs <;> norm_num
  rw [key, key, hsd]

/-- **The target height increases along a trajectory.** -/
theorem targetHeight_lt {x x' : M} (hx : x ∈ K.region) (hx' : x' ∈ K.region)
    (hR : K.radius x' = K.radius x) (hR4 : 1 / 4 ≤ K.radius x) (hh : D.height x < D.height x')
    (hlev : K.level x < K.level x')
    (hexit : ∀ σ, σ = 1 ∨ σ = -1 → K.outerShare σ x ≠ 0 ∨ K.outerShare σ x' ≠ 0 →
      (exitTime D S σ x).2 = (exitTime D S σ x').2 ∧
        σ * D.height x' < σ * D.height (exitTime D S σ x').2 ∧
        σ * D.height x < σ * D.height (exitTime D S σ x).2) :
    K.targetHeight x < K.targetHeight x' := by
  have hR4' : 1 / 4 ≤ K.radius x' := hR ▸ hR4
  have hE : K.edgeLevel x' = K.edgeLevel x := by rw [edgeLevel, edgeLevel, hR]
  have hd : 0 < K.edgeLevel x - 1 / 4 := by linarith [K.half_le_edgeLevel hx hR4]
  set f := D.height (exitTime D S 1 x).2
  set g := D.height (exitTime D S (-1) x).2
  set P := K.outerShare 1 x
  set P' := K.outerShare 1 x'
  set N := K.outerShare (-1) x
  set N' := K.outerShare (-1) x'
  have hP : P ∈ Icc (0 : ℝ) 1 := K.outerShare_mem (σ := 1) (Or.inl rfl) hx hR4
  have hP' : P' ∈ Icc (0 : ℝ) 1 := K.outerShare_mem (σ := 1) (Or.inl rfl) hx' hR4'
  have hN : N ∈ Icc (0 : ℝ) 1 := K.outerShare_mem (σ := -1) (Or.inr rfl) hx hR4
  have hN' : N' ∈ Icc (0 : ℝ) 1 := K.outerShare_mem (σ := -1) (Or.inr rfl) hx' hR4'
  have hPle : P ≤ P' := by
    simp only [P, P', outerShare, hE]
    exact max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) hd.le)
  have hNle : N' ≤ N := by
    simp only [N, N', outerShare, hE]
    exact max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) hd.le)
  have e1 : K.targetHeight x = D.height x * (1 - P - N) + f * P + g * N := by
    rw [targetHeight]; ring
  have e2 : K.targetHeight x' = D.height x' * (1 - P' - N') + f * P' + g * N' := by
    rw [targetHeight]
    have hA : D.height (exitTime D S 1 x').2 * P' = f * P' := by
      by_cases h : P' = 0
      · rw [h, mul_zero, mul_zero]
      · rw [← (hexit 1 (Or.inl rfl) (Or.inr h)).1]
    have hB : D.height (exitTime D S (-1) x').2 * N' = g * N' := by
      by_cases h : N' = 0
      · rw [h, mul_zero, mul_zero]
      · rw [← (hexit (-1) (Or.inr rfl) (Or.inr h)).1]
    linear_combination hA + hB
  have hdiff : K.targetHeight x' - K.targetHeight x = (D.height x' - D.height x) * (1 - P' - N') +
      (f - D.height x) * (P' - P) + (g - D.height x) * (N' - N) := by
    rw [e1, e2]; ring
  have t2 : 0 ≤ (f - D.height x) * (P' - P) := by
    rcases hPle.eq_or_lt with h | h
    · rw [h, sub_self, mul_zero]
    · exact mul_nonneg (by linarith [(hexit 1 (Or.inl rfl) (Or.inr (by linarith [hP.1]))).2.2])
        (by linarith)
  have t3 : 0 ≤ (g - D.height x) * (N' - N) := by
    rcases hNle.eq_or_lt with h | h
    · rw [h, sub_self, mul_zero]
    · exact mul_nonneg_of_nonpos_of_nonpos
        (by linarith [(hexit (-1) (Or.inr rfl) (Or.inl (by linarith [hN'.1]))).2.2]) (by linarith)
  have hb := abs_le.1 (K.abs_level_le hx)
  have hb' := abs_le.1 (K.abs_level_le hx')
  rcases eq_or_lt_of_le hP'.2 with hP1 | hP1
  · -- at the edge above
    have hx'lev : 1 / 4 ≤ 1 * K.level x' := by
      by_contra hlt
      rw [show P' = 0 from K.outerShare_eq_zero hx' hR4' (le_of_not_ge hlt)] at hP1
      norm_num at hP1
    have hN0 : N' = 0 := K.outerShare_eq_zero hx' hR4' (by linarith)
    have hPlt : P < P' := by
      rcases le_or_gt (K.level x) (1 / 4) with h | h
      · rw [show P = 0 from K.outerShare_eq_zero hx hR4 (by linarith), hP1]
        exact one_pos
      · rw [show P = _ from K.outerShare_eq hx hR4 (σ := 1) (by linarith),
          show P' = _ from K.outerShare_eq hx' hR4' (σ := 1) hx'lev, hE]
        exact div_lt_div_of_pos_right (by linarith) hd
    have := mul_pos (show 0 < f - D.height x by
      linarith [(hexit 1 (Or.inl rfl) (Or.inr (by linarith : P' ≠ 0))).2.2]) (sub_pos.2 hPlt)
    rw [hP1, hN0, show (1 : ℝ) - 1 - 0 = 0 by ring, mul_zero] at hdiff
    rw [hP1] at this
    rw [hN0] at t3
    linarith
  rcases eq_or_lt_of_le hN'.2 with hN1 | hN1
  · exfalso
    have hlow : 1 / 4 ≤ -1 * K.level x' := by
      by_contra hlt
      rw [show N' = 0 from K.outerShare_eq_zero hx' hR4' (le_of_not_ge hlt)] at hN1
      norm_num at hN1
    rw [show N' = _ from K.outerShare_eq hx' hR4' hlow,
      div_eq_one_iff_eq (by rw [hE]; exact hd.ne')] at hN1
    linarith [hb.1, hb'.1, hE]
  · have h1 : 0 < 1 - P' - N' := by
      rcases le_total (K.level x') 0 with h | h
      · rw [show P' = 0 from K.outerShare_eq_zero hx' hR4' (by linarith)]
        linarith
      · rw [show N' = 0 from K.outerShare_eq_zero hx' hR4' (by linarith)]
        linarith
    linarith [mul_pos (sub_pos.2 hh) h1]

end CutData

end FarFloer.Sutured

end
