/-
The cut map near the ends.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.CornerShape
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.OuterMap

/-!
# The cut map near the ends

Where the function on the pieces is at most `1/2` a point of the region is on a piece over a line of
the end function.  Down to a radius `c` it stays on the segment of its piece, moved linearly in the
level near `c` and as away from the ends near `1/2`; below `c` the corner change of coordinates
opens the least radius into the segment at the end of the line.

## Main definitions and results

* `FarFloer.Sutured.CutData.innerParam`, `FarFloer.Sutured.CutData.innerShare`
* `FarFloer.Sutured.CutData.continuousOn_innerMap`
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

/-- The points of the complement near the ends. -/
def innerSet : Set M := {x | x ∈ (𝓡∂ 3).interior M \ S.carrier ∧ K.radius x ≤ 1 / 2}

open Classical in
/-- The point of the decomposed surface under a point. -/
def pieceAt (x : M) : C.Decomposed :=
  if h : ∃ z t, D.IsOnPiece C S z t x then h.choose
  else K.line (C.liftA (C.intoPieceA C.nonempty_outside.choose)) 1

theorem pieceAt_eq {z : C.Decomposed} {t : ℝ} {x : M} (h : D.IsOnPiece C S z t x) :
    K.pieceAt x = z := by
  have hex : ∃ z t, D.IsOnPiece C S z t x := ⟨z, t, h⟩
  rw [pieceAt, dif_pos hex]
  obtain ⟨t', ht'⟩ := hex.choose_spec
  exact (K.adapted.piece_unique ht' h).1

/-- The point of the line through a point, at distance one from its end. -/
def lineEnd (x : M) : C.Decomposed := K.line (K.pieceAt x) 1

/-- A point near the ends as a point of a line. -/
def pieceParam (x : M) : C.Decomposed × ℝ := (K.lineEnd x, K.radius x)

theorem exists_onPiece {x : M} (hx : x ∈ K.innerSet) :
    ∃ t, D.IsOnPiece C S (K.pieceAt x) t x ∧ K.rho (K.pieceAt x) = K.radius x := by
  obtain ⟨z, t, h⟩ : ∃ z t, D.IsOnPiece C S z t x := by
    by_contra hno
    push Not at hno
    linarith [K.isCutModel.eq_one x hx.1 hno, hx.2]
  rw [K.pieceAt_eq h]
  refine ⟨t, h, (K.isCutModel.eq_end z t x h (le_of_not_gt fun hlt => ?_)).symm⟩
  linarith [K.isCutModel.half_lt z t x h hlt, hx.2]

theorem rho_lt_two {x : M} (hx : x ∈ K.innerSet) : K.rho (K.pieceAt x) < 2 := by
  obtain ⟨t, -, h⟩ := K.exists_onPiece hx
  linarith [hx.2]

theorem rho_lineEnd {x : M} (hx : x ∈ K.innerSet) : K.rho (K.lineEnd x) = 1 :=
  K.isEndFunction.apply_line _ (K.rho_lt_two hx) 1 ⟨one_pos, one_lt_two⟩

theorem pieceParam_mem {x : M} (hx : x ∈ K.innerSet) : K.pieceParam x ∈ K.lineParams :=
  ⟨K.rho_lineEnd hx, (K.isCutModel.mem_Ioc x hx.1).1, hx.2⟩

theorem lineAt_pieceParam {x : M} (hx : x ∈ K.innerSet) :
    K.lineAt (K.pieceParam x) = K.pieceAt x := by
  obtain ⟨t, -, hρ⟩ := K.exists_onPiece hx
  have h2 := K.rho_lt_two hx
  show K.line (K.line (K.pieceAt x) 1) (K.radius x) = _
  rw [K.isEndFunction.line_line _ h2 1 ⟨one_pos, one_lt_two⟩ _
    ⟨(K.isCutModel.mem_Ioc x hx.1).1, by linarith [hx.2]⟩, ← hρ, K.isEndFunction.line_self _ h2]

/-- The exits of a point near the ends are the ends of its segment. -/
theorem exits_pieceParam {x : M} (hx : x ∈ K.innerSet) :
    ∃ t, D.IsOnPiece C S (K.pieceAt x) t x ∧
      IsExit D S (-1) x (K.lowerTime (K.pieceParam x) - t) (K.lowerEnd (K.pieceParam x)) ∧
      IsExit D S 1 x (K.upperTime (K.pieceParam x) - t) (K.upperEnd (K.pieceParam x)) := by
  obtain ⟨t, ht, -⟩ := K.exists_onPiece hx
  have h := K.isSegment_endTimes (K.pieceParam_mem hx)
  rw [K.lineAt_pieceParam hx] at h
  exact ⟨t, ht, (h.exit t x ht).1, (h.exit t x ht).2⟩

theorem height_exitTime {x : M} (hx : x ∈ K.innerSet) :
    (exitTime D S 1 x).2 = K.upperEnd (K.pieceParam x) ∧
      (exitTime D S (-1) x).2 = K.lowerEnd (K.pieceParam x) := by
  obtain ⟨t, -, h0, h1⟩ := K.exits_pieceParam hx
  rw [h1.exitTime_eq (Or.inl rfl), h0.exitTime_eq (Or.inr rfl)]
  exact ⟨rfl, rfl⟩

theorem height_mem_Ioo {x : M} (hx : x ∈ K.innerSet) :
    D.height x ∈ Ioo (D.height (K.lowerEnd (K.pieceParam x)))
      (D.height (K.upperEnd (K.pieceParam x))) := by
  obtain ⟨t, -, h0, h1⟩ := K.exits_pieceParam hx
  have := h0.height_lt (Or.inr rfl)
  have := h1.height_lt (Or.inl rfl)
  constructor <;> linarith

theorem continuousOn_pieceAt : ContinuousOn K.pieceAt K.innerSet := by
  intro x hx
  obtain ⟨t, ht, -⟩ := K.exists_onPiece hx
  obtain ⟨π, τ, hπ, -, -, -, hev⟩ := K.adapted.exists_local_piece ht
  exact (hπ.continuousAt.congr (hev.mono fun y hy => (K.pieceAt_eq hy).symm)).continuousWithinAt

theorem continuousOn_lineEnd : ContinuousOn K.lineEnd K.innerSet :=
  K.continuousOn_lineAt.comp (K.continuousOn_pieceAt.prodMk continuousOn_const) fun _ hx =>
    ⟨K.rho_lt_two hx, show (0 : ℝ) < 1 from one_pos, show (1 : ℝ) < 2 from one_lt_two⟩

theorem continuousOn_pieceParam : ContinuousOn K.pieceParam K.innerSet :=
  K.continuousOn_lineEnd.prodMk (K.isCutModel.continuousOn_piece.mono fun _ hx => hx.1)

/-- How far a point is towards the least radius. -/
def cornerDepth (c : ℝ) (x : M) : ℝ := (c - K.radius x) / (c - K.width)

/-- The level of a point relative to the edge, shrunk towards the least radius. -/
def cornerLevel (c : ℝ) (x : M) : ℝ := (1 - K.cornerDepth c x) * (K.level x / K.edgeLevel x)

/-- The length of the segment at the end of the line of a point. -/
def endLength (x : M) : ℝ := K.segmentLength (K.lineEnd x, 0)

/-- The weight of the linear position. -/
def linearWeight (x : M) : ℝ := min 1 (max 0 (2 - 4 * K.radius x))

/-- The position of a point on its own segment. -/
def ownShare (x : M) : ℝ :=
  K.linearWeight x * ((1 + K.level x / K.edgeLevel x) / 2) + (1 - K.linearWeight x) *
    ((K.targetHeight x - D.height (K.lowerEnd (K.pieceParam x))) / K.segmentLength (K.pieceParam x))

/-- The point of a line to which a point near the ends is moved. -/
def innerParam (c : ℝ) (x : M) : C.Decomposed × ℝ :=
  (K.lineEnd x, if K.radius x ≤ c then
    cornerRadius c (K.endLength x) (K.cornerDepth c x) (K.cornerLevel c x) else K.radius x)

/-- The position on that segment. -/
def innerShare (c : ℝ) (x : M) : ℝ :=
  if K.radius x ≤ c then
    cornerPos c (K.endLength x) (K.cornerDepth c x) (K.cornerLevel c x) else K.ownShare x

variable {c : ℝ} {x : M}

theorem endLength_nonneg (hx : x ∈ K.innerSet) : 0 ≤ K.endLength x :=
  K.segmentLength_nonneg ⟨K.rho_lineEnd hx, le_rfl, by norm_num⟩

theorem abs_div_edgeLevel_le (hx : x ∈ K.region) : |K.level x / K.edgeLevel x| ≤ 1 := by
  have h := K.abs_level_le hx
  rw [abs_div, abs_of_nonneg (show 0 ≤ K.edgeLevel x from le_trans (abs_nonneg _) h)]
  exact div_le_one_of_le₀ h (le_trans (abs_nonneg _) h)

theorem cornerDepth_mem (hc : K.width < c) (hx : x ∈ K.region) (hR : K.radius x ≤ c) :
    K.cornerDepth c x ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by
    linarith [(K.radius_mem hx).1])⟩

theorem corner_le (hc : K.width < c) (hx : x ∈ K.region) (hR : K.radius x ≤ c) :
    K.cornerDepth c x + |K.cornerLevel c x| ≤ 1 := by
  have hq := K.cornerDepth_mem hc hx hR
  rw [cornerLevel, abs_mul, abs_of_nonneg (by linarith [hq.2] : 0 ≤ 1 - K.cornerDepth c x)]
  linarith [mul_le_of_le_one_right (by linarith [hq.2] : 0 ≤ 1 - K.cornerDepth c x)
    (K.abs_div_edgeLevel_le hx)]

theorem linearWeight_mem : K.linearWeight x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem linearWeight_eq_one (h : K.radius x ≤ 1 / 4) : K.linearWeight x = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

theorem linearWeight_eq_zero (h : K.radius x = 1 / 2) : K.linearWeight x = 0 := by
  rw [linearWeight, h]
  norm_num

/-- The target height is on the segment. -/
theorem targetHeight_mem (hx : x ∈ K.region) (hI : x ∈ K.innerSet) (hR : 1 / 4 ≤ K.radius x) :
    K.targetHeight x ∈ Icc (D.height (K.lowerEnd (K.pieceParam x)))
      (D.height (K.upperEnd (K.pieceParam x))) := by
  have hh := K.height_mem_Ioo hI
  obtain ⟨e1, e0⟩ := K.height_exitTime hI
  rcases le_total (1 / 4) (K.level x) with h | h
  · rw [K.targetHeight_eq (Or.inl rfl) hx hR (by linarith), e1]
    have hs := K.outerShare_mem (σ := 1) (Or.inl rfl) hx hR
    constructor <;> nlinarith [hh.1, hh.2, hs.1, hs.2]
  rcases le_total (K.level x) (-(1 / 4)) with h' | h'
  · rw [K.targetHeight_eq (Or.inr rfl) hx hR (by linarith), e0]
    have hs := K.outerShare_mem (σ := -1) (Or.inr rfl) hx hR
    constructor <;> nlinarith [hh.1, hh.2, hs.1, hs.2]
  · rw [K.targetHeight_eq_height hx hR (abs_le.2 ⟨h', h⟩)]
    exact ⟨hh.1.le, hh.2.le⟩

theorem ownShare_mem (hx : x ∈ K.region) (hI : x ∈ K.innerSet) :
    K.ownShare x ∈ Icc (0 : ℝ) 1 := by
  have hw := K.linearWeight_mem (x := x)
  have ha := abs_le.1 (K.abs_div_edgeLevel_le hx)
  rcases le_total (K.radius x) (1 / 4) with h | h
  · rw [ownShare, K.linearWeight_eq_one h]
    constructor <;> linarith [ha.1, ha.2]
  · have ht := K.targetHeight_mem hx hI h
    have hpos := K.segmentLength_pos_of_pos (K.pieceParam_mem hI)
    set v := (K.targetHeight x - D.height (K.lowerEnd (K.pieceParam x))) /
      K.segmentLength (K.pieceParam x)
    have hv : 0 ≤ v ∧ v ≤ 1 := ⟨div_nonneg (by linarith [ht.1]) hpos.le,
      (div_le_one hpos).2 (by rw [segmentLength]; linarith [ht.2])⟩
    rw [ownShare]
    constructor
    · have := mul_nonneg hw.1 (show 0 ≤ (1 + K.level x / K.edgeLevel x) / 2 by linarith [ha.1])
      have := mul_nonneg (show 0 ≤ 1 - K.linearWeight x by linarith [hw.2]) hv.1
      linarith
    · have := mul_le_of_le_one_right hw.1
        (show (1 + K.level x / K.edgeLevel x) / 2 ≤ 1 by linarith [ha.2])
      have := mul_le_of_le_one_right (show 0 ≤ 1 - K.linearWeight x by linarith [hw.2]) hv.2
      linarith

theorem inner_mem (hc : K.width < c) (hc4 : c ≤ 1 / 4) (hx : x ∈ K.region) (hI : x ∈ K.innerSet) :
    K.innerParam c x ∈ K.endParams ∧ K.innerShare c x ∈ Icc (0 : ℝ) 1 := by
  have hc0 : 0 < c := lt_trans K.isCutModel.delta_mem.1 hc
  by_cases hR : K.radius x ≤ c
  · have h1 := cornerRadius_mem hc0 (K.endLength_nonneg hI) (K.cornerDepth_mem hc hx hR).1
      (K.corner_le hc hx hR)
    rw [innerParam, innerShare, if_pos hR, if_pos hR]
    exact ⟨⟨K.rho_lineEnd hI, h1.1, by linarith [h1.2]⟩, cornerPos_mem hc0 (K.endLength_nonneg hI)
      (K.cornerDepth_mem hc hx hR).1 (K.corner_le hc hx hR)⟩
  · rw [innerParam, innerShare, if_neg hR, if_neg hR]
    exact ⟨K.lineParams_subset_endParams (K.pieceParam_mem hI), K.ownShare_mem hx hI⟩

theorem isClosed_inner : IsClosed (K.region ∩ {x | K.radius x ≤ 1 / 2}) :=
  (K.isCutModel.continuousOn_piece.mono fun _ hx => hx.1).preimage_isClosed_of_isClosed
    K.isCompact_region.isClosed isClosed_Iic

theorem continuousOn_cornerLevel (hc : K.width < c) :
    ContinuousOn (K.cornerLevel c) (K.region ∩ {x | K.radius x ≤ c}) := by
  have hRc : ContinuousOn K.radius K.region := K.isCutModel.continuousOn_piece.mono fun _ hx => hx.1
  have hq : ContinuousOn (K.cornerDepth c) K.region := (continuousOn_const.sub hRc).div_const _
  intro x hx
  rcases (K.radius_mem hx.1).1.eq_or_lt with hδ | hδ
  · have hq1 : K.cornerDepth c x = 1 := by rw [cornerDepth, ← hδ, div_self (by linarith)]
    have h0 : K.cornerLevel c x = 0 := by rw [cornerLevel, hq1]; ring
    rw [ContinuousWithinAt, h0]
    refine squeeze_zero_norm' (a := fun y => 1 - K.cornerDepth c y)
      (eventually_nhdsWithin_of_forall fun y hy => ?_) ?_
    · rw [Real.norm_eq_abs]
      linarith [K.corner_le hc hy.1 hy.2]
    · have := ((hq x hx.1).mono (inter_subset_left (t := {x | K.radius x ≤ c}))).tendsto.const_sub 1
      rwa [hq1, sub_self] at this
  · have hpos : 0 < K.edgeLevel x := by
      have h0 : profileHeight K.width K.profile K.width = 0 := K.isBandProfile.profileHeight_delta
      rw [edgeLevel, ← h0]
      exact K.isBandProfile.strictMonoOn_profileHeight
        ⟨le_rfl, by linarith [K.isCutModel.delta_mem.2]⟩ (K.radius_mem hx.1) hδ
    exact (((continuousOn_const.sub hq) x hx.1).mul ((K.continuousOn_level x hx.1).div
      (K.continuousOn_edgeLevel x hx.1) hpos.ne')).mono inter_subset_left

theorem continuousOn_ownShare (hc : K.width < c) :
    ContinuousOn K.ownShare (K.region ∩ {x | c ≤ K.radius x} ∩ {x | K.radius x ≤ 1 / 2}) := by
  set T := K.region ∩ {x | c ≤ K.radius x} ∩ {x | K.radius x ≤ 1 / 2}
  have hTI : ∀ x ∈ T, x ∈ K.innerSet := fun x hx => ⟨hx.1.1.1, hx.2⟩
  have hRc : ContinuousOn K.radius T := K.isCutModel.continuousOn_piece.mono fun _ hx => hx.1.1.1
  have hw : ContinuousOn K.linearWeight T :=
    continuousOn_const.inf (continuousOn_const.sup (continuousOn_const.sub
      (continuousOn_const.mul hRc)))
  have hpos : ∀ x ∈ T, K.edgeLevel x ≠ 0 := fun x hx => by
    rw [edgeLevel, ← K.isBandProfile.profileHeight_delta]
    exact (K.isBandProfile.strictMonoOn_profileHeight
      ⟨le_rfl, by linarith [K.isCutModel.delta_mem.2]⟩ (K.radius_mem hx.1.1)
      (lt_of_lt_of_le hc hx.1.2)).ne'
  have hlin : ContinuousOn (fun x => (1 + K.level x / K.edgeLevel x) / 2) T :=
    (continuousOn_const.add ((K.continuousOn_level.mono fun x hx => hx.1.1).div
      (K.continuousOn_edgeLevel.mono fun x hx => hx.1.1) hpos)).div_const 2
  set T₁ := T ∩ {x | K.radius x ≤ 1 / 4}
  set T₂ := T ∩ {x | 1 / 4 ≤ K.radius x}
  have hT : IsClosed T := by
    have e : T = K.region ∩ K.radius ⁻¹' Icc c (1 / 2) := by
      ext x
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    rw [e]
    exact (K.isCutModel.continuousOn_piece.mono fun x hx => hx.1).preimage_isClosed_of_isClosed
      K.isCompact_region.isClosed isClosed_Icc
  rw [show T = T₁ ∪ T₂ by
    ext x
    exact ⟨fun h => (le_total (K.radius x) (1 / 4)).imp (⟨h, ·⟩) (⟨h, ·⟩),
      fun h => h.elim And.left And.left⟩]
  refine ContinuousOn.union_of_isClosed ((hlin.mono inter_subset_left).congr fun x hx => ?_) ?_
    (hRc.preimage_isClosed_of_isClosed hT isClosed_Iic)
    (hRc.preimage_isClosed_of_isClosed hT isClosed_Ici)
  · rw [ownShare, K.linearWeight_eq_one hx.2]
    ring
  have hsub : ∀ x ∈ T₂, x ∈ K.region ∩ {x | 1 / 4 ≤ K.radius x} := fun x hx => ⟨hx.1.1.1, hx.2⟩
  have hf := D.isGradientLike.2.1.continuous
  have hex : ∀ σ, σ = 1 ∨ σ = -1 → ∀ x ∈ T₂, ∃ t y, IsExit D S σ x t y := fun σ hσ x hx => by
    obtain ⟨t, -, h0, h1⟩ := K.exits_pieceParam (hTI x hx.1)
    rcases hσ with rfl | rfl
    exacts [⟨_, _, h1⟩, ⟨_, _, h0⟩]
  have htar : ContinuousOn K.targetHeight T₂ := by
    have hterm : ∀ σ, σ = 1 ∨ σ = -1 → ContinuousOn
        (fun x => (D.height (exitTime D S σ x).2 - D.height x) * K.outerShare σ x) T₂ := fun σ hσ =>
      ((hf.comp_continuousOn (continuousOn_exitTime K.adapted hσ (hex σ hσ)).snd).sub
        hf.continuousOn).mul ((K.continuousOn_outerShare σ).mono hsub)
    exact (hf.continuousOn.add (hterm 1 (Or.inl rfl))).add (hterm (-1) (Or.inr rfl))
  have hp : ContinuousOn K.pieceParam T₂ := K.continuousOn_pieceParam.mono fun x hx => hTI x hx.1
  have hmaps : MapsTo K.pieceParam T₂ K.endParams := fun x hx =>
    K.lineParams_subset_endParams (K.pieceParam_mem (hTI x hx.1))
  exact ((hw.mul hlin).mono inter_subset_left).add
    (((continuousOn_const.sub hw).mono inter_subset_left).mul
      ((htar.sub (hf.comp_continuousOn (K.continuousOn_ends.2.2.1.comp hp hmaps))).div
        (K.continuousOn_segmentLength.comp hp hmaps) fun x hx =>
          (K.segmentLength_pos_of_pos (K.pieceParam_mem (hTI x hx.1))).ne'))

/-- At the corner radius the two formulas agree. -/
theorem inner_of_radius_eq (hc : K.width < c) (hc4 : c ≤ 1 / 4) (hI : x ∈ K.innerSet)
    (he : K.radius x = c) :
    K.innerParam c x = K.pieceParam x ∧ K.innerShare c x = K.ownShare x := by
  have hc0 : 0 < c := lt_trans K.isCutModel.delta_mem.1 hc
  have hq : K.cornerDepth c x = 0 := by rw [cornerDepth, he, sub_self, zero_div]
  obtain ⟨h1, h2⟩ := corner_of_zero (X := K.cornerLevel c x) hc0 (K.endLength_nonneg hI) hq
  rw [innerParam, innerShare, if_pos he.le, if_pos he.le, h1, h2, pieceParam, he, ownShare,
    K.linearWeight_eq_one (by linarith), cornerLevel, hq]
  exact ⟨rfl, by ring⟩

/-- **The map near the ends is continuous.** -/
theorem continuousOn_innerMap (hc : K.width < c) (hc4 : c ≤ 1 / 4)
    {Q : (C.Decomposed × ℝ) × ℝ → M} (hQc : ContinuousOn Q (K.endParams ×ˢ Icc 0 1))
    {G : M → M} (hQ : ∀ b ∈ K.endParams, ∀ u ∈ Icc (0 : ℝ) 1, ∃ p, K.IsSegmentPoint b u p ∧
      Q (b, u) = S.extendAcross G (K.side b) p) :
    ContinuousOn (fun x => Q (K.innerParam c x, K.innerShare c x))
      (K.region ∩ {x | K.radius x ≤ 1 / 2}) := by
  have hc0 : 0 < c := lt_trans K.isCutModel.delta_mem.1 hc
  have hRc : ContinuousOn K.radius K.region := K.isCutModel.continuousOn_piece.mono fun _ hx => hx.1
  set T₁ := K.region ∩ {x | K.radius x ≤ c}
  set T₂ := K.region ∩ {x | c ≤ K.radius x} ∩ {x | K.radius x ≤ 1 / 2}
  rw [show K.region ∩ {x | K.radius x ≤ 1 / 2} = T₁ ∪ T₂ by
    ext x
    constructor
    · intro h
      exact (le_total (K.radius x) c).imp (fun h' => ⟨h.1, h'⟩) fun h' => ⟨⟨h.1, h'⟩, h.2⟩
    · rintro (h | h)
      · exact ⟨h.1, show K.radius x ≤ 1 / 2 by linarith [show K.radius x ≤ c from h.2]⟩
      · exact ⟨h.1.1, h.2⟩]
  have hI₁ : ∀ x ∈ T₁, x ∈ K.innerSet := fun x hx =>
    ⟨hx.1.1, by linarith [show K.radius x ≤ c from hx.2]⟩
  have hI₂ : ∀ x ∈ T₂, x ∈ K.innerSet := fun x hx => ⟨hx.1.1.1, hx.2⟩
  refine ContinuousOn.union_of_isClosed ?_ ?_
    (hRc.preimage_isClosed_of_isClosed K.isCompact_region.isClosed isClosed_Iic) ?_
  rotate_left
  · refine (hQc.comp (((K.continuousOn_pieceParam.mono hI₂).prodMk (K.continuousOn_ownShare hc)))
      fun x hx => ⟨K.lineParams_subset_endParams (K.pieceParam_mem (hI₂ x hx)),
        K.ownShare_mem hx.1.1 (hI₂ x hx)⟩).congr fun x hx => ?_
    rcases (show c ≤ K.radius x from hx.1.2).eq_or_lt with he | hlt
    · rw [(K.inner_of_radius_eq hc hc4 (hI₂ x hx) he.symm).1,
        (K.inner_of_radius_eq hc hc4 (hI₂ x hx) he.symm).2]
      rfl
    · simp only [innerParam, innerShare, if_neg (not_le.2 hlt)]
      rfl
  · have e : T₂ = K.region ∩ K.radius ⁻¹' Icc c (1 / 2) := by
      ext x
      exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    rw [e]
    exact hRc.preimage_isClosed_of_isClosed K.isCompact_region.isClosed isClosed_Icc
  intro x hx
  set r : M → ℝ := fun y =>
    cornerRadius c (K.endLength y) (K.cornerDepth c y) (K.cornerLevel c y) with hr
  have hlen : ContinuousOn K.endLength T₁ :=
    K.continuousOn_segmentLength.comp ((K.continuousOn_lineEnd.mono hI₁).prodMk continuousOn_const)
      fun y hy => ⟨K.rho_lineEnd (hI₁ y hy), le_rfl, by norm_num⟩
  have hX : ContinuousOn (K.cornerLevel c) T₁ := K.continuousOn_cornerLevel hc
  have hq : ContinuousOn (K.cornerDepth c) T₁ :=
    (continuousOn_const.sub (hRc.mono inter_subset_left)).div_const _
  have hrc : ContinuousOn r T₁ :=
    continuousOn_const.mul (continuousOn_const.sub (hq.div
      ((continuousOn_const.sub hX.abs).sup (continuousOn_const.div (continuousOn_const.add hlen)
        fun y hy => (add_pos_of_pos_of_nonneg hc0 (K.endLength_nonneg (hI₁ y hy))).ne'))
      fun y hy => (corner_max_pos hc0 (K.endLength_nonneg (hI₁ y hy))).ne'))
  have hpar : ContinuousWithinAt (fun y => (K.lineEnd y, r y)) T₁ x :=
    ((K.continuousOn_lineEnd.mono hI₁) x hx).prodMk (hrc x hx)
  have hev : ∀ᶠ y in 𝓝[T₁] x, (K.lineEnd y, r y) = K.innerParam c y ∧
      cornerPos c (K.endLength y) (K.cornerDepth c y) (K.cornerLevel c y) = K.innerShare c y ∧
      (K.innerParam c y, K.innerShare c y) ∈ K.endParams ×ˢ Icc (0 : ℝ) 1 :=
    eventually_nhdsWithin_of_forall fun y hy => by
      refine ⟨?_, ?_, K.inner_mem hc hc4 hy.1 (hI₁ y hy)⟩
      · rw [innerParam, if_pos (show K.radius y ≤ c from hy.2)]
      · rw [innerShare, if_pos (show K.radius y ≤ c from hy.2)]
  obtain ⟨hp0, hu0⟩ := K.inner_mem hc hc4 hx.1 (hI₁ x hx)
  have he0 : (K.lineEnd x, r x) = K.innerParam c x := by
    rw [innerParam, if_pos (show K.radius x ≤ c from hx.2)]
  have hu0' : cornerPos c (K.endLength x) (K.cornerDepth c x) (K.cornerLevel c x) =
      K.innerShare c x := by rw [innerShare, if_pos (show K.radius x ≤ c from hx.2)]
  have hlim : Tendsto (K.innerParam c) (𝓝[T₁] x) (𝓝 (K.innerParam c x)) := by
    rw [← he0]
    exact hpar.tendsto.congr' (hev.mono fun y hy => hy.1)
  rcases (add_nonneg (K.endLength_nonneg (hI₁ x hx)) (show 0 ≤ r x from
    (cornerRadius_mem hc0 (K.endLength_nonneg (hI₁ x hx)) (K.cornerDepth_mem hc hx.1 hx.2).1
      (K.corner_le hc hx.1 hx.2)).1)).eq_or_lt with hdeg | hpos
  · -- at a segment that is a point
    have hr0 : r x = 0 := by
      linarith [K.endLength_nonneg (hI₁ x hx), (cornerRadius_mem hc0
        (K.endLength_nonneg (hI₁ x hx)) (K.cornerDepth_mem hc hx.1 hx.2).1
          (K.corner_le hc hx.1 hx.2)).1]
    have hl0 : K.segmentLength (K.innerParam c x) = 0 := by
      rw [← he0, hr0]
      show K.endLength x = 0
      linarith
    refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
    obtain ⟨u, hu, hul⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds
      (g.map (K.innerShare c)) (le_principal_iff.2 (hg (hev.mono fun y hy => hy.2.2.2)))
    have h1 : Tendsto (fun y => (K.innerParam c y, K.innerShare c y)) g
        (𝓝[K.endParams ×ˢ Icc 0 1] (K.innerParam c x, u)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hlim.mono_left hg).prodMk_nhds hul,
        hg (hev.mono fun y hy => hy.2.2)⟩
    have h2 := (hQc (K.innerParam c x, u) ⟨hp0, hu⟩).tendsto.comp h1
    rw [K.segmentMap_eq_of_length_zero hQ hp0 hl0 hu,
      ← K.segmentMap_eq_of_length_zero hQ hp0 hl0 hu0] at h2
    exact h2
  · have hposw : ContinuousWithinAt
        (fun y => cornerPos c (K.endLength y) (K.cornerDepth c y) (K.cornerLevel c y)) T₁ x :=
      continuousWithinAt_const.add (((hX x hx).mul (continuousWithinAt_const.add (hlen x hx))).div
        (continuousWithinAt_const.mul ((hlen x hx).add (hrc x hx)))
        (mul_ne_zero two_ne_zero hpos.ne'))
    have hul : Tendsto (K.innerShare c) (𝓝[T₁] x) (𝓝 (K.innerShare c x)) := by
      rw [← hu0']
      exact hposw.tendsto.congr' (hev.mono fun y hy => hy.2.1)
    exact (hQc _ ⟨hp0, hu0⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim.prodMk_nhds hul, hev.mono fun y hy => hy.2.2⟩)

end CutData

end FarFloer.Sutured

end
