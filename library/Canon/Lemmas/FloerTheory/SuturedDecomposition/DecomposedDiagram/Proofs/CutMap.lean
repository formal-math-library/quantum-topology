/-
The cut map.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.PieceLevels

/-!
# The cut map

The maps near and away from the ends agree at the radius `1/2`.  The map they give on the region is
injective, as a landing determines the trajectory and the position on it increases along it.

## Main definitions and results

* `FarFloer.Sutured.CutData.IsCutMap`: the map.
* `FarFloer.Sutured.CutData.exists_cutMap`
* `FarFloer.Sutured.CutData.IsCutMap.injOn`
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

/-- The times up to one before the end. -/
theorem mem_uIcc_zero_of_mem {σ r t u : ℝ} (hσ : σ = 1 ∨ σ = -1) (ht : 0 ≤ σ * t)
    (hr : r ∈ uIcc 0 t) (hne : r ≠ t) (hu : u ∈ uIcc 0 r) : u ∈ uIcc 0 t ∧ u ≠ t := by
  refine ⟨uIcc_subset_uIcc_left hr hu, fun he => hne ?_⟩
  subst he
  obtain ⟨h1, h2⟩ := (mem_uIcc_zero_iff hσ ht).1 hr
  exact mul_left_cancel₀ (by rcases hσ with rfl | rfl <;> norm_num)
    (le_antisymm h2 ((mem_uIcc_zero_iff hσ h1).1 hu).2)

namespace CutData

variable (K : CutData D C S)

/-- The map `f` moves the points near the ends to their points on the segments and the others to
their outer points, both into the cut. -/
structure IsCutMap (c : ℝ) (G f : M → M) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn f K.region
  /-- Near the ends. -/
  inner : ∀ x ∈ K.region, K.radius x ≤ 1 / 2 → ∃ p,
    K.IsSegmentPoint (K.innerParam c x) (K.innerShare c x) p ∧
      f x = S.extendAcross G (K.side (K.innerParam c x)) p
  /-- Away from the ends. -/
  outer : ∀ x ∈ K.region, 1 / 2 ≤ K.radius x → ∃ p,
    K.IsOuterPoint x p ∧ f x = S.extendAcross G (K.outerSide x) p

variable {c : ℝ}

theorem innerParam_of_lt {x : M} (h : c < K.radius x) :
    K.innerParam c x = K.pieceParam x ∧ K.innerShare c x = K.ownShare x := by
  rw [innerParam, innerShare, if_neg (not_le.2 h), if_neg (not_le.2 h)]
  exact ⟨rfl, rfl⟩

/-- **The cut map.** -/
theorem exists_cutMap (hc : K.width < c) (hc4 : c ≤ 1 / 4) {G : M → M} (hG : IsCutStretch S G) :
    ∃ f : M → M, K.IsCutMap c G f := by
  classical
  obtain ⟨Q, hQc, hQ⟩ := K.exists_segmentMap hG
  obtain ⟨Ψ, hΨc, hΨ⟩ := K.exists_outerMap hG
  set F : M → M := fun x => Q (K.innerParam c x, K.innerShare c x)
  set f : M → M := fun x => if K.radius x ≤ 1 / 2 then F x else Ψ x
  have hin : ∀ x ∈ K.region, K.radius x ≤ 1 / 2 → ∃ p,
      K.IsSegmentPoint (K.innerParam c x) (K.innerShare c x) p ∧
        F x = S.extendAcross G (K.side (K.innerParam c x)) p := fun x hx hR =>
    hQ _ (K.inner_mem hc hc4 hx ⟨hx.1, hR⟩).1 _ (K.inner_mem hc hc4 hx ⟨hx.1, hR⟩).2
  -- the two maps agree between
  have hagree : ∀ x ∈ K.region, K.radius x = 1 / 2 → F x = Ψ x := by
    intro x hx hR
    have hI : x ∈ K.innerSet := ⟨hx.1, hR.le⟩
    obtain ⟨p, hp, he⟩ := hin x hx hR.le
    obtain ⟨p', hp', he'⟩ := hΨ x ⟨hx, hR.ge⟩
    obtain ⟨hb, hu⟩ := K.innerParam_of_lt (c := c) (x := x) (by linarith)
    rw [he, he', hb]
    rw [hb, hu] at hp
    obtain ⟨s, hs, hr, hh⟩ := hp
    have hbm := K.pieceParam_mem hI
    have hT : D.height p = K.targetHeight x := by
      rw [hh, segmentHeight, ownShare, K.linearWeight_eq_zero hR, zero_mul, zero_add, sub_zero,
        one_mul]
      have hpos := K.segmentLength_pos_of_pos hbm
      field_simp
      rw [segmentLength]
      ring
    obtain ⟨t, -, htr, -⟩ := K.exists_base_reaches hI
    have hne := K.field_base_ne_zero (K.lineParams_subset_endParams hbm)
    rcases hp' with ⟨hl, rfl⟩ | ⟨σ, hσ, hlev, r, hr', hrp, hh'⟩
    · obtain ⟨-, rfl⟩ := eq_of_reaches_height hne hr htr
        (hT.trans (K.targetHeight_eq_height hx (by linarith) hl))
      rw [S.extendAcross_of_notMem hx.1.2, S.extendAcross_of_notMem hx.1.2]
    · obtain ⟨-, rfl⟩ := eq_of_reaches_height hne hr (htr.trans D.isGradientLike.1 hrp)
        (hT.trans hh'.symm)
      by_cases hS : p ∈ S.carrier
      swap
      · rw [S.extendAcross_of_notMem hS, S.extendAcross_of_notMem hS]
      have hE := isExit_exitTime hσ (K.exit_of_level hσ hx hlev.le)
      obtain rfl : r = (exitTime D S σ x).1 :=
        by_contra fun hne => (hE.inside r hr' hne p hrp).2 hS
      obtain ⟨e1, e0⟩ := K.height_exitTime hI
      have hpe := hrp.eq D.isGradientLike.1 hE.reaches
      have hlt := (K.isSegment_endTimes hbm).lt
      rw [K.outerSide_eq hσ (by linarith)]
      refine congrArg (fun v => S.extendAcross G v p) ?_
      rcases hσ with rfl | rfl
      · exact K.side_of_upper_mem (K.lineParams_subset_endParams hbm) hlt (e1 ▸ hpe ▸ hS)
      · rw [neg_neg]
        exact K.side_of_lower_mem (K.lineParams_subset_endParams hbm) hlt (e0 ▸ hpe ▸ hS)
  refine ⟨f, ?_, fun x hx hR => ?_, fun x hx hR => ?_⟩
  · have hRc : ContinuousOn K.radius K.region :=
      K.isCutModel.continuousOn_piece.mono fun _ hx => hx.1
    rw [show K.region = K.region ∩ {x | K.radius x ≤ 1 / 2} ∪ K.region ∩ {x | 1 / 2 ≤ K.radius x}
      by ext x; exact ⟨fun h => (le_total (K.radius x) (1 / 2)).imp (⟨h, ·⟩) (⟨h, ·⟩),
        fun h => h.elim And.left And.left⟩]
    refine ContinuousOn.union_of_isClosed ((K.continuousOn_innerMap hc hc4 hQc hQ).congr
      fun x hx => if_pos hx.2) (hΨc.congr fun x hx => ?_) K.isClosed_inner
      (hRc.preimage_isClosed_of_isClosed K.isCompact_region.isClosed isClosed_Ici)
    rcases (show 1 / 2 ≤ K.radius x from hx.2).eq_or_lt with h | h
    · exact (if_pos h.ge).trans (hagree x hx.1 h.symm)
    · exact if_neg (not_le.2 h)
  · obtain ⟨p, hp, he⟩ := hin x hx hR
    exact ⟨p, hp, (if_pos hR).trans he⟩
  · obtain ⟨p, hp, he⟩ := hΨ x ⟨hx, hR⟩
    refine ⟨p, hp, ?_⟩
    rcases hR.eq_or_lt with h | h
    · exact ((if_pos h.ge).trans (hagree x hx h.symm)).trans he
    · exact (if_neg (not_le.2 h)).trans he

/-- Beyond a point in the direction of an exit of it the height and the level are greater. -/
theorem lt_on_exit {σ t r : ℝ} {x y p : M} (hσ : σ = 1 ∨ σ = -1) (hE : IsExit D S σ x t y)
    (hx : K.width ≤ K.radius x) (hr : r ∈ uIcc 0 t) (hne : r ≠ t) (h0 : r ≠ 0)
    (hp : CurveReaches D.field x r p) :
    σ * D.height x < σ * D.height p ∧ σ * K.level x < σ * K.level p := by
  obtain ⟨γc, hc, hc0, hcr⟩ := id hp
  have hU : ∀ u ∈ uIcc 0 r, γc u ∈ (𝓡∂ 3).interior M \ S.carrier := fun u hu => by
    obtain ⟨h1, h2⟩ := mem_uIcc_zero_of_mem hσ hE.mul_pos.le hr hne hu
    exact hE.inside u h1 h2 _ ⟨γc, hc.mono (uIcc_subset_uIcc_left hu), hc0, rfl⟩
  have hδ := K.isCutModel.delta_mem
  have hRp := (K.eq_on_exit hE hr hne hσ hp).1
  obtain ⟨h1, -⟩ := (mem_uIcc_zero_iff hσ hE.mul_pos.le).1 hr
  rcases hσ with rfl | rfl
  · have hlt : 0 < r := lt_of_le_of_ne (by linarith) h0.symm
    rw [uIcc_of_le hlt.le] at hc hU
    have := K.height_level_lt hlt hc hU (by rw [hc0]; linarith [hδ.1])
      (hc0.symm ▸ hE.field_ne_zero (Or.inl rfl))
    rw [hc0, hcr] at this
    simpa only [one_mul] using this
  · have hlt : r < 0 := lt_of_le_of_ne (by linarith) h0
    rw [uIcc_of_ge hlt.le] at hc hU
    have := K.height_level_lt hlt hc hU (by rw [hcr, hRp]; linarith [hδ.1])
      (hcr.symm ▸ field_ne_zero_of_reaches (hE.field_ne_zero (Or.inr rfl)) hp)
    rw [hc0, hcr] at this
    constructor <;> linarith [this.1, this.2]

/-- **Away from the middle different points with the same exit have different targets.** -/
theorem targetHeight_ne {σ t t' : ℝ} {x x' y : M} (hσ : σ = 1 ∨ σ = -1) (hx : x ∈ K.region)
    (hx' : x' ∈ K.region) (hR4 : 1 / 4 ≤ K.radius x) (hlev : 1 / 4 < σ * K.level x)
    (hE : IsExit D S σ x t y) (hE' : IsExit D S σ x' t' y) (hle : σ * t' ≤ σ * t) (hne : x ≠ x') :
    K.targetHeight x ≠ K.targetHeight x' := by
  obtain ⟨hr, hrne, hreach⟩ := hE.between hσ hE' hle
  have h0 : t - t' ≠ 0 := fun h => hne (by
    obtain ⟨γc, hc, hc0, hcr⟩ := hreach
    rw [← hcr, h, hc0])
  obtain ⟨hh, hl⟩ := K.lt_on_exit hσ hE (K.radius_mem hx).1 hr hrne h0 hreach
  have hR := (K.eq_on_exit hE hr hrne hσ hreach).1
  have hh0 := hE.height_lt hσ
  have hh1 := hE'.height_lt hσ
  have e := congrArg Prod.snd (hE.exitTime_eq hσ)
  have e' := congrArg Prod.snd (hE'.exitTime_eq hσ)
  have hR4' : 1 / 4 ≤ K.radius x' := hR ▸ hR4
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hh hl hlev hh0 hh1
    refine (K.targetHeight_lt hx hx' hR hR4 hh hl fun τ hτ hs => ?_).ne
    rcases hτ with rfl | rfl
    · rw [e, e']
      simpa only [one_mul, true_and] using And.intro hh1 hh0
    · exact absurd hs (by
        rw [K.outerShare_eq_zero hx hR4 (by linarith), K.outerShare_eq_zero hx' hR4' (by linarith)]
        simp)
  · have hh' : D.height x' < D.height x := by linarith
    have hl' : K.level x' < K.level x := by linarith
    refine (K.targetHeight_lt hx' hx hR.symm hR4' hh' hl' fun τ hτ hs => ?_).ne'
    rcases hτ with rfl | rfl
    · exact absurd hs (by
        rw [K.outerShare_eq_zero hx hR4 (by linarith), K.outerShare_eq_zero hx' hR4' (by linarith)]
        simp)
    · rw [e, e']
      exact ⟨rfl, hh0, hh1⟩

/-- On a piece the position on the segment increases. -/
theorem ownShare_lt (hc : K.width < c) {x x' : M} (hx : x ∈ K.region) (hx' : x' ∈ K.region)
    (hI : x ∈ K.innerSet) (hI' : x' ∈ K.innerSet) (he : K.pieceParam x = K.pieceParam x')
    (hR : c < K.radius x) (hh : D.height x < D.height x') (hl : K.level x < K.level x') :
    K.ownShare x < K.ownShare x' := by
  have hRR : K.radius x' = K.radius x := (congrArg Prod.snd he).symm
  have hE : K.edgeLevel x' = K.edgeLevel x := by rw [edgeLevel, edgeLevel, hRR]
  have hpos : 0 < K.edgeLevel x := by
    rw [edgeLevel, ← K.isBandProfile.profileHeight_delta]
    exact K.isBandProfile.strictMonoOn_profileHeight
      ⟨le_rfl, by linarith [K.isCutModel.delta_mem.2]⟩ (K.radius_mem hx) (hc.trans hR)
  have hlin : (1 + K.level x / K.edgeLevel x) / 2 < (1 + K.level x' / K.edgeLevel x') / 2 := by
    rw [hE]
    linarith [div_lt_div_of_pos_right hl hpos]
  have hw : K.linearWeight x' = K.linearWeight x := by rw [linearWeight, linearWeight, hRR]
  rw [ownShare, ownShare, hw, ← he]
  rcases le_or_gt (K.radius x) (1 / 4) with h4 | h4
  · rw [K.linearWeight_eq_one h4]
    linarith
  obtain ⟨e1, e0⟩ := K.height_exitTime hI
  obtain ⟨e1', e0'⟩ := K.height_exitTime hI'
  have hb := K.height_mem_Ioo hI
  have hb' := K.height_mem_Ioo hI'
  rw [← he] at e1' e0' hb'
  have hT : K.targetHeight x < K.targetHeight x' := by
    refine K.targetHeight_lt hx hx' hRR h4.le hh hl fun σ hσ _ => ?_
    rcases hσ with rfl | rfl
    · rw [e1, e1']
      exact ⟨rfl, by linarith [hb'.2], by linarith [hb.2]⟩
    · rw [e0, e0']
      exact ⟨rfl, by linarith [hb'.1], by linarith [hb.1]⟩
  have hv := div_lt_div_of_pos_right
    (sub_lt_sub_right hT (D.height (K.lowerEnd (K.pieceParam x))))
    (K.segmentLength_pos_of_pos (K.pieceParam_mem hI))
  obtain ⟨hw0, hw1⟩ := K.linearWeight_mem (x := x)
  rcases hw0.eq_or_lt with h | h
  · rw [← h]
    linarith
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlin h)
      (mul_le_mul_of_nonneg_left hv.le (by linarith))

/-- **Near the ends the point on the segment determines the point.** -/
theorem eq_of_innerParam_eq (hc : K.width < c) (hc4 : c ≤ 1 / 4) {x x' : M} (hx : x ∈ K.region)
    (hx' : x' ∈ K.region)
    (hI : x ∈ K.innerSet) (hI' : x' ∈ K.innerSet) (he : K.innerParam c x = K.innerParam c x')
    (hu : 0 < K.segmentLength (K.innerParam c x) → K.innerShare c x = K.innerShare c x') :
    x = x' := by
  have hc0 : 0 < c := lt_trans K.isCutModel.delta_mem.1 hc
  have hline : K.lineEnd x = K.lineEnd x' := congrArg Prod.fst he
  have hlen : K.endLength x = K.endLength x' := by rw [endLength, endLength, hline]
  have hcorner : ∀ {z : M}, z ∈ K.region → z ∈ K.innerSet → K.radius z ≤ c →
      cornerRadius c (K.endLength z) (K.cornerDepth c z) (K.cornerLevel c z) ≤ c :=
    fun hz hzI hzR => (cornerRadius_mem hc0 (K.endLength_nonneg hzI) (K.cornerDepth_mem hc hz hzR).1
      (K.corner_le hc hz hzR)).2
  have hsnd := congrArg Prod.snd he
  rcases le_or_gt (K.radius x) c with hR | hR
  · have hR' : K.radius x' ≤ c := by
      by_contra hlt
      simp only [innerParam, if_pos hR, if_neg hlt] at hsnd
      linarith [hcorner hx hI hR]
    simp only [innerParam, if_pos hR, if_pos hR'] at hsnd
    rw [← hlen] at hsnd
    obtain ⟨hq, hX⟩ := eq_of_corner_eq hc0 (K.endLength_nonneg hI) (K.cornerDepth_mem hc hx hR).1
      (K.corner_le hc hx hR) (K.cornerDepth_mem hc hx' hR').1 (K.corner_le hc hx' hR') hsnd
      (fun hpos => by
        have hp : 0 < K.segmentLength (K.innerParam c x) := by
          simp only [innerParam, if_pos hR]
          rcases (cornerRadius_mem hc0 (K.endLength_nonneg hI) (K.cornerDepth_mem hc hx hR).1
            (K.corner_le hc hx hR)).1.eq_or_lt with h0 | h0
          · rw [← h0]
            rw [← h0, add_zero] at hpos
            exact hpos
          · exact K.segmentLength_pos_of_pos ⟨K.rho_lineEnd hI, h0,
              (hcorner hx hI hR).trans (by linarith)⟩
        simpa only [innerShare, if_pos hR, if_pos hR', ← hlen] using hu hp)
    have hRR : K.radius x = K.radius x' := by
      rw [cornerDepth, cornerDepth, div_left_inj' (by linarith : c - K.width ≠ 0)] at hq
      linarith
    have hb : K.pieceParam x = K.pieceParam x' := Prod.ext hline hRR
    rcases K.eq_or_lt_of_pieceParam_eq hI hI' (K.radius_mem hx).1 hb with h | h | h
    · exact h
    all_goals
      exfalso
      have hE : K.edgeLevel x' = K.edgeLevel x := by rw [edgeLevel, edgeLevel, hRR]
      have h1 := K.abs_level_le hx
      have h2 := K.abs_level_le hx'
      rw [hE] at h2
      rw [cornerLevel, cornerLevel, ← hq, hE] at hX
      rcases (K.cornerDepth_mem hc hx hR).2.eq_or_lt with hq1 | hq1
      · have hδ : K.radius x = K.width := by
          rw [cornerDepth, div_eq_one_iff_eq (by linarith)] at hq1
          linarith
        rw [edgeLevel, hδ, K.isBandProfile.profileHeight_delta] at h1 h2
        rw [abs_nonpos_iff] at h1 h2
        linarith [h.2]
      · have hedge : 0 < K.edgeLevel x := by
          by_contra h0
          have h0' := le_antisymm (not_lt.1 h0) ((abs_nonneg _).trans h1)
          rw [h0', abs_nonpos_iff] at h1 h2
          linarith [h.2]
        have := mul_left_cancel₀ (by linarith : 1 - K.cornerDepth c x ≠ 0) hX
        rw [div_left_inj' hedge.ne'] at this
        linarith [h.2]
  · have hR' : c < K.radius x' := by
      by_contra hle
      simp only [innerParam, if_neg (not_le.2 hR), if_pos (not_lt.1 hle)] at hsnd
      linarith [hcorner hx' hI' (not_lt.1 hle)]
    obtain ⟨e1, e2⟩ := K.innerParam_of_lt hR
    obtain ⟨e1', e2'⟩ := K.innerParam_of_lt hR'
    have hb : K.pieceParam x = K.pieceParam x' := e1.symm.trans (he.trans e1')
    have := hu (e1 ▸ K.segmentLength_pos_of_pos (K.pieceParam_mem hI))
    rw [e2, e2'] at this
    rcases K.eq_or_lt_of_pieceParam_eq hI hI' (K.radius_mem hx).1 hb with h | h | h
    · exact h
    · exact absurd this (K.ownShare_lt hc hx hx' hI hI' hb hR h.1 h.2).ne
    · exact absurd this (K.ownShare_lt hc hx' hx hI' hI hb.symm hR' h.1 h.2).ne'

/-- **Away from the ends the landing determines the point.** -/
theorem eq_of_outerPoint_eq {x x' p : M} (hx : x ∈ K.region) (hx' : x' ∈ K.region)
    (hR : 1 / 4 ≤ K.radius x) (hR' : 1 / 4 ≤ K.radius x') (hp : K.IsOuterPoint x p)
    (hp' : K.IsOuterPoint x' p) (hs : p ∈ S.carrier → K.outerSide x = K.outerSide x') : x = x' := by
  -- a middle point is not the landing of another
  have hmid : ∀ {x x' : M}, x ∈ K.region → x' ∈ K.region → |K.level x'| ≤ 1 / 4 → ∀ {σ : ℝ},
      σ = 1 ∨ σ = -1 → 1 / 4 < σ * K.level x → ∀ {r : ℝ}, r ∈ uIcc 0 (exitTime D S σ x).1 →
      CurveReaches D.field x r x' → False := by
    intro x x' hx hx' hl σ hσ hlev r hr hreach
    have hE := isExit_exitTime hσ (K.exit_of_level hσ hx hlev.le)
    have hne : r ≠ (exitTime D S σ x).1 := fun he =>
      hE.notMem hσ ((he ▸ hreach).eq D.isGradientLike.1 hE.reaches ▸ hx'.1)
    have hle : σ * K.level x ≤ σ * K.level x' := by
      rcases eq_or_ne r 0 with rfl | h0
      · obtain ⟨γc, -, hc0, hcr⟩ := hreach
        rw [← hcr, hc0]
      · exact (K.lt_on_exit hσ hE (K.radius_mem hx).1 hr hne h0 hreach).2.le
    rcases hσ with rfl | rfl <;> linarith [(abs_le.1 hl).1, (abs_le.1 hl).2]
  rcases hp with ⟨hl, rfl⟩ | ⟨σ, hσ, hlev, r, hr, hrp, hh⟩ <;>
    rcases hp' with ⟨hl', he⟩ | ⟨σ', hσ', hlev', r', hr', hrp', hh'⟩
  · exact he
  · exact (hmid hx' hx hl hσ' hlev' hr' hrp').elim
  · exact (hmid hx hx' hl' hσ hlev hr (he ▸ hrp)).elim
  have hE := isExit_exitTime hσ (K.exit_of_level hσ hx hlev.le)
  have hE' := isExit_exitTime hσ' (K.exit_of_level hσ' hx' hlev'.le)
  obtain ⟨rfl, hy⟩ : σ = σ' ∧ (exitTime D S σ x).2 = (exitTime D S σ' x').2 := by
    by_cases hU : p ∈ (𝓡∂ 3).interior M \ S.carrier
    · have hne : r ≠ (exitTime D S σ x).1 := fun he =>
        hE.notMem hσ ((he ▸ hrp).eq D.isGradientLike.1 hE.reaches ▸ hU)
      have hne' : r' ≠ (exitTime D S σ' x').1 := fun he =>
        hE'.notMem hσ' ((he ▸ hrp').eq D.isGradientLike.1 hE'.reaches ▸ hU)
      have key : ∀ {τ u : ℝ} {z : M}, τ = 1 ∨ τ = -1 → z ∈ K.region → 1 / 4 < τ * K.level z →
          u ∈ uIcc 0 (exitTime D S τ z).1 → u ≠ (exitTime D S τ z).1 →
          CurveReaches D.field z u p → IsExit D S τ z (exitTime D S τ z).1 (exitTime D S τ z).2 →
          1 / 4 < τ * K.level p := by
        intro τ u z hτ hz hzl hu hune hzp hzE
        rcases eq_or_ne u 0 with rfl | h0
        · obtain ⟨γc, -, hc0, hcr⟩ := hzp
          rwa [← hcr, hc0]
        · exact hzl.trans (K.lt_on_exit hτ hzE (K.radius_mem hz).1 hu hune h0 hzp).2
      have k1 := key hσ hx hlev hr hne hrp hE
      have k2 := key hσ' hx' hlev' hr' hne' hrp' hE'
      obtain rfl : σ = σ' := by rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> linarith
      exact ⟨rfl, ((hE.shift hσ hr hne hrp).unique hσ (hE'.shift hσ hr' hne' hrp')).2⟩
    · obtain rfl : r = (exitTime D S σ x).1 := by_contra fun h => hU (hE.inside r hr h p hrp)
      obtain rfl : r' = (exitTime D S σ' x').1 := by_contra fun h => hU (hE'.inside r' hr' h p hrp')
      have e := hrp.eq D.isGradientLike.1 hE.reaches
      have e' := hrp'.eq D.isGradientLike.1 hE'.reaches
      refine ⟨?_, e.symm.trans e'⟩
      by_cases hS : p ∈ S.carrier
      · have := hs hS
        rw [K.outerSide_eq hσ (by linarith), K.outerSide_eq hσ' (by linarith)] at this
        exact neg_injective this
      · exact ((e ▸ hE.out).resolve_left hS).symm.trans ((e' ▸ hE'.out).resolve_left hS)
  by_contra hne
  rcases le_total (σ * (exitTime D S σ x').1) (σ * (exitTime D S σ x).1) with hle | hle
  · exact K.targetHeight_ne hσ hx hx' hR hlev hE (hy ▸ hE') hle hne (hh.symm.trans hh')
  · exact K.targetHeight_ne hσ hx' hx hR' hlev' hE' (hy ▸ hE) hle (Ne.symm hne)
      (hh'.symm.trans hh)

namespace IsCutMap

variable {K} {G f : M → M}

/-- **The cut map is injective.** -/
theorem injOn (hf : K.IsCutMap c G f) (hc : K.width < c) (hc4 : c ≤ 1 / 4)
    (hG : IsCutStretch S G) : InjOn f K.region := by
  have houter : ∀ x ∈ K.region, ∀ p, K.IsOuterPoint x p → p ∈ S.carrier →
      K.outerSide x = 1 ∨ K.outerSide x = -1 := fun x _ _ _ _ => by
    rw [outerSide]
    split_ifs <;> simp
  have hinner : ∀ x ∈ K.region, ∀ p, K.radius x ≤ 1 / 2 →
      K.IsSegmentPoint (K.innerParam c x) (K.innerShare c x) p → p ∈ S.carrier →
      K.side (K.innerParam c x) = 1 ∨ K.side (K.innerParam c x) = -1 := by
    intro x hx p hR ⟨s, _, hr, _⟩ hS
    exact K.side_eq_of_mem (K.inner_mem hc hc4 hx ⟨hx.1, hR⟩).1 hr hS
  -- near the ends the segment has the radius less than one half
  have hlt : ∀ x ∈ K.region, K.radius x < 1 / 2 → (K.innerParam c x).2 < 1 / 2 := fun x hx hR => by
    have hc0 : 0 < c := lt_trans K.isCutModel.delta_mem.1 hc
    have hI : x ∈ K.innerSet := ⟨hx.1, hR.le⟩
    show (if K.radius x ≤ c then _ else K.radius x) < 1 / 2
    split_ifs with h
    · exact (cornerRadius_mem hc0 (K.endLength_nonneg hI) (K.cornerDepth_mem hc hx h).1
        (K.corner_le hc hx h)).2.trans_lt (by linarith)
    · exact hR
  have hmixed : ∀ x ∈ K.region, ∀ x' ∈ K.region, K.radius x < 1 / 2 → 1 / 2 ≤ K.radius x' →
      f x ≠ f x' := by
    intro x hx x' hx' hR hR' he
    obtain ⟨p, hp, hfp⟩ := hf.inner x hx hR.le
    obtain ⟨p', hp', hfp'⟩ := hf.outer x' hx' hR'
    obtain ⟨rfl, hs⟩ := hG.eq_of_extendAcross_eq (hinner x hx p hR.le hp) (houter x' hx' p' hp')
      (hfp.symm.trans (he.trans hfp'))
    obtain ⟨w', hw', hwR⟩ := K.outerPoint_witness hx' hp'
    obtain ⟨hl, hb0, hb1⟩ := (K.inner_mem hc hc4 hx ⟨hx.1, hR.le⟩).1
    have hb : ((K.innerParam c x).1, (K.innerParam c x).2) = K.innerParam c x := rfl
    rcases hb0.eq_or_lt with h0 | h0
    · rw [← hb, ← h0] at hp hs
      exact K.end_ne_witness hl hp hw' hs
    · obtain ⟨w, hw, -, hwb⟩ := K.segmentPoint_witness (b := K.innerParam c x) ⟨hl, h0, hb1⟩ hp
      have h1 := (K.witness_eq hw hw' hs).1
      have h2 : K.radius w = (K.innerParam c x).2 := congrArg Prod.snd hwb
      linarith [hlt x hx hR]
  intro x hx x' hx' he
  rcases lt_or_ge (K.radius x) (1 / 2) with hR | hR <;>
    rcases lt_or_ge (K.radius x') (1 / 2) with hR' | hR'
  · have hI : x ∈ K.innerSet := ⟨hx.1, hR.le⟩
    have hI' : x' ∈ K.innerSet := ⟨hx'.1, hR'.le⟩
    obtain ⟨p, hp, hfp⟩ := hf.inner x hx hR.le
    obtain ⟨p', hp', hfp'⟩ := hf.inner x' hx' hR'.le
    obtain ⟨rfl, hs⟩ := hG.eq_of_extendAcross_eq (hinner x hx p hR.le hp)
      (hinner x' hx' p' hR'.le hp') (hfp.symm.trans (he.trans hfp'))
    obtain ⟨hl, hb0, hb1⟩ := (K.inner_mem hc hc4 hx hI).1
    obtain ⟨hl', hb0', hb1'⟩ := (K.inner_mem hc hc4 hx' hI').1
    have hb : ((K.innerParam c x).1, (K.innerParam c x).2) = K.innerParam c x := rfl
    have hb' : ((K.innerParam c x').1, (K.innerParam c x').2) = K.innerParam c x' := rfl
    have heq : K.innerParam c x = K.innerParam c x' := by
      rcases hb0.eq_or_lt with h0 | h0 <;> rcases hb0'.eq_or_lt with h0' | h0'
      · rw [← hb, ← h0] at hp hs ⊢
        rw [← hb', ← h0'] at hp' hs ⊢
        rw [K.end_eq hl hl' hp hp' hs]
      · obtain ⟨w', hw', -⟩ := K.segmentPoint_witness (b := K.innerParam c x') ⟨hl', h0', hb1'⟩ hp'
        rw [← hb, ← h0] at hp hs
        exact (K.end_ne_witness hl hp hw' hs).elim
      · obtain ⟨w, hw, -⟩ := K.segmentPoint_witness (b := K.innerParam c x) ⟨hl, h0, hb1⟩ hp
        rw [← hb', ← h0'] at hp' hs
        exact (K.end_ne_witness hl' hp' hw fun h => (hs h).symm).elim
      · obtain ⟨w, hw, hwI, hwb⟩ :=
          K.segmentPoint_witness (b := K.innerParam c x) ⟨hl, h0, hb1⟩ hp
        obtain ⟨w', hw', -, hwb'⟩ :=
          K.segmentPoint_witness (b := K.innerParam c x') ⟨hl', h0', hb1'⟩ hp'
        exact hwb.symm.trans (((K.witness_eq hw hw' hs).2 hwI).trans hwb')
    rw [← heq] at hp'
    exact K.eq_of_innerParam_eq hc hc4 hx hx' hI hI' heq
      fun hpos => K.eq_of_isSegmentPoint hpos hp hp'
  · exact absurd he (hmixed x hx x' hx' hR hR')
  · exact absurd he.symm (hmixed x' hx' x hx hR' hR)
  · obtain ⟨p, hp, hfp⟩ := hf.outer x hx hR
    obtain ⟨p', hp', hfp'⟩ := hf.outer x' hx' hR'
    obtain ⟨rfl, hs⟩ := hG.eq_of_extendAcross_eq (houter x hx p hp) (houter x' hx' p' hp')
      (hfp.symm.trans (he.trans hfp'))
    exact K.eq_of_outerPoint_eq hx hx' (by linarith) (by linarith) hp hp' hs

end IsCutMap

end CutData

end FarFloer.Sutured

end
