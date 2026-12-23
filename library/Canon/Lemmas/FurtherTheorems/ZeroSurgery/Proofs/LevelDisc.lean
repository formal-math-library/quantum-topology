/-
Levels of two transverse sheets whose curves on the edge bound discs.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.UnfilledSheet

/-!
# Levels with positive Euler characteristic

A component of a level of two transverse sheets has positive Euler characteristic just if it is a
disc. Its boundary circle runs on the rim of one sheet, or it passes a crossing and meets the rims
of both. So if no circle of the second rim in the level bounds a disc, and the first rim in the
level is connected, at most one component of the level is a disc.

## Main definitions

* `FurtherTheorems.ZeroSurgery.BoundsNoDisc`

## Main results

* `FurtherTheorems.ZeroSurgery.levelFun_eq_iff_left`, `FurtherTheorems.ZeroSurgery.levelFun_eq_iff_right`
* `FurtherTheorems.ZeroSurgery.exists_disc_levelPart`
* `FurtherTheorems.ZeroSurgery.exists_disc_levelSlice`
* `FurtherTheorems.ZeroSurgery.exists_hasEulerChar_levelSlice_end`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- A point of the smoothed crossing in the square is joined there to one of the cross, on the
second axis. -/
private theorem exists_arc_axis {w r : ℝ} (hw : 0 < w) (hwr : w < r) {q : ℝ × ℝ}
    (hqb : q ∈ ball (0 : ℝ × ℝ) r) (hq : |riseWindow w q.1 - riseWindow w q.2| = 1 / 2) :
    ∃ D : Set (ℝ × ℝ), IsPreconnected D ∧ q ∈ D ∧
      (∀ p ∈ D, p ∈ ball (0 : ℝ × ℝ) r ∧ |riseWindow w p.1 - riseWindow w p.2| = 1 / 2) ∧
      ∃ m ∈ D, m.1 = 0 := by
  obtain ⟨g⟩ := nonempty_homeomorph_stairCross hw hwr
  have hc : IsPreconnected (stairCross w r) := by
    have : PreconnectedSpace (Ioo (-r) r) := Subtype.preconnectedSpace isPreconnected_Ioo
    have : PreconnectedSpace (stairCross w r) :=
      g.symm.surjective.denseRange.preconnectedSpace g.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.2 this
  have hswap {p : ℝ × ℝ} (hp : p ∈ ball (0 : ℝ × ℝ) r) : p.swap ∈ ball (0 : ℝ × ℝ) r := by
    simp only [mem_ball_zero_iff, Prod.norm_def, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    rwa [max_comm]
  set t := (w + r) / 2 with ht
  have htr : |t| < r := by rw [abs_of_pos (by linarith)]; linarith
  rcases smoothedCrossing_cases hw hq with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
  · refine ⟨stairCross w r, hc, ⟨hqb, h⟩, fun p hp => ⟨hp.1, by rw [hp.2]; norm_num⟩,
      (0, -t), ⟨by simp [Prod.norm_def, Real.norm_eq_abs, htr], ?_⟩, rfl⟩
    rw [riseWindow_of_le hw (show -t ≤ -w by linarith), riseWindow_zero, sub_zero]
  · refine ⟨Prod.swap '' stairCross w r, hc.image _ continuous_swap.continuousOn,
      ⟨q.swap, ⟨hswap hqb, h⟩, Prod.swap_swap _⟩, ?_, (0, t), ⟨(t, 0),
        ⟨by simp [Prod.norm_def, Real.norm_eq_abs, htr], ?_⟩, rfl⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨hswap hp.1, by rw [Prod.fst_swap, Prod.snd_swap, abs_sub_comm, hp.2]; norm_num⟩
    · rw [riseWindow_of_ge hw (show w ≤ t by linarith), riseWindow_zero]
      norm_num

/-- A function with whole numbers and a half as values on a preconnected set is constant there. -/
private theorem eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {U : X → ℝ} {T : Set X}
    (hU : ContinuousOn U T) (hT : IsPreconnected T) (hTL : ∀ x ∈ T, ∃ j : ℤ, U x = j + 1 / 2)
    {x z : X} (hx : x ∈ T) (hz : z ∈ T) : U x = U z := by
  wlog hlt : U x < U z generalizing x z
  · exact (not_lt.1 hlt).antisymm' (not_lt.1 fun h => h.ne (this hz hx h))
  obtain ⟨j, hj⟩ := hTL x hx
  obtain ⟨i, hi⟩ := hTL z hz
  have hji : j + 1 ≤ i := by
    have : (j : ℝ) < i := by linarith
    exact_mod_cast this
  have hlt' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
  obtain ⟨y, hy, hy'⟩ := (hT.image U hU).ordConnected.out ⟨x, hx, hj⟩ ⟨z, hz, hi⟩
    (show (j : ℝ) + 1 ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  obtain ⟨l, hl⟩ := hTL y hy
  rw [hy'] at hl
  have : ((2 * l + 1 : ℤ) : ℝ) = ((2 * (j + 1) : ℤ) : ℝ) := by push_cast; linarith
  have := Int.cast_inj.1 this
  omega

/-- The staircase is the whole number `m` just between two windows. -/
private theorem stair_eq_intCast_iff {w : ℝ} (hw : 0 < w) (hw4 : w ≤ 1 / 4) {θ : ℝ} {m : ℤ} :
    stair w θ = m ↔ θ ∈ Icc (m - 1 + w) (m - w) := by
  have h0 {t : ℝ} (ht : -w < t) : 0 < riseWindow w t := Real.smoothTransition.pos_of_pos (by
    have : -(1 / 2) < t / (2 * w) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith)
  have h1 {t : ℝ} (ht : t < w) : riseWindow w t < 1 := Real.smoothTransition.lt_one_of_lt_one (by
    have : t / (2 * w) < 1 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith)
  have hs := monotone_stair hw hw4
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hl, hr⟩ => ?_⟩
  · by_contra! hlt
    have hm : θ ≤ max θ (m - 1) ∧ max θ (m - 1) < m - 1 + w ∧ (m : ℝ) - 1 ≤ max θ (m - 1) :=
      ⟨le_max_left _ _, max_lt hlt (by linarith), le_max_right _ _⟩
    have := stair_eq hw hw4 (θ := max θ (m - 1)) (m - 1) (by
      push_cast; rw [abs_le]; constructor <;> linarith)
    have := h1 (t := max θ (m - 1) - ((m - 1 : ℤ) : ℝ)) (by push_cast; linarith)
    have := hs hm.1
    push_cast at *
    linarith
  · by_contra! hlt
    have hm : min θ m ≤ θ ∧ m - w < min θ m ∧ min θ m ≤ m :=
      ⟨min_le_left _ _, lt_min hlt (by linarith), min_le_right _ _⟩
    have := stair_eq hw hw4 (θ := min θ m) m (by rw [abs_le]; constructor <;> linarith)
    have := h0 (t := min θ m - m) (by linarith)
    have := hs hm.1
    linarith
  · rw [stair_eq hw hw4 m (by rw [abs_le]; constructor <;> linarith),
      riseWindow_of_le hw (by linarith), add_zero]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {U : N → ℝ}

/-- A component of a part of a level with positive Euler characteristic that meets the edge is a
disc whose boundary is its part on the edge. -/
theorem exists_disc_levelPart (hN : IsOrientableManifold 3 N) {L O : Set N} {h F : N → ℝ}
    (hL : IsLevelPart L O h F) (x : L) {χ : ℤ} (hχ : HasEulerChar (connectedComponent x) χ)
    (hpos : 0 < χ) (hx : ∃ y ∈ connectedComponent x, h y.1 = 0) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      f '' closedBall 0 1 = Subtype.val '' connectedComponent x ∧
      f '' sphere 0 1 = {y ∈ Subtype.val '' connectedComponent x | h y = 0} := by
  obtain ⟨hM, hB⟩ := isTopologicalManifoldWithBoundary_levelPart hL.isCompactSide hL.contMDiff
    hL.isOpen hL.eq hL.isCompact hL.regular hL.transverse
  have hor := isOrientableManifold_levelPart hN hL.isCompactSide hL.contMDiff hL.isOpen hL.eq
    hL.isCompact hL.regular hL.transverse ⟨x.1, x.2⟩
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  have := hM.locallyPathConnectedSpace
  have hK : IsOpenEmbedding (Subtype.val : connectedComponent x → L) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  have : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent x) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have hbd : ∀ y : connectedComponent x,
      y ∈ manifoldBoundary 2 (connectedComponent x) ↔ h y.1.1 = 0 := fun y => by
    rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hK, hB]; rfl
  obtain ⟨g, b, hgb, -, -⟩ := (hor.of_isOpenEmbedding hK).exists_isSurfaceOfType
    ⟨x, mem_connectedComponent⟩
  obtain ⟨σ⟩ := hgb.boundaryComponents
  obtain ⟨y, hy, hy0⟩ := hx
  have hb : 0 < b := Fin.pos (σ (ConnectedComponents.mk ⟨⟨y, hy⟩, (hbd _).2 hy0⟩))
  have hχ' := hχ.unique (hgb.hasEulerChar hb)
  obtain ⟨rfl, rfl⟩ : g = 0 ∧ b = 1 := by
    rw [hχ', surfaceEulerChar] at hpos
    omega
  obtain ⟨d⟩ := hgb.nonempty_homeomorph_disc
  let a : connectedComponent x ≃ₜ ↥(Subtype.val '' connectedComponent x) :=
    IsEmbedding.subtypeVal.homeomorphImage _
  obtain ⟨f, hf, hfi, hfA, hfS⟩ := exists_map_of_homeomorph_disc (a.symm.trans d)
  refine ⟨f, hf, hfi, hfA, hfS.trans ?_⟩
  rw [← image_manifoldBoundary a]
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨⟨w.1, w.2, rfl⟩, (hbd w).1 hw⟩
  · rintro ⟨⟨w, hw, rfl⟩, h0⟩
    exact ⟨_, ⟨⟨w, hw⟩, (hbd ⟨w, hw⟩).2 h0, rfl⟩, rfl⟩

/-- A component of a level with positive Euler characteristic that meets the edge is a disc whose
boundary is its part on the edge. -/
theorem exists_disc_levelSlice (hN : IsOrientableManifold 3 N)
    (hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U) (ht : P.AreLevelsTransversal U) (i : ℤ)
    (x : P.levelSlice U i) {χ : ℤ} (hχ : HasEulerChar (connectedComponent x) χ) (hpos : 0 < χ)
    (hx : ∃ y ∈ connectedComponent x, P.height y.1 = 0) :
    ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
      f '' closedBall 0 1 = Subtype.val '' connectedComponent x ∧
      f '' sphere 0 1 = {y ∈ Subtype.val '' connectedComponent x | P.height y = 0} :=
  exists_disc_levelPart hN ⟨P.isCompactSide,
    hU.sub (contMDiff_const (c := (i : ℝ) + 1 / 2) (I := 𝓡 3) (M := N)), isOpen_univ,
    levelSlice_eq U i, isCompact_levelSlice hU.continuous i,
    fun _ hy => (ht.slice_regular hU i hy).1, fun _ hy => (ht.slice_regular hU i hy).2⟩ x hχ hpos hx

variable {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N}

omit [SigmaCompactSpace N] in
/-- Near a crossing on the edge a level is joined on the edge to the rim of the first sheet. -/
private theorem exists_joined_rim (hd : P.IsLiftedPair φ ψ v V) (hp : P.IsTransversePair φ ψ) :
    ∃ r₀ > (0 : ℝ), r₀ ≤ 1 / 4 ∧ ∀ w ∈ Ioo 0 r₀, ∀ i : ℤ, ∀ x ∈ P.edge, |turn (φ x)| < w →
      |turn (ψ x)| < w → x ∈ P.levelSlice (levelFun w v φ ψ) i →
      ∃ T ⊆ P.edge ∩ P.levelSlice (levelFun w v φ ψ) i, IsPreconnected T ∧ x ∈ T ∧
        ∃ z ∈ T, φ z = 1 := by
  obtain ⟨r, hr, hr4, hbox⟩ := hp.exists_crossBox
  obtain ⟨-, e, he⟩ := hbox r ⟨hr, le_rfl⟩
  refine ⟨r, hr, hr4, fun w ⟨hw, hwr⟩ i x hx h1 h2 hxi => ?_⟩
  have hw4 : w ≤ 1 / 4 := hwr.le.trans hr4
  have hU := (hd.contMDiff_levelFun hw hw4).continuous
  obtain ⟨c, q, hcq⟩ : ∃ c q, e ⟨x, hx.ge, h1.trans hwr, h2.trans hwr⟩ = (c, q) := ⟨_, _, rfl⟩
  have hxq : (e.symm (c, q)).1 = x := by rw [← hcq, e.symm_apply_apply]
  have hτ (s : ball (0 : ℝ × ℝ) r) :
      (turn (φ (e.symm (c, s)).1), turn (ψ (e.symm (c, s)).1)) = (s : ℝ × ℝ) := by
    rw [← (he _).1, e.apply_symm_apply]
  have hc0 : P.height c.1 = 0 := by
    have := (he ⟨x, hx.ge, h1.trans hwr, h2.trans hwr⟩).2.1 hx
    rwa [hcq] at this
  have hedge (s : ball (0 : ℝ × ℝ) r) : (e.symm (c, s)).1 ∈ P.edge :=
    (he _).2.2 (by rwa [e.apply_symm_apply])
  have hL (s : ball (0 : ℝ × ℝ) r)
      (hs : |riseWindow w (s : ℝ × ℝ).1 - riseWindow w (s : ℝ × ℝ).2| = 1 / 2) :
      (e.symm (c, s)).1 ∈ P.doubleSum w v φ ψ := (hd.mem_doubleSum_iff hw hw4 (hedge s).ge).2 (by
    rw [show turn (φ (e.symm (c, s)).1) = (s : ℝ × ℝ).1 from congrArg Prod.fst (hτ s),
      show turn (ψ (e.symm (c, s)).1) = (s : ℝ × ℝ).2 from congrArg Prod.snd (hτ s)]
    exact hs)
  have hq : |riseWindow w (q : ℝ × ℝ).1 - riseWindow w (q : ℝ × ℝ).2| = 1 / 2 := by
    rw [← hτ q, hxq]
    exact (hd.mem_doubleSum_iff hw hw4 hx.ge).1 ⟨hx.ge, i, hxi.2⟩
  obtain ⟨D, hDc, hqD, hD, m, hm, hm0⟩ := exists_arc_axis hw hwr q.2 hq
  set B : Set (ball (0 : ℝ × ℝ) r) := Subtype.val ⁻¹' D
  have hB : IsPreconnected B := IsInducing.subtypeVal.isPreconnected_image.1 (by
    rwa [image_preimage_eq_of_subset fun y hy => ⟨⟨y, (hD y hy).1⟩, rfl⟩])
  have hT : IsPreconnected ((fun s => (e.symm (c, s)).1) '' B) := hB.image _
    (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_const.prodMk continuous_id))).continuousOn
  have hxT : x ∈ (fun s => (e.symm (c, s)).1) '' B := ⟨q, hqD, hxq⟩
  refine ⟨_, ?_, hT, hxT, _, ⟨⟨m, (hD m hm).1⟩, hm, rfl⟩, ?_⟩
  · rintro y hy
    have := eq_of_isPreconnected hU.continuousOn hT (by
      rintro _ ⟨s, hs, rfl⟩
      exact (hL s (hD _ hs).2).2) hy hxT
    obtain ⟨s, -, rfl⟩ := hy
    exact ⟨hedge s, (hedge s).ge, this.trans hxi.2⟩
  · exact eq_one_of_turn_eq_zero (hd.isSheet_left.norm_eq_one _ (hedge _).ge)
      ((congrArg Prod.fst (hτ _)).trans hm0)

/-- No disc in the piece has its boundary circle in a set. -/
def BoundsNoDisc (P : Piece N) (K : Set N) : Prop :=
  ∀ f : ℂ → N, ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) P.side →
    InjOn f (closedBall 0 1) → ¬ MapsTo f (sphere 0 1) K

/-- A level whose curves on the edge that bound discs are joined to a connected part of the first
rim has an Euler characteristic at most one, and at most zero if it meets no crossing. -/
theorem exists_hasEulerChar_levelSlice_end (hN : IsOrientableManifold 3 N)
    (hd : P.IsLiftedPair φ ψ v V) (hp : P.IsTransversePair φ ψ) :
    ∃ r₀ > (0 : ℝ), r₀ ≤ 1 / 4 ∧ ∀ w ∈ Ioo 0 r₀, ∀ i : ℤ,
      SphereFree (P.levelSlice (levelFun w v φ ψ) i) →
      BoundsNoDisc P (P.rim ψ ∩ P.levelSlice (levelFun w v φ ψ) i) →
      ∃ χ, HasEulerChar ↥(P.levelSlice (levelFun w v φ ψ) i) χ ∧
        (IsPreconnected (P.rim φ ∩ P.levelSlice (levelFun w v φ ψ) i) → χ ≤ 1) ∧
        (BoundsNoDisc P (P.rim φ ∩ P.levelSlice (levelFun w v φ ψ) i) →
          (∀ x ∈ P.edge, |turn (φ x)| < w → ¬ |turn (ψ x)| < w) → χ ≤ 0) := by
  classical
  obtain ⟨r, hr, hr4, hjoin⟩ := exists_joined_rim hd hp
  obtain ⟨w₁, hw₁, -, hwidth⟩ := hd.exists_width hp
  refine ⟨min r w₁, lt_min hr hw₁, (min_le_left _ _).trans hr4, fun w ⟨hw, hwlt⟩ i hsf hψ => ?_⟩
  obtain ⟨hwr, hww₁⟩ := lt_min_iff.1 hwlt
  have hw4 : w ≤ 1 / 4 := hwr.le.trans hr4
  set U := levelFun w v φ ψ
  have hU : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ U := hd.contMDiff_levelFun hw hw4
  have ht : P.AreLevelsTransversal U := hwidth w ⟨hw, hww₁⟩
  set L := P.levelSlice U i
  obtain ⟨hfin, χ, hχ⟩ := exists_hasEulerChar_levelSlice hN hU ht i
  -- the cases on the edge
  have hcase {x : N} (hx : x ∈ L) :
      (|turn (φ x)| < w ∧ |turn (ψ x)| < w) ∨ φ x = 1 ∨ ψ x = 1 := by
    obtain ⟨A, B, -, -, -, h⟩ := hd.mfderiv_levelFun_cases hw hw4 hx.1 hx.2
    rcases h with h | h | h
    · exact .inl ⟨h.1, h.2.1⟩
    · exact .inr (.inl h.1)
    · exact .inr (.inr h.1)
  have hboth {x : N} (hx : x ∈ L) : ¬ (φ x = 1 ∧ ψ x = 1) := fun ⟨h1, h2⟩ => by
    have := (hd.mem_doubleSum_iff hw hw4 hx.1).1 ⟨hx.1, i, hx.2⟩
    rw [h1, h2, sub_self, abs_zero] at this
    norm_num at this
  -- a component of positive Euler characteristic meets the rim of the first sheet
  have hdisc (x : L) {a : ℤ} (ha : HasEulerChar (connectedComponent x) a) (hpos : 0 < a) :
      ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
        f '' closedBall 0 1 = Subtype.val '' connectedComponent x ∧
        f '' sphere 0 1 = {y ∈ Subtype.val '' connectedComponent x | P.height y = 0} := by
    obtain ⟨b, hb, -, h1, h0⟩ := exists_hasEulerChar_component_levelSlice hN hU ht i x
    refine exists_disc_levelSlice hN hU ht i x ha hpos ?_
    by_contra! hno
    have := h0 hno (hsf.isEmpty_connectedComponent x)
    rw [← ha.unique hb] at this
    omega
  have hmeet (x : L) {a : ℤ} (ha : HasEulerChar (connectedComponent x) a) (hpos : 0 < a) :
      ∃ z ∈ connectedComponent x, z.1 ∈ P.rim φ := by
    obtain ⟨f, hf, hfi, hfA, hfS⟩ := hdisc x ha hpos
    have hfL : MapsTo f (closedBall 0 1) L := fun z hz => by
      obtain ⟨y, -, hy⟩ := hfA.le (mem_image_of_mem f hz)
      exact hy ▸ y.2
    by_contra! hno
    refine hψ f hf (fun z hz => (hfL hz).1) hfi fun z hz => ?_
    obtain ⟨⟨y, hy, hyz⟩, h0⟩ := hfS.le (mem_image_of_mem f hz)
    have hzL := hfL (sphere_subset_closedBall hz)
    rcases hcase hzL with ⟨h1, h2⟩ | h | h
    · obtain ⟨T, hT, hTc, hzT, t, htT, ht1⟩ := hjoin w ⟨hw, hwr⟩ i (f z) h0 h1 h2 hzL
      have htx : t ∈ connectedComponentIn L x := by
        rw [connectedComponentIn_eq (show f z ∈ connectedComponentIn L x from
          connectedComponentIn_eq_image x.2 ▸ ⟨y, hy, hyz⟩)]
        exact hTc.subset_connectedComponentIn hzT (hT.trans inter_subset_right) htT
      obtain ⟨t', ht', rfl⟩ := connectedComponentIn_eq_image x.2 ▸ htx
      exact absurd ⟨(hT htT).1, ht1⟩ (hno t' ht')
    · exact absurd ⟨h0, h⟩ (hyz ▸ hno y hy)
    · exact ⟨⟨h0, h⟩, hzL⟩
  refine ⟨χ, hχ, fun hΓ => ?_, fun hφ hno => ?_⟩
  · let c : Set L → ℤ := fun C => if ∃ z ∈ C, z.1 ∈ P.rim φ then 1 else 0
    obtain ⟨a, ha, hle⟩ := exists_hasEulerChar_of_components hfin c fun x => by
      obtain ⟨b, hb, -, h1, h0⟩ := exists_hasEulerChar_component_levelSlice hN hU ht i x
      refine ⟨b, hb, ?_⟩
      simp only [c]
      split_ifs with h
      · exact h1 (h.imp fun z hz => ⟨hz.1, hz.2.1⟩)
      · exact not_lt.1 fun hpos => h (hmeet x hb hpos)
    rw [hχ.unique ha]
    refine hle.trans ?_
    simp only [c, Finset.sum_boole]
    norm_cast
    refine Finset.card_le_one.2 fun C hC C' hC' => ?_
    obtain ⟨hC, z, hz, hzφ⟩ := Finset.mem_filter.1 hC
    obtain ⟨hC', z', hz', hzφ'⟩ := Finset.mem_filter.1 hC'
    obtain ⟨x, rfl⟩ := hfin.mem_toFinset.1 hC
    obtain ⟨x', rfl⟩ := hfin.mem_toFinset.1 hC'
    rw [connectedComponent_eq hz, connectedComponent_eq hz']
    refine connectedComponent_eq ?_
    have hΓ' : IsPreconnected (Subtype.val ⁻¹' P.rim φ : Set L) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rwa [Subtype.image_preimage_coe, inter_comm])
    exact hΓ'.subset_connectedComponent hzφ hzφ'
  · obtain ⟨a, ha, hle⟩ := exists_hasEulerChar_of_components hfin (fun _ => 0) fun x => by
      obtain ⟨b, hb, -⟩ := exists_hasEulerChar_component_levelSlice hN hU ht i x
      refine ⟨b, hb, not_lt.1 fun hpos => ?_⟩
      obtain ⟨f, hf, hfi, hfA, hfS⟩ := hdisc x hb hpos
      have hfL : MapsTo f (closedBall 0 1) L := fun z hz => by
        obtain ⟨y, -, hy⟩ := hfA.le (mem_image_of_mem f hz)
        exact hy ▸ y.2
      have hfs {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : f z ∈ P.edge ∧ f z ∈ L :=
        ⟨(hfS.le (mem_image_of_mem f hz)).2, hfL (sphere_subset_closedBall hz)⟩
      have hS : IsPreconnected (f '' sphere 0 1) :=
        (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).image f
          (hf.mono sphere_subset_closedBall)
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS _ _
        (isClosed_eq hd.isSheet_left.contMDiff.continuous continuous_const)
        (isClosed_eq hd.isSheet_right.contMDiff.continuous continuous_const)
        (by
          rintro _ ⟨z, hz, rfl⟩
          exact (hcase (hfs hz).2).resolve_left fun h => hno _ (hfs hz).1 h.1 h.2)
        (eq_empty_of_forall_notMem (by
          rintro _ ⟨⟨z, hz, rfl⟩, h⟩
          exact hboth (hfs hz).2 h)) with h | h
      · exact hφ f hf (fun z hz => (hfL hz).1) hfi fun z hz =>
          ⟨⟨(hfs hz).1, h (mem_image_of_mem f hz)⟩, (hfs hz).2⟩
      · exact hψ f hf (fun z hz => (hfL hz).1) hfi fun z hz =>
          ⟨⟨(hfs hz).1, h (mem_image_of_mem f hz)⟩, (hfs hz).2⟩
    rw [hχ.unique ha]
    exact hle.trans (by simp)

section

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The levels on the first sheet, off the windows. -/
theorem levelFun_eq_iff_left (hd : P.IsLiftedPair φ ψ v V) {w : ℝ} (hw : 0 < w) (hw4 : w ≤ 1 / 4)
    {x : N} (hx : 0 ≤ P.height x) (h1 : φ x = 1) (i : ℤ) :
    levelFun w v φ ψ x = i + 1 / 2 ↔ v x ∈ Icc (i + w) (i + 1 - w) := by
  have hψ := hd.isSheet_right.norm_eq_one x hx
  have hb : (‖ψ x‖ : ℂ) * (Circle.exp (2 * π * -v x) : ℂ) = ψ x := by
    have := hd.eq x (hd.side_subset hx)
    rw [h1, hψ, norm_one, Complex.ofReal_one, mul_one, mul_one] at this
    rw [hψ, Complex.ofReal_one, mul_neg, Circle.exp_neg, Circle.coe_inv,
      eq_comm, ← mul_right_inj' (Circle.coe_ne_zero (Circle.exp (2 * π * v x))), mul_comm, ← this]
    simp
  have h0 := stair_intCast (w := w) 0
  rw [Int.cast_zero, zero_add] at h0
  rw [hd.levelFun_eq (hd.side_subset hx) hb, neg_add_cancel, h0]
  have := stair_eq_intCast_iff hw hw4 (θ := -v x) (m := -i)
  push_cast at this
  constructor
  · intro h
    obtain ⟨h2, h3⟩ := this.1 (by linarith)
    constructor <;> linarith
  · intro ⟨h2, h3⟩
    rw [this.2 ⟨by linarith, by linarith⟩]
    ring

/-- The levels on the second sheet, off the windows. -/
theorem levelFun_eq_iff_right (hd : P.IsLiftedPair φ ψ v V) {w : ℝ} (hw : 0 < w) (hw4 : w ≤ 1 / 4)
    {x : N} (hx : 0 ≤ P.height x) (h1 : ψ x = 1) (i : ℤ) :
    levelFun w v φ ψ x = i + 1 / 2 ↔ v x ∈ Icc (i + w) (i + 1 - w) := by
  have h0 := stair_intCast (w := w) 0
  rw [Int.cast_zero, zero_add] at h0
  rw [hd.levelFun_eq (b := 0) (hd.side_subset hx) (by simp [h1]), zero_add, h0]
  have := stair_eq_intCast_iff hw hw4 (θ := v x) (m := i + 1)
  push_cast at this
  constructor
  · intro h
    obtain ⟨h2, h3⟩ := this.1 (by linarith)
    constructor <;> linarith
  · intro ⟨h2, h3⟩
    rw [this.2 ⟨by linarith, by linarith⟩]
    ring

end

end FurtherTheorems.ZeroSurgery

end
