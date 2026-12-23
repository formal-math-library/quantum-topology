/-
A sutured manifold whose interior lies in a closed manifold as a side in it.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Bridge.Proofs.Sutured.PieceBridge.Model
import Canon.Lemmas.GaugeAnalysis.Closure.Dual
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Line

/-!
# Sutured manifolds as sides

The interior of a sutured manifold `M` without tori lies in a closed manifold.  Then `M` is pushed
along a collar into its interior, and becomes the side of a function which is a function of the
depth in the collar and constant elsewhere.

## Main definitions and results

* `MonopoleKnot.Sides.sideLevel`: the function of the depth.
* `MonopoleKnot.Sides.exists_isSideCopy`: the side is a copy of `M`.
-/

open Set Filter Function Topology Canon
open scoped Manifold ContDiff
open Manifold (halfLineCoord halfLineMk halfLineMap)
open Sutured (SuturedManifold)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

/-- The level of the side at the depth `t`: it is `2 (t - 1)` near `1`, and `-1` and `1` further
out and in. -/
def sideLevel (t : ℝ) : ℝ := seamHeight (2 * (t - 1)) - 1

/-- The level is smooth. -/
theorem contDiff_sideLevel : ContDiff ℝ ∞ sideLevel :=
  (contDiff_seamHeight.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub contDiff_const

/-- Near the edge the level is linear. -/
theorem sideLevel_of_mem {t : ℝ} (ht : t ∈ Icc (3 / 4 : ℝ) (5 / 4)) :
    sideLevel t = 2 * (t - 1) := by
  rw [sideLevel, seamHeight_of_abs_le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
  ring

/-- Far out the level is `-1`. -/
theorem sideLevel_of_le {t : ℝ} (ht : t ≤ 1 / 2) : sideLevel t = -1 := by
  rw [sideLevel, seamHeight_of_le (by linarith), zero_sub]

/-- Far in the level is `1`. -/
theorem sideLevel_of_ge {t : ℝ} (ht : 3 / 2 ≤ t) : sideLevel t = 1 := by
  rw [sideLevel, seamHeight_of_ge (by linarith)]
  norm_num

/-- The level has the sign of `t - 1`. -/
theorem sideLevel_sign (t : ℝ) : (t < 1 → sideLevel t < 0) ∧ (1 < t → 0 < sideLevel t) :=
  ⟨fun h => sub_neg.2 ((seamHeight_sign _).1 (by linarith)).2,
    fun h => sub_pos.2 ((seamHeight_sign _).2 (by linarith)).1⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {oY : Manifold.Orientation (𝓡 3) Y}

/-- **A sutured manifold as a side.** -/
theorem exists_isSideCopy (K : BoundaryCollar M) (hT : γ.tori = ∅) {j : M → Y}
    (hj : ∀ m ∈ (𝓡∂ 3).interior M, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ j m)
    (hinj : InjOn j ((𝓡∂ 3).interior M)) (ho : ∀ m ∈ (𝓡∂ 3).interior M, o.PreservesAt oY j m) :
    ∃ (h s : Y → ℝ) (e : M → Y), Chartwise.IsCompactSide h ∧ γ.IsSideCopy oY h s e ∧
      (∀ t, 0 < t → ∀ m, h (j (K.lift (t, m))) = sideLevel t) ∧
      (∀ m ∈ (𝓡∂ 3).interior M, m ∉ range K.toFun → h (j m) = 1) ∧
      (∀ y ∉ j '' (𝓡∂ 3).interior M, h y = -1) ∧
      ∀ m : (𝓡∂ 3).boundary M, e m = j (K.lift (1, m)) ∧ s (e m) = γ.boundaryCoordinate m := by
  have hbc : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    ((𝓡∂ 3).isClosed_boundary (M := M) (n := ∞) (by simp)).isCompact
  have hc := K.isOpenEmbedding.injective
  have hmk : ∀ {t : ℝ}, 0 ≤ t → halfLineCoord (halfLineMk t) = t :=
    Manifold.halfLineCoord_mk_of_nonneg
  -- the part of `M` off a small collar
  let C : Set M := (K.toFun '' {q | halfLineCoord q.1 < 1 / 2})ᶜ
  have hC : IsCompact C := ((K.isOpenEmbedding.isOpenMap _ (isOpen_lt
    (Manifold.continuous_halfLineCoord.comp continuous_fst)
      continuous_const)).isClosed_compl).isCompact
  have hint : ∀ m ∈ C, m ∈ (𝓡∂ 3).interior M := fun m hm => by
    refine ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint m).resolve_right fun hb => hm ?_
    refine ⟨(halfLineMk 0, ⟨m, hb⟩), ?_, K.apply_zero ⟨m, hb⟩⟩
    rw [mem_ofPred_eq, hmk le_rfl]
    norm_num
  -- the height
  let J : interiorPart M → Y := fun m => j m
  have hJ : IsLocalDiffeomorph (𝓡∂ 3) (𝓡 3) ∞ J := fun m =>
    (Manifold.isLocalDiffeomorph_subtype_val _ m).comp _ _ (hj m m.2)
  have hJi : Injective J := fun a b e => Subtype.ext (hinj a.2 b.2 e)
  let η : M → ℝ := extend K.toFun (fun q => sideLevel (halfLineCoord q.1) - 1) 0
  have hη : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ η := Manifold.contMDiff_extend_zero K.isLocalDiffeomorph hc
    ((contDiff_sideLevel.sub contDiff_const).contMDiff.comp
      (Manifold.contMDiff_halfLineCoord.comp contMDiff_fst))
    ((Manifold.isCompact_halfLineCoord_le (3 / 2)).prod isCompact_univ) fun q hq => by
      rw [sideLevel_of_ge (not_le.1 fun h => hq ⟨h, mem_univ _⟩).le, sub_self]
  have hηc : ∀ q, η (K.toFun q) = sideLevel (halfLineCoord q.1) - 1 := hc.extend_apply _ _
  have hηo : ∀ m ∉ range K.toFun, η m = 0 := fun m hm => extend_apply' _ _ _ hm
  let h : Y → ℝ := fun y => -1 + extend J (fun m => η m + 2) 0 y
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := by
    refine contMDiff_const.add (Manifold.contMDiff_extend_zero_of_isClosed_image hJ hJi
      (K := Subtype.val ⁻¹' C) ((hη.comp contMDiff_subtype_val).add contMDiff_const) ?_
        fun m hm => ?_)
    · rw [show J '' (Subtype.val ⁻¹' C) = j '' C from ?_]
      · exact (hC.image_of_continuousOn fun m hm =>
          (hj m (hint m hm)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
      · exact Subset.antisymm (fun y ⟨m, hm, e⟩ => ⟨m, hm, e⟩)
          fun y ⟨m, hm, e⟩ => ⟨⟨m, hint m hm⟩, hm, e⟩
    · obtain ⟨q, hq, e⟩ := notMem_compl_iff.1 hm
      rw [← e, hηc, sideLevel_of_le (le_of_lt hq)]
      norm_num
  have hhi : ∀ m ∈ (𝓡∂ 3).interior M, h (j m) = 1 + η m := fun m hm => by
    rw [show h (j m) = -1 + (η m + 2) from congrArg (-1 + ·) (hJi.extend_apply _ _ ⟨m, hm⟩)]
    ring
  have hho : ∀ y ∉ j '' (𝓡∂ 3).interior M, h y = -1 := fun y hy => by
    rw [show h y = -1 + 0 from congrArg (-1 + ·) (extend_apply' _ _ _ fun ⟨m, e⟩ =>
      hy ⟨m, m.2, e⟩), add_zero]
  have hhc : ∀ q, 0 < halfLineCoord q.1 → h (j (K.toFun q)) = sideLevel (halfLineCoord q.1) :=
    fun q hq => by rw [hhi _ (K.isInteriorPoint _ _ hq), hηc]; ring
  have hhl : ∀ t, 0 < t → ∀ m, h (j (K.lift (t, m))) = sideLevel t := fun t ht m => by
    have := hhc (halfLineMk t, m) (by rwa [hmk ht.le])
    rwa [hmk ht.le] at this
  -- the push
  obtain ⟨Φ, hΦm, hΦ1, hΦ3⟩ := Manifold.exists_diffeomorph_shift_eq_id (a := 1) one_pos
  have hΦ0 : Φ 0 = 1 := by rw [hΦ1 0 zero_le_one, zero_add]
  have hnn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => by linarith [hΦm.monotone ht]
  let p : M → M := Manifold.collarTwist K.toFun Φ
  have hp : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ p :=
    Manifold.contMDiff_collarTwist K.isLocalDiffeomorph hc Φ.contMDiff.contDiff hnn hΦ3
  have hp0 : ∀ y : (𝓡∂ 3).boundary M, p y = K.lift (1, y) := fun y => by
    conv_lhs => rw [← K.apply_zero y]
    exact (Manifold.collarTwist_apply hc Φ _).trans (by
      rw [Manifold.halfLineMap_mk Φ le_rfl, hΦ0]; rfl)
  have hpr : range p = (K.toFun '' {q | halfLineCoord q.1 < 1})ᶜ := by
    rw [← hΦ0]
    exact Manifold.range_collarTwist_of_strictMono hc Φ hΦm (by rw [hΦ0]; exact zero_le_one)
  have hpi : ∀ m ∈ range p, m ∈ (𝓡∂ 3).interior M := fun m hm => hint m fun ⟨q, hq, e⟩ =>
    hpr.subset hm ⟨q, show halfLineCoord q.1 < 1 from lt_trans (b := 1 / 2) hq one_half_lt_one, e⟩
  have hpinj : Injective p := Manifold.injective_collarTwist hc hnn hΦm.injective.injOn
  have hηs : ∀ m, (0 ≤ 1 + η m ↔ m ∈ range p) ∧ (1 + η m = 0 → ∃ y, K.lift (1, y) = m) := by
    intro m
    rw [hpr]
    by_cases hmr : m ∈ range K.toFun
    · obtain ⟨q, rfl⟩ := hmr
      rw [hηc, add_sub_cancel, mem_compl_iff, hc.mem_set_image]
      obtain ⟨h1, h2⟩ := sideLevel_sign (halfLineCoord q.1)
      refine ⟨⟨fun h3 h4 => (h1 h4).not_ge h3, fun h3 => ?_⟩, fun h3 => ⟨q.2, ?_⟩⟩
      · rcases (not_lt.1 (show ¬halfLineCoord q.1 < 1 from h3)).eq_or_lt with h4 | h4
        · rw [← h4, sideLevel_of_mem (by norm_num)]
          norm_num
        · exact (h2 h4).le
      · rcases lt_trichotomy (halfLineCoord q.1) 1 with h4 | h4 | h4
        · exact absurd h3 (h1 h4).ne
        · exact congrArg K.toFun (Prod.ext (by rw [← h4, Manifold.halfLineMk_coord]) rfl)
        · exact absurd h3 (h2 h4).ne'
    · rw [hηo m hmr, add_zero]
      exact ⟨iff_of_true zero_le_one fun ⟨q, _, e⟩ => hmr ⟨q, e⟩, fun h => absurd h one_ne_zero⟩
  have hzero : ∀ y, h y = 0 → ∃ m : (𝓡∂ 3).boundary M, j (p m) = y := fun y hy => by
    by_cases hyj : y ∈ j '' (𝓡∂ 3).interior M
    · obtain ⟨m, hm, rfl⟩ := hyj
      obtain ⟨a, ha⟩ := (hηs m).2 ((hhi m hm).symm.trans hy)
      exact ⟨a, congrArg j ((hp0 a).trans ha)⟩
    · rw [hho y hyj] at hy
      norm_num at hy
  have heinj : Injective fun m => j (p m) := fun a b e =>
    hpinj (hinj (hpi _ (mem_range_self a)) (hpi _ (mem_range_self b)) e)
  have hpint : ∀ x, p x ∈ (𝓡∂ 3).interior M := fun x => hpi _ (mem_range_self x)
  have hes : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ fun m => j (p m) := fun x =>
    (hj _ (hpint x)).contMDiffAt.comp x (hp x)
  let s : Y → ℝ := extend (fun m : (𝓡∂ 3).boundary M => j (p m)) γ.boundaryCoordinate 0
  have hs : ∀ m : (𝓡∂ 3).boundary M, s (j (p m)) = γ.boundaryCoordinate m :=
    Injective.extend_apply (heinj.comp Subtype.val_injective) _ _
  have hbd : ∀ q, halfLineCoord q.1 = 0 → K.toFun q ∈ (𝓡∂ 3).boundary M := fun q hq => by
    rw [show q = (halfLineMk 0, q.2) from Prod.ext (by rw [← hq, Manifold.halfLineMk_coord]) rfl,
      K.apply_zero]
    exact q.2.2
  have hΦ0' : 0 ≤ Φ 0 := by rw [hΦ0]; exact zero_le_one
  refine ⟨h, s, fun m => j (p m), ⟨hh, fun y hy => ?_, ?_⟩, ⟨hes, fun x => ?_, ?_, ?_, ?_,
    fun x hx => ?_, hT, 1, ⟨one_pos, le_rfl⟩, fun i z t ht => ?_, fun x hx => ?_, fun x hx => ?_⟩,
    hhl, fun m hm hmr => ?_, hho, fun m => ?_⟩
  · obtain ⟨m, rfl⟩ := hzero y hy
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => j (K.lift (1 + t, m))) 0 := by
      refine (((K.isLocalDiffeomorphAt_lift (v := (1, m)) one_pos).comp _ _ (hj _
        (K.lift_mem_interior one_pos))).contMDiffAt.comp_of_eq (f := fun t : ℝ => (1 + t, m)) ?_
          (by rw [add_zero])).mdifferentiableAt (by simp)
      exact (contDiff_const.add contDiff_id).contMDiff.contMDiffAt.prodMk contMDiffAt_const
    have h2 : HasDerivAt (h ∘ fun t : ℝ => j (K.lift (1 + t, m))) 2 0 := by
      refine ((hasDerivAt_id (0 : ℝ)).const_mul 2).congr_deriv (mul_one 2)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show (-(1 / 4) : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
      rw [comp_apply, hhl _ (by linarith [ht.1]), sideLevel_of_mem ⟨by linarith [ht.1],
        by linarith [ht.2]⟩, add_sub_cancel_left, id]
    obtain ⟨w, hw⟩ := Sutured.mem_range_mfderiv_of_curve ((hh _).mdifferentiableAt (by simp)) h1
      (show _ = j (p m) by rw [add_zero, hp0]) h2
    exact fun h0 => two_ne_zero (α := ℝ) (hw.symm.trans (by rw [h0]; rfl))
  · exact (isClosed_le continuous_const hh.continuous).isCompact
  · rw [show (fun m => j (p m)) = j ∘ p from rfl, mfderiv_comp x
      ((hj _ (hpint x)).mdifferentiableAt (by simp)) ((hp x).mdifferentiableAt (by simp))]
    refine ((hj _ (hpint x)).mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
    by_cases hx : x ∈ K.toFun '' {q | halfLineCoord q.1 = 0}
    · obtain ⟨q, hq, rfl⟩ := hx
      exact Sutured.injective_mfderiv_twist K.isLocalDiffeomorph hc Φ hnn hΦ1 hp q hq
    · exact ((Manifold.isLocalDiffeomorphAt_collarTwist_of_notMem_zero K.isLocalDiffeomorph hc Φ
        hΦm hΦ0' hΦ3 hx).mfderivToContinuousLinearEquiv (by simp)).injective
  · exact (hes.continuous.isClosedEmbedding heinj).isEmbedding
  · ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, rfl⟩
      rw [mem_ofPred_eq, hhi _ (hpint x), (hηs _).1]
      exact mem_range_self x
    · by_cases hyj : y ∈ j '' (𝓡∂ 3).interior M
      · obtain ⟨m, hm, rfl⟩ := hyj
        obtain ⟨x, rfl⟩ := (hηs m).1.1 ((hhi m hm).subst hy)
        exact mem_range_self x
      · rw [mem_ofPred_eq, hho y hyj] at hy
        norm_num at hy
  · ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      change h (j (p (⟨x, hx⟩ : (𝓡∂ 3).boundary M))) = 0
      rw [hp0, hhl 1 one_pos, sideLevel_of_mem (by norm_num), sub_self, mul_zero]
    · obtain ⟨m, e⟩ := hzero y hy
      exact ⟨m, m.2, e⟩
  · refine (ho _ (hpint x)).comp (o.preservesAt_collarTwist_of_notMem_zero K.isLocalDiffeomorph hc
      Φ hΦm hΦ0' hΦ3 ?_) ((hj _ (hpint x)).mdifferentiableAt (by simp))
      ((hp x).mdifferentiableAt (by simp))
    rintro ⟨q, hq, rfl⟩
    exact ((𝓡∂ 3).disjoint_interior_boundary (M := M)).ne_of_mem hx (hbd q hq) rfl
  · rw [show γ.collar i (z, t) = γ.collarToBoundary i (z, t) from rfl, hs,
      γ.boundaryCoordinate_apply, Sutured.Profile.saturate_of_abs_le
        ((abs_le.2 ht).trans (by norm_num)), one_mul]
  · exact ((boundaryCoordinate_bounds ⟨x, γ.isSide_rPlus.subset_boundary hx⟩).1 hx).trans_eq
      (hs ⟨x, _⟩).symm
  · exact (hs ⟨x, _⟩).trans_le
      ((boundaryCoordinate_bounds ⟨x, γ.isSide_rMinus.subset_boundary hx⟩).2 hx)
  · rw [hhi m hm, hηo m hmr, add_zero]
  · exact ⟨congrArg j (hp0 m), hs m⟩

end FurtherProofs.MonopoleKnot.Sides
