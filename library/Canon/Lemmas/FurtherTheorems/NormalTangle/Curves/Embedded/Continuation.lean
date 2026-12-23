/-
Framed curves of the cube, continued by vertical half-lines.
-/
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.Lemmas.Bordism.Higher.Tangent
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Embedded.EndFrames
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Embedded.Vertical

/-!
# Curves of the cube continued beyond it

## Main definitions

* `FurtherTheorems.FramedCurves.continuation f`: the curves `f` in the cube together with the vertical
  half-lines below and above it that start at their ends.

## Main results

* `FurtherTheorems.FramedCurves.IsCubeTangle.exists_framedCurves`: every framed tangle of the closed
  cube is isotopic to the part in the cube of a `FramedCurves`.
-/

open Set Function Filter Topology HigherBord FloerAnalysis.OneManifold
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {W : Type*}

/-- The nearest height in the cube. -/
def clampHeight (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clampHeight_mem (t : ℝ) : clampHeight t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clampHeight_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clampHeight t = t := by
  rw [clampHeight, min_eq_right ht.2, max_eq_right ht.1]

theorem clampHeight_of_nonpos {t : ℝ} (ht : t ≤ 0) : clampHeight t = 0 :=
  max_eq_left ((min_le_right _ _).trans ht)

theorem clampHeight_of_one_le {t : ℝ} (ht : 1 ≤ t) : clampHeight t = 1 := by
  rw [clampHeight, min_eq_left ht, max_eq_right zero_le_one]

theorem continuous_clampHeight : Continuous clampHeight := by
  unfold clampHeight
  fun_prop

theorem mapCoord_clampHeight {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x height ∈ Icc (0 : ℝ) 1) :
    mapCoord height clampHeight x = x := PiLp.ext fun i => by
  rcases eq_or_ne i height with rfl | hi
  · rw [mapCoord_self, clampHeight_of_mem hx]
  · rw [mapCoord_of_ne hi]

/-- The curves `f` in the cube, with the vertical half-lines below and above it that start at their
ends. -/
def continuation (f : W → EuclideanSpace ℝ (Fin (k + 2))) : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
  mapCoord height clampHeight ⁻¹' range f

variable [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
  {f : W → EuclideanSpace ℝ (Fin (k + 2))}
  {e : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- The curves reach the bottom and the top at their ends only. -/
theorem IsVertical.isBoundaryPoint (hv : IsVertical f) {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ)) {w : W}
    (hw : f w height = c) : (𝓡∂ 1).IsBoundaryPoint w := by
  by_contra hw'
  have := hv.height_mem w (((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint w).2 hw')
  rw [hw] at this
  rcases hc with rfl | rfl <;> simp at this

/-- Near the bottom and the top, and beyond, the continued curves are vertical lines. -/
theorem IsVertical.exists_mem_continuation_iff (hv : IsVertical f) :
    ∃ δ > 0, ∀ c ∈ ({0, 1} : Set ℝ), ∀ x : EuclideanSpace ℝ (Fin (k + 2)),
      |clampHeight (x height) - c| < δ →
        (x ∈ continuation f ↔ ∃ r, place r c ∈ range f ∧ x = place r (x height)) := by
  obtain ⟨δ, hδ, h⟩ := hv.exists_pos
  refine ⟨δ, hδ, fun c hc x hx => ?_⟩
  have hh : mapCoord height clampHeight x height = clampHeight (x height) := mapCoord_self _
  have hn : ∀ i : Fin (k + 1), mapCoord height clampHeight x i.castSucc = x i.castSucc := fun i =>
    mapCoord_of_ne (Fin.castSucc_ne_last _) _
  refine (h c hc _ (hh ▸ clampHeight_mem _) (hh ▸ hx)).trans (exists_congr fun r =>
    and_congr_right fun _ => ⟨fun h' => ext_coords (place_height _ _).symm ?_ fun j => ?_,
      fun h' => ext_coords (place_height _ _).symm ?_ fun j => ?_⟩)
  · rw [place_row, ← place_row (k := k) r (mapCoord height clampHeight x height), ← h']
    exact (hn _).symm
  · rw [place_depth, ← place_depth (k := k) r (mapCoord height clampHeight x height) j, ← h']
    exact (hn _).symm
  · rw [place_row]
    exact (hn _).trans (by rw [h']; exact place_row _ _)
  · rw [place_depth]
    exact (hn _).trans (by rw [h']; exact place_depth _ _ _)

/-- The points of the curves belong to their continuation. -/
theorem IsCubeTangle.mem_continuation (h : IsCubeTangle f e) (w : W) : f w ∈ continuation f :=
  ⟨w, (mapCoord_clampHeight (h.mem_Icc w height)).symm⟩

/-- An equation of the curves vanishes on their velocities. -/
private theorem fderiv_eq_zero (h : IsCubeTangle f e)
    {F : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → ℝ} (hF : ContDiff ℝ ∞ F) {w : W}
    (h0 : ∀ᶠ w' in 𝓝 w, F (f w') = 0) (v : TangentSpace (𝓡∂ 1) w) :
    fderiv ℝ F (f w) (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f w v) = 0 := by
  have h1 : (fun w => F (f w)) =ᶠ[𝓝 w] fun _ => 0 := h0
  rw [← mfderiv_comp_apply (hF.differentiable (by simp)) ((h.contMDiff w).mdifferentiableAt
    (by simp)), h1.mfderiv_eq, mfderiv_const]
  rfl

variable [CompactSpace W]

/-- The horizontal coordinates. -/
private def horizontal (k : ℕ) : EuclideanSpace ℝ (Fin (k + 2)) →L[ℝ] Fin (k + 1) → ℝ :=
  ContinuousLinearMap.pi fun i => EuclideanSpace.proj (𝕜 := ℝ) i.castSucc

/-- Beyond the bottom and the top the continued curves are vertical lines, and the curves are
tangent to them. -/
private theorem isLocalEquation_horizontal (hv : IsVertical f) (h : IsCubeTangle f e)
    {x : EuclideanSpace ℝ (Fin (k + 2))} {w : W} (hw : f w = mapCoord height clampHeight x)
    (hx : x height ∉ Ioo (0 : ℝ) 1) :
    IsLocalEquation (continuation f) x (fun y => horizontal k y - horizontal k x) ∧
      ∀ v, horizontal k (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f w v) = 0 := by
  obtain ⟨δ, hδ, hm⟩ := hv.exists_mem_continuation_iff
  obtain ⟨c, hc, hxc⟩ : ∃ c ∈ ({0, 1} : Set ℝ), clampHeight (x height) = c := by
    rcases le_or_gt (x height) 0 with h0 | h0
    · exact ⟨0, by simp, clampHeight_of_nonpos h0⟩
    · exact ⟨1, by simp, clampHeight_of_one_le (not_lt.1 fun h1 => hx ⟨h0, h1⟩)⟩
  have hL : ∀ y, fderiv ℝ (fun y => horizontal k y - horizontal k x) y = horizontal k := fun y =>
    ((horizontal k).hasFDerivAt.sub_const _).fderiv
  have hLc : ContDiff ℝ ∞ fun y => horizontal k y - horizontal k x :=
    (horizontal k).contDiff.sub contDiff_const
  have hR : {r | (place r c : EuclideanSpace ℝ (Fin (k + 2))) ∈ range f}.Finite :=
    ((finite_boundary W).image fun p => f p row).subset fun r ⟨p, hp⟩ =>
      ⟨p, hv.isBoundaryPoint hc (by rw [hp, place_height]), show f p row = r by rw [hp, place_row]⟩
  let U : Set (EuclideanSpace ℝ (Fin (k + 2))) := {y | |clampHeight (y height) - c| < δ ∧
    y row ∉ {r | (place r c : EuclideanSpace ℝ (Fin (k + 2))) ∈ range f} \ {x row}}
  have hU : IsOpen U := by
    refine (isOpen_lt (((continuous_clampHeight.comp (EuclideanSpace.proj (𝕜 := ℝ)
      height).continuous).sub continuous_const).abs) continuous_const).inter ?_
    exact (hR.subset sdiff_subset).isClosed.isOpen_compl.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) row).continuous
  obtain ⟨r, hr, hxr⟩ := (hm c hc x (by simpa [hxc])).1 ⟨w, hw⟩
  have hr' : x row = r := by rw [hxr, place_row]
  have hMU : ∀ y ∈ U, y ∈ continuation f ↔ horizontal k y - horizontal k x = 0 := fun y hy => by
    refine (hm c hc y hy.1).trans ⟨fun ⟨r', hr'', hyr⟩ => ?_, fun h0 => ⟨r, hr, ?_⟩⟩
    · have h1 : y row = r' := by rw [hyr, place_row]
      obtain rfl : r' = r := by_contra fun hne => hy.2 ⟨by rwa [h1], by simpa [h1, hr']⟩
      refine sub_eq_zero.2 (funext fun i => ?_)
      change y i.castSucc = x i.castSucc
      rw [hyr, hxr]
      simp [place]
    · have h1 : ∀ i : Fin (k + 1), y i.castSucc = x i.castSucc := congrFun (sub_eq_zero.1 h0)
      exact ext_coords (place_height _ _).symm ((h1 _).trans (hr'.trans (place_row _ _).symm))
        fun j => (h1 _).trans (by rw [hxr, place_depth, place_depth])
  have hfU : f w ∈ U := by
    have h1 : f w height = c := by rw [hw, mapCoord_self, hxc]
    refine ⟨?_, fun h2 => h2.2 ?_⟩
    · rw [h1, clampHeight_of_mem (h1 ▸ h.mem_Icc w height), sub_self, abs_zero]
      exact hδ
    · rw [hw]
      exact mapCoord_of_ne (Fin.castSucc_ne_last _) _
  refine ⟨⟨hLc, ?_, U, hU, ⟨by simpa [hxc], fun h => h.2 rfl⟩, ?_⟩, fun v => ?_⟩
  · rw [hL]
    exact fun z => ⟨WithLp.toLp 2 (Fin.snoc z 0), funext fun i => by simp [horizontal]⟩
  · ext y
    exact and_congr_left (hMU y)
  · rw [← hL (f w)]
    refine fderiv_eq_zero h hLc ?_ v
    filter_upwards [h.contMDiff.continuous.continuousAt.eventually (hU.mem_nhds hfU)] with w' hw'
    exact (hMU _ hw').1 (h.mem_continuation w')

/-- At their ends the curves are orthogonal to the bottom and the top. -/
theorem IsVertical.exists_cross_eq (hv : IsVertical f) (h : IsCubeTangle f e) {p : W}
    (hp : (𝓡∂ 1).IsBoundaryPoint p) :
    ∃ c : ℝ, FieldTheoryResults.FramedCurves.cross (e p) = c • up k := by
  have hx : f p height ∉ Ioo (0 : ℝ) 1 := by
    rcases h.height_eq p hp with h0 | h0 <;> simp [h0]
  have h1 := (isLocalEquation_horizontal hv h (mapCoord_clampHeight (h.mem_Icc p height)).symm hx).2
    (EuclideanSpace.single 0 1)
  obtain ⟨c, hc⟩ := h.exists_smul_cross p (EuclideanSpace.single 0 1)
  have hc0 : c ≠ 0 := fun h0 => one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0)
    (h.injective_mfderiv p (hc.trans (by rw [h0, zero_smul, map_zero]; rfl))))
  rw [hc] at h1
  have h2 := (smul_eq_zero.1 ((map_smul (horizontal k) c _).symm.trans h1)).resolve_left hc0
  refine ⟨FieldTheoryResults.FramedCurves.cross (e p) height, PiLp.ext fun i => ?_⟩
  induction i using Fin.lastCases with
  | last => simp [up]
  | cast i => exact (congrFun h2 i).trans (by simp [up, height, Fin.castSucc_ne_last])

/-- Beyond the bottom and the top the continued curves are vertical lines over a row of points. -/
private theorem exists_isStandard (hv : IsVertical f) {σ : W → Bool}
    (hσ : ∀ w, (𝓡∂ 1).IsBoundaryPoint w → e w = signFrame (σ w)) {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ))
    {s : Set ℝ} (hs : ∀ t ∈ s, clampHeight t = c)
    {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    (hg : ∀ x w, f w = mapCoord height clampHeight x → g x = e w) :
    ∃ a, IsStandard (continuation f) g s a := by
  classical
  obtain ⟨δ, hδ, hm⟩ := hv.exists_mem_continuation_iff
  have hR : {r | (place r c : EuclideanSpace ℝ (Fin (k + 2))) ∈ range f}.Finite :=
    ((finite_boundary W).image fun p => f p row).subset fun r ⟨p, hp⟩ =>
      ⟨p, hv.isBoundaryPoint hc (by rw [hp, place_height]), show f p row = r by rw [hp, place_row]⟩
  let τ : ℝ → Bool := fun r => if hr : place r c ∈ range f then σ hr.choose else true
  refine ⟨_, (hR.toFinset.sort).map fun r => (r, τ r), rfl, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · exact List.pairwise_map.2 hR.toFinset.sortedLT_sort.pairwise
  · rw [hm c hc x (by simpa [hs _ hx])]
    simp
  · rintro _ hp hxr
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    have hr' : place r c ∈ range f := by simpa using hr
    have hw := hr'.choose_spec
    rw [hg x hr'.choose, hσ _ (hv.isBoundaryPoint hc (by rw [hw, place_height]))]
    · have hτ : τ r = σ hr'.choose := dif_pos hr'
      exact congrArg signFrame hτ.symm
    · have hn : ∀ i : Fin (k + 1), mapCoord height clampHeight x i.castSucc = x i.castSucc :=
        fun i => mapCoord_of_ne (Fin.castSucc_ne_last _) _
      rw [hw]
      refine ext_coords ?_ ?_ fun j => ?_
      · rw [place_height, mapCoord_self, hs _ hx]
      · exact (place_row _ _).trans (((hn _).trans (by rw [hxr, place_row])).symm)
      · exact (place_depth _ _ _).trans (((hn _).trans (by rw [hxr, place_depth])).symm)

variable [IsManifold (𝓡∂ 1) ∞ W]

/-- The continued curves are a submanifold, and the curves are tangent to it. -/
theorem IsVertical.exists_isLocalEquation (hv : IsVertical f) (h : IsCubeTangle f e)
    {x : EuclideanSpace ℝ (Fin (k + 2))} {w : W} (hw : f w = mapCoord height clampHeight x) :
    ∃ F : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → ℝ, IsLocalEquation (continuation f) x F ∧
      ∀ v, fderiv ℝ F x (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f w v) = 0 := by
  by_cases hx : x height ∈ Ioo (0 : ℝ) 1
  · obtain rfl : f w = x := hw.trans (mapCoord_clampHeight (Ioo_subset_Icc_self hx))
    have hint : (𝓡∂ 1).IsInteriorPoint w := ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint w).2
      fun hb => by rcases h.height_eq w hb with h0 | h0 <;> rw [h0] at hx <;> simp at hx
    obtain ⟨c, F, hc, hF, hs, U, hU, hwU, hFU⟩ := exists_isLocalEquation_range_of_isInteriorPoint
      h.contMDiff (h.contMDiff.continuous.isClosedEmbedding h.injective) h.injective_mfderiv hint
    obtain rfl : c = k + 1 := by
      simpa using hc
    refine ⟨F, ⟨hF, hs, U ∩ {y | y height ∈ Ioo (0 : ℝ) 1}, hU.inter (isOpen_Ioo.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) height).continuous), ⟨hwU, hx⟩, ?_⟩, fderiv_eq_zero h hF ?_⟩
    · have hV : ∀ y : EuclideanSpace ℝ (Fin (k + 2)), y height ∈ Ioo (0 : ℝ) 1 →
          (y ∈ continuation f ↔ y ∈ range f) := fun y hy => by
        rw [continuation, mem_preimage, mapCoord_clampHeight (Ioo_subset_Icc_self hy)]
      ext y
      refine ⟨fun hy => ⟨(hFU.subset ⟨(hV y hy.2.2).1 hy.1, hy.2.1⟩).1, hy.2⟩, fun hy =>
        ⟨(hV y hy.2.2).2 (hFU.symm.subset ⟨hy.1, hy.2.1⟩).1, hy.2⟩⟩
    · exact (h.contMDiff.continuous.continuousAt.eventually (hU.mem_nhds hwU)).mono fun w' hw' =>
        (hFU.subset ⟨mem_range_self w', hw'⟩).1
  · obtain ⟨hF, h0⟩ := isLocalEquation_horizontal hv h hw hx
    refine ⟨_, hF, fun v => ?_⟩
    rw [((horizontal k).hasFDerivAt.sub_const _).fderiv]
    exact h0 v

/-- **Framed curves of the cube whose ends are vertical**, with the standard bases, are the part in
the cube of a framed tangle. -/
theorem IsVertical.exists_framedCurves (hv : IsVertical f) (h : IsCubeTangle f e) {σ : W → Bool}
    (hσ : ∀ w, (𝓡∂ 1).IsBoundaryPoint w → e w = signFrame (σ w)) :
    ∃ (a b : List Bool) (N : FramedCurves k a b), range f = N.carrier ∩ {x | x height ∈ Icc 0 1} ∧
      ∀ w (hw : f w ∈ N.carrier), N.framing.frame ⟨f w, hw⟩ = e w := by
  classical
  have hemb := h.contMDiff.continuous.isClosedEmbedding h.injective
  let φ := hemb.isEmbedding.toHomeomorph
  let ψ : continuation f → W := fun x => φ.symm ⟨_, x.2⟩
  have hψ : Continuous ψ := φ.symm.continuous.comp
    (((continuous_mapCoord continuous_clampHeight).comp continuous_subtype_val).subtype_mk _)
  have hfψ : ∀ x, f (ψ x) = mapCoord height clampHeight x := fun x =>
    congrArg Subtype.val (φ.apply_symm_apply ⟨_, x.2⟩)
  have hψf : ∀ w x, f w = mapCoord height clampHeight x.1 → ψ x = w := fun w x hw =>
    h.injective ((hfψ x).trans hw.symm)
  let g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) := fun x =>
    if hx : x ∈ continuation f then e (ψ ⟨x, hx⟩) else 0
  have hg : ∀ x w, f w = mapCoord height clampHeight x → g x = e w := fun x w hw =>
    (dif_pos ⟨w, hw⟩).trans (congrArg e (hψf w ⟨x, w, hw⟩ hw))
  let F : NormalFraming (k + 1) (continuation f) :=
    { isSubmanifold := fun x hx => by
        obtain ⟨w, hw⟩ := hx
        obtain ⟨F, hF, -⟩ := hv.exists_isLocalEquation h hw
        exact ⟨F, hF⟩
      frame := fun x => e (ψ x)
      continuous_frame := h.continuous.comp hψ
      linearIndependent_frame := fun x => h.linearIndependent _
      span_frame := fun x => by
        obtain ⟨F, hF, hd⟩ := hv.exists_isLocalEquation h (hfψ x)
        obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin (k + 2)), mfderiv (𝓡∂ 1)
          𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2))) f (ψ x) (EuclideanSpace.single 0 1) = u := ⟨_, rfl⟩
        have hu0 : u ≠ 0 := fun h0 => one_ne_zero (congrArg
          (fun v : EuclideanSpace ℝ (Fin 1) => v 0)
          (h.injective_mfderiv (ψ x) ((hu.trans h0).trans (map_zero _).symm)))
        have hT : tangentSpace (continuation f) (x : EuclideanSpace ℝ (Fin (k + 2))) = ℝ ∙ u := by
          rw [tangentSpace_eq_ker hF x.2]
          refine (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).2
            (hu ▸ hd _)) ?_).symm
          have := hF.finrank_ker_add
          rw [finrank_euclideanSpace_fin] at this
          rw [finrank_span_singleton hu0]
          omega
        rw [hT]
        refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
        · rintro _ ⟨j, rfl⟩
          refine Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_
          rw [← hu]
          exact h.inner_eq_zero _ _ j
        · have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
          rw [finrank_span_singleton hu0, finrank_euclideanSpace_fin] at h1
          rw [finrank_span_eq_card (h.linearIndependent _), Fintype.card_fin]
          omega }
  have hgF : ∀ x (hx : x ∈ continuation f), g x = F.frame ⟨x, hx⟩ := fun x hx => dif_pos hx
  obtain ⟨a, ha⟩ := exists_isStandard hv hσ (c := 0) (by simp) (s := Iic 0)
    (fun t ht => clampHeight_of_nonpos ht) hg
  obtain ⟨b, hb⟩ := exists_isStandard hv hσ (c := 1) (by simp) (s := Ici 1)
    (fun t ht => clampHeight_of_one_le ht) hg
  refine ⟨a, b, ⟨continuation f,
    hemb.isClosed_range.preimage (continuous_mapCoord continuous_clampHeight),
    fun x ⟨w, hw⟩ i => ?_, F, ha.isUpright hgF, hb.isUpright hgF, ha.hasSigns hgF self_mem_Iic,
    hb.hasSigns hgF self_mem_Ici⟩, ?_, fun w hw => ?_⟩
  · have := hv.mem_Ioo w i
    rwa [hw, mapCoord_of_ne (Fin.castSucc_ne_last _)] at this
  · ext x
    refine ⟨?_, fun ⟨⟨w, hw⟩, hx⟩ => ⟨w, hw.trans (mapCoord_clampHeight hx)⟩⟩
    rintro ⟨w, rfl⟩
    exact ⟨h.mem_continuation w, h.mem_Icc w height⟩
  · exact congrArg e (hψf w ⟨f w, hw⟩ (mapCoord_clampHeight (h.mem_Icc w height)).symm)

/-- **Every framed `1`-tangle of the closed cube is isotopic to a framed tangle**: a compact curve
embedded in the closed cube, with its boundary in the bottom and the top and a trivialisation of its
normal bundle, moves through such curves to the part in the cube of a `FramedCurves`, with its
bases. -/
theorem IsCubeTangle.exists_framedCurves (h : IsCubeTangle f e) :
    ∃ f' e', AreCubeIsotopic f e f' e' ∧ ∃ (a b : List Bool) (N : FramedCurves k a b),
      range f' = N.carrier ∩ {x | x height ∈ Icc 0 1} ∧
        ∀ w (hw : f' w ∈ N.carrier), N.framing.frame ⟨f' w, hw⟩ = e' w := by
  obtain ⟨f', e', h', hv⟩ := h.exists_isVertical
  obtain ⟨e'', σ, h'', hσ⟩ := h'.isCubeTangle.exists_endFrames fun p hp =>
    hv.exists_cross_eq h'.isCubeTangle hp
  exact ⟨f', e'', h'.trans h'', hv.exists_framedCurves h''.isCubeTangle hσ⟩

end FurtherTheorems.FramedCurves
