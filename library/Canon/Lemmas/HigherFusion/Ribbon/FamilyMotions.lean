import Canon.Lemmas.HigherFusion.Ribbon.EndedSimplex
import Canon.Lemmas.HigherFusion.Ribbon.EndsClass

/-!
# Motions of families in the box

Pushing a family in the box along diffeomorphisms of the box that move nothing near the faces
gives a family, with the pushed fields, and a family stays one with another normal field.  Two
members of families match when they have the same curve with the same fields modulo positive
factors and tangents.

## Main definitions

* `HigherFusion.Ribbon.SlicesMatch`: matching members.
* `HigherFusion.Ribbon.IsBoxMotion`: the diffeomorphisms, one at each parameter.
* `HigherFusion.Ribbon.pushMap`, `HigherFusion.Ribbon.pushField`: pushing curves and fields.

## Main results

* `HigherFusion.Ribbon.IsRawFamily.withFraming`, `HigherFusion.Ribbon.IsRawFamily.push`,
  `HigherFusion.Ribbon.IsBoxMotion.isAlong_push`.
-/

open Set Filter Topology Function Module
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

variable {M M' M'' : Set (EuclideanThree × ℝ)} {u u' u'' : ℝ}
  {v ν v' ν' v'' ν'' μ : EuclideanThree × ℝ → EuclideanThree}

/-- Two members with the same curve and the same fields modulo positive factors and tangents. -/
structure SlicesMatch (M : Set (EuclideanThree × ℝ)) (v ν : EuclideanThree × ℝ → EuclideanThree)
    (u : ℝ) (M' : Set (EuclideanThree × ℝ)) (v' ν' : EuclideanThree × ℝ → EuclideanThree)
    (u' : ℝ) : Prop where
  mem_iff : ∀ x, (x, u) ∈ M ↔ (x, u') ∈ M'
  tangent : ∀ x, (x, u) ∈ M → ∃ c : ℝ, 0 < c ∧ v' (x, u') = c • v (x, u)
  framing : ∀ x, (x, u) ∈ M → ∃ s : ℝ, ν' (x, u') = ν (x, u) + s • v (x, u)

namespace SlicesMatch

/-- Members with equal fields match. -/
theorem of_eq (hmem : ∀ x, (x, u) ∈ M ↔ (x, u') ∈ M')
    (h : ∀ x, (x, u) ∈ M → v' (x, u') = v (x, u) ∧ ν' (x, u') = ν (x, u)) :
    SlicesMatch M v ν u M' v' ν' u' where
  mem_iff := hmem
  tangent x hx := ⟨1, one_pos, by rw [one_smul, (h x hx).1]⟩
  framing x hx := ⟨0, by rw [zero_smul, add_zero, (h x hx).2]⟩

/-- Matching is symmetric. -/
theorem symm (h : SlicesMatch M v ν u M' v' ν' u') : SlicesMatch M' v' ν' u' M v ν u where
  mem_iff x := (h.mem_iff x).symm
  tangent x hx := by
    obtain ⟨c, hc, e⟩ := h.tangent x ((h.mem_iff x).2 hx)
    exact ⟨c⁻¹, inv_pos.2 hc, by rw [e, inv_smul_smul₀ hc.ne']⟩
  framing x hx := by
    obtain ⟨c, hc, ev⟩ := h.tangent x ((h.mem_iff x).2 hx)
    obtain ⟨s, e⟩ := h.framing x ((h.mem_iff x).2 hx)
    exact ⟨-(s * c⁻¹), by
      rw [e, ev, neg_smul, ← smul_smul, inv_smul_smul₀ hc.ne', add_neg_cancel_right]⟩

/-- Matching is transitive. -/
theorem trans (h : SlicesMatch M v ν u M' v' ν' u') (h' : SlicesMatch M' v' ν' u' M'' v'' ν'' u'') :
    SlicesMatch M v ν u M'' v'' ν'' u'' where
  mem_iff x := (h.mem_iff x).trans (h'.mem_iff x)
  tangent x hx := by
    obtain ⟨c, hc, e⟩ := h.tangent x hx
    obtain ⟨c', hc', e'⟩ := h'.tangent x ((h.mem_iff x).1 hx)
    exact ⟨c' * c, mul_pos hc' hc, by rw [e', e, smul_smul]⟩
  framing x hx := by
    obtain ⟨c, hc, ev⟩ := h.tangent x hx
    obtain ⟨s, e⟩ := h.framing x hx
    obtain ⟨s', e'⟩ := h'.framing x ((h.mem_iff x).1 hx)
    exact ⟨s + s' * c, by rw [e', e, ev, smul_smul, add_smul, add_assoc]⟩

end SlicesMatch

/-- A family with another normal field. -/
theorem IsRawFamily.withFraming (hM : IsRawFamily M v ν) (hμ : ContinuousOn μ M)
    (hn : ∀ y ∈ M, ∀ t : ℝ, μ y ≠ t • v y) : IsRawFamily M v μ :=
  ⟨hM.family, hM.inside, hM.tangent, hμ, hn⟩

/-- Diffeomorphisms of space, one at each parameter, that preserve the box and move nothing near
and beyond its faces. -/
structure IsBoxMotion (Φ : ℝ → EuclideanThree → EuclideanThree) : Prop where
  contDiff : ContDiff ℝ ∞ fun y : EuclideanThree × ℝ => Φ y.2 y.1
  injective : ∀ u, Injective (Φ u)
  fderiv_injective : ∀ u x, Injective (fderiv ℝ (Φ u) x)
  inside : ∀ u x, (toBox x).1 ∈ Ioo (0 : ℝ) 1 → (toBox x).2.1 ∈ Ioo (-1 : ℝ) 1 →
    (toBox (Φ u x)).1 ∈ Ioo (0 : ℝ) 1 ∧ (toBox (Φ u x)).2.1 ∈ Ioo (-1 : ℝ) 1
  fixed : ∃ δ : ℝ, 0 < δ ∧ ∀ u x, height x ∉ Icc δ (1 - δ) → Φ u x = x

/-- The motion on the box over parameters. -/
def pushMap (Φ : ℝ → EuclideanThree → EuclideanThree) (y : EuclideanThree × ℝ) :
    EuclideanThree × ℝ :=
  (Φ y.2 y.1, y.2)

/-- A field pushed by the motion. -/
def pushField (Φ : ℝ → EuclideanThree → EuclideanThree)
    (w : EuclideanThree × ℝ → EuclideanThree) (z : EuclideanThree × ℝ) : EuclideanThree :=
  fderiv ℝ (Φ z.2) (invFun (Φ z.2) z.1) (w (invFun (Φ z.2) z.1, z.2))

namespace IsBoxMotion

variable {Φ : ℝ → EuclideanThree → EuclideanThree} (hΦ : IsBoxMotion Φ)
include hΦ

/-- Each stage is smooth. -/
theorem contDiff_stage (u : ℝ) : ContDiff ℝ ∞ (Φ u) :=
  hΦ.contDiff.comp (contDiff_prodMk_left u)

/-- The motion is smooth. -/
theorem contDiff_pushMap : ContDiff ℝ ∞ (pushMap Φ) :=
  hΦ.contDiff.prodMk contDiff_snd

/-- The motion is injective. -/
theorem injective_pushMap : Injective (pushMap Φ) := fun y z h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [pushMap] at h1 h2
  rw [h2] at h1
  exact Prod.ext (hΦ.injective _ h1) h2

/-- The pushed field at a moved point. -/
theorem pushField_pushMap (w : EuclideanThree × ℝ → EuclideanThree) (y : EuclideanThree × ℝ) :
    pushField Φ w (pushMap Φ y) = fderiv ℝ (Φ y.2) y.1 (w y) := by
  simp only [pushField, pushMap, leftInverse_invFun (hΦ.injective y.2) y.1]

/-- The derivative along a stage. -/
theorem fderiv_pushMap_apply (y : EuclideanThree × ℝ) (e : EuclideanThree) :
    fderiv ℝ (pushMap Φ) y (e, 0) = (fderiv ℝ (Φ y.2) y.1 e, 0) := by
  have hp : HasFDerivAt (fun x => (x, y.2)) (ContinuousLinearMap.inl ℝ EuclideanThree ℝ) y.1 :=
    hasFDerivAt_prodMk_left y.1 y.2
  have h : HasFDerivAt (fun x => pushMap Φ (x, y.2))
      ((fderiv ℝ (pushMap Φ) y).comp (ContinuousLinearMap.inl ℝ EuclideanThree ℝ)) y.1 :=
    HasFDerivAt.comp (f := fun x => (x, y.2)) (g := pushMap Φ) y.1
      (hΦ.contDiff_pushMap.differentiable (by simp) y).hasFDerivAt hp
  have h' : HasFDerivAt (fun x => pushMap Φ (x, y.2))
      ((fderiv ℝ (Φ y.2) y.1).prod (0 : EuclideanThree →L[ℝ] ℝ)) y.1 :=
    ((hΦ.contDiff_stage y.2).differentiable (by simp) y.1).hasFDerivAt.prodMk
      (hasFDerivAt_const y.2 y.1)
  simpa using congrArg (fun L : EuclideanThree →L[ℝ] EuclideanThree × ℝ => L e) (h.unique h')

/-- The parameter is kept. -/
theorem fderiv_pushMap_snd (y e : EuclideanThree × ℝ) : (fderiv ℝ (pushMap Φ) y e).2 = e.2 := by
  have h := hasFDerivAt_snd.comp y (hΦ.contDiff_pushMap.differentiable (by simp) y).hasFDerivAt
  exact congrArg (fun L : EuclideanThree × ℝ →L[ℝ] ℝ => L e)
    (h.unique (hasFDerivAt_snd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ _ _) y))

/-- The derivative of the motion is injective. -/
theorem fderiv_pushMap_injective (y : EuclideanThree × ℝ) :
    Injective (fderiv ℝ (pushMap Φ) y) := by
  refine (injective_iff_map_eq_zero _).2 fun e he => ?_
  have h2 : e.2 = 0 := by rw [← hΦ.fderiv_pushMap_snd y e, he]; rfl
  rw [show e = (e.1, 0) from Prod.ext rfl h2, hΦ.fderiv_pushMap_apply, Prod.mk_eq_zero] at he
  exact Prod.ext (hΦ.fderiv_injective _ _ (he.1.trans (map_zero _).symm)) h2

/-- The motion is an open embedding. -/
theorem isOpenEmbedding_pushMap : IsOpenEmbedding (pushMap Φ) := by
  refine .of_continuous_injective_isOpenMap hΦ.contDiff_pushMap.continuous hΦ.injective_pushMap
    (IsOpenMap.of_nhds_le fun y => ?_)
  have hy : HasStrictFDerivAt (pushMap Φ) (fderiv ℝ (pushMap Φ) y) y :=
    hΦ.contDiff_pushMap.contDiffAt.hasStrictFDerivAt (by simp)
  exact (hy.map_nhds_eq_of_surj (LinearMap.range_eq_top.2
    (LinearMap.injective_iff_surjective.1 (hΦ.fderiv_pushMap_injective y)))).ge

/-- Near a moved point the moved set is the image of the set. -/
theorem eventually_mem_image {y : EuclideanThree × ℝ} {W : Set (EuclideanThree × ℝ)}
    (hW : W ∈ 𝓝 y) (M : Set (EuclideanThree × ℝ)) :
    ∀ᶠ z in 𝓝 (pushMap Φ y), z ∈ pushMap Φ '' M → z ∈ pushMap Φ '' (M ∩ W) := by
  filter_upwards [hΦ.isOpenEmbedding_pushMap.isOpenMap.image_mem_nhds hW] with z hz hzM
  obtain ⟨a, ha, rfl⟩ := hzM
  obtain ⟨b, hb, e⟩ := hz
  exact ⟨a, ⟨ha, hΦ.injective_pushMap e ▸ hb⟩, rfl⟩

/-- Beyond a margin next to the faces the motion is the identity, also backwards. -/
theorem fixed_iff {δ : ℝ} (h : ∀ u x, height x ∉ Icc δ (1 - δ) → Φ u x = x) {u : ℝ}
    {x : EuclideanThree} : height (Φ u x) ∉ Icc δ (1 - δ) ↔ height x ∉ Icc δ (1 - δ) :=
  ⟨fun hx => by rwa [hΦ.injective u (h u _ hx)] at hx, fun hx => by rwa [h u x hx]⟩

omit hΦ in
/-- Beyond the margin the derivative of the motion is the identity. -/
theorem fderiv_fixed {δ : ℝ} (h : ∀ u x, height x ∉ Icc δ (1 - δ) → Φ u x = x) {u : ℝ}
    {x : EuclideanThree} (hx : height x ∉ Icc δ (1 - δ)) (e : EuclideanThree) :
    fderiv ℝ (Φ u) x e = e := by
  have he : Φ u =ᶠ[𝓝 x] id := by
    filter_upwards [height.continuous.continuousAt.preimage_mem_nhds
      (isClosed_Icc.isOpen_compl.mem_nhds hx)] with z hz using h u z hz
  rw [he.fderiv_eq, fderiv_id]
  rfl

/-- The margin does not change. -/
theorem mem_pushMap_image_iff {δ : ℝ} (h : ∀ u x, height x ∉ Icc δ (1 - δ) → Φ u x = x)
    {y : EuclideanThree × ℝ} (hy : height y.1 ∉ Icc δ (1 - δ)) :
    y ∈ pushMap Φ '' M ↔ y ∈ M := by
  have e : pushMap Φ y = y := Prod.ext (h _ _ hy) rfl
  exact ⟨fun ⟨a, ha, ea⟩ => hΦ.injective_pushMap (e.trans ea.symm) ▸ ha, fun hy' => ⟨y, hy', e⟩⟩

/-- Configurations next to and beyond the faces stay. -/
theorem isAlong_push {m : ℕ} {P : PointConfig m} {J : Set ℝ} (hP : P.IsAlong J M v ν)
    (hJ : Disjoint J (Ioo 0 1)) :
    P.IsAlong J (pushMap Φ '' M) (pushField Φ v) (pushField Φ ν) := by
  obtain ⟨δ, hδ, h⟩ := hΦ.fixed
  have hout : ∀ {y : EuclideanThree × ℝ}, height y.1 ∈ J → height y.1 ∉ Icc δ (1 - δ) :=
    fun hy hI => hJ.notMem_of_mem_left hy ⟨hδ.trans_le hI.1, by linarith [hI.2]⟩
  refine ⟨fun y hy => (hΦ.mem_pushMap_image_iff h (hout hy)).trans (hP.1 y hy),
    fun y hy hyJ i hi => ?_⟩
  have hfix : ∀ w, pushField Φ w y = w y := fun w => by
    have e : pushMap Φ y = y := Prod.ext (h _ _ (hout hyJ)) rfl
    conv_lhs => rw [← e]
    rw [hΦ.pushField_pushMap, fderiv_fixed h (hout hyJ)]
  rw [hfix, hfix]
  exact hP.2 y ((hΦ.mem_pushMap_image_iff h (hout hyJ)).1 hy) hyJ i hi

/-- Pushed continuous fields are continuous. -/
theorem continuousOn_pushField {w : EuclideanThree × ℝ → EuclideanThree}
    (hw : ContinuousOn w M) : ContinuousOn (pushField Φ w) (pushMap Φ '' M) := by
  let e := hΦ.isOpenEmbedding_pushMap.toOpenPartialHomeomorph (pushMap Φ)
  have he : ∀ y, e.symm (pushMap Φ y) = y := fun y => e.left_inv (x := y) trivial
  have hd : Continuous fun y : EuclideanThree × ℝ => fderiv ℝ (pushMap Φ) y :=
    hΦ.contDiff_pushMap.continuous_fderiv (by simp)
  have hg : ContinuousOn (fun y => (fderiv ℝ (pushMap Φ) y (w y, 0)).1) M :=
    continuous_fst.comp_continuousOn
      (hd.continuousOn.clm_apply (hw.prodMk continuousOn_const))
  have hs : ContinuousOn e.symm (pushMap Φ '' M) := e.continuousOn_symm.mono fun z hz => by
    obtain ⟨y, -, rfl⟩ := hz
    exact e.map_source (x := y) trivial
  refine (hg.comp hs fun z hz => ?_).congr fun z hz => ?_ <;> obtain ⟨y, hy, rfl⟩ := hz
  · rwa [he]
  · simp only [comp_apply, he, hΦ.pushField_pushMap, hΦ.fderiv_pushMap_apply]

end IsBoxMotion

/-- **Pushing a family.**  The image of a family under a motion of the box is a family with the
pushed fields. -/
theorem IsRawFamily.push (hM : IsRawFamily M v ν) {Φ : ℝ → EuclideanThree → EuclideanThree}
    (hΦ : IsBoxMotion Φ) :
    IsRawFamily (pushMap Φ '' M) (pushField Φ v) (pushField Φ ν) := by
  obtain ⟨δ, hδ, h⟩ := hΦ.fixed
  have hcd := hΦ.contDiff_pushMap
  have h1 : ∀ y : EuclideanThree × ℝ, ∀ᶠ z in 𝓝 y, z ∈ M → pushMap Φ z ∈ pushMap Φ '' M :=
    fun _ => .of_forall fun _ hz => mem_image_of_mem _ hz
  have h2 : ∀ y : EuclideanThree × ℝ, ∀ W ∈ 𝓝 y, ∀ᶠ z in 𝓝 (pushMap Φ y),
      z ∈ pushMap Φ '' M → z ∈ pushMap Φ '' (M ∩ W) :=
    fun _ _ hW => hΦ.eventually_mem_image hW M
  refine ⟨⟨hM.family.lt_left, hM.family.lt, hM.family.lt_right, ?_, ?_, fun c' d' p q hc hd => ?_,
    ?_⟩, ?_, ⟨hΦ.continuousOn_pushField hM.tangent.1, ?_⟩,
    hΦ.continuousOn_pushField hM.continuous, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    by_cases hh : height y.1 ∈ Icc δ (1 - δ)
    · have hh' : height (Φ y.2 y.1) ∈ Icc δ (1 - δ) :=
        not_not.1 fun hn => (hΦ.fixed_iff h).1 hn hh
      exact ⟨by linarith [hh'.1, show height (pushMap Φ y).1 = height (Φ y.2 y.1) from rfl],
        by linarith [hh'.2, show height (pushMap Φ y).1 = height (Φ y.2 y.1) from rfl]⟩
    · show height (Φ y.2 y.1) ∈ _
      rw [h _ _ hh]
      exact hM.family.mem_range y hy
  · rintro _ ⟨y, hy, rfl⟩
    exact (hM.family.submersion y hy).image hcd (hΦ.fderiv_pushMap_injective y) (h1 y) (h2 y)
      fun e => hΦ.fderiv_pushMap_snd y e
  · have hK := (hM.family.proper (min c' 0) (max d' 1) p q (lt_min hc (by norm_num))
      (max_lt hd (by norm_num))).image hcd.continuous
    have e : pushMap Φ '' M ∩ (height ⁻¹' Icc c' d') ×ˢ Icc p q =
        pushMap Φ '' (M ∩ (height ⁻¹' Icc (min c' 0) (max d' 1)) ×ˢ Icc p q) ∩
          (height ⁻¹' Icc c' d') ×ˢ Icc p q := by
      refine Subset.antisymm ?_ (inter_subset_inter_left _ (image_mono inter_subset_left))
      rintro _ ⟨⟨y, hy, rfl⟩, hh, hu⟩
      refine ⟨⟨y, ⟨hy, ?_, hu⟩, rfl⟩, hh, hu⟩
      by_cases hr : height y.1 ∈ Icc δ (1 - δ)
      · exact ⟨(min_le_right _ _).trans (hδ.le.trans hr.1),
          le_trans (by linarith [hr.2]) (le_max_right _ _)⟩
      · have hh' : height (Φ y.2 y.1) ∈ Icc c' d' := hh
        rw [h _ _ hr] at hh'
        exact ⟨(min_le_left _ _).trans hh'.1, hh'.2.trans (le_max_left _ _)⟩
    rw [e]
    exact hK.inter_right ((isClosed_Icc.preimage height.continuous).prod isClosed_Icc)
  · rintro _ ⟨y, hy, rfl⟩ hh
    have hout : height (Φ y.2 y.1) ∉ Icc δ (1 - δ) := fun hI =>
      hh ⟨hδ.trans_le hI.1, show height (Φ y.2 y.1) < 1 by linarith [hI.2]⟩
    have hy1 := (hΦ.fixed_iff h).1 hout
    have e : pushMap Φ y = y := Prod.ext (h _ _ hy1) rfl
    rw [e] at hh ⊢
    exact (hM.family.regular y hy hh).congr_inter
      (isOpen_height _ isClosed_Icc.isOpen_compl) hy1
      (Set.ext fun z => and_congr_left fun hz => (hΦ.mem_pushMap_image_iff h hz).symm)
  · rintro _ ⟨y, hy, rfl⟩
    exact hΦ.inside _ _ (hM.inside y hy).1 (hM.inside y hy).2
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hv0, hvt⟩ := hM.tangent.2 y hy
    rw [hΦ.pushField_pushMap]
    refine ⟨fun hn => hv0 (hΦ.fderiv_injective _ _ (hn.trans (map_zero _).symm)), fun c G hG => ?_⟩
    obtain ⟨-, k, F, -, hF, -⟩ := hM.family.submersion y hy
    have hmem : ((v y, 0) : EuclideanThree × ℝ) ∈ HigherBord.tangentSpace M y :=
      HigherBord.mem_tangentSpace_iff.2 hvt
    have := HigherBord.tangentSpace_image hF hy hcd (hΦ.fderiv_pushMap_injective y) (h1 y) (h2 y)
    refine HigherBord.mem_tangentSpace_iff.1 ?_ c G hG
    rw [this, Submodule.mem_map]
    exact ⟨_, hmem, hΦ.fderiv_pushMap_apply y (v y)⟩
  · rintro _ ⟨y, hy, rfl⟩ t e
    rw [hΦ.pushField_pushMap, hΦ.pushField_pushMap, ← map_smul] at e
    exact hM.normal y hy t (hΦ.fderiv_injective _ _ e)

end HigherFusion.Ribbon

end
