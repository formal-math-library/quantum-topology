/-
The framed zero-sphere of a saddle between two sections.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Saddle
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Manifold.FramedSphere

/-!
# The framed zero-sphere of a saddle

The two sides of the box at a saddle of index one cross the lower section in two discs.  They
form a framed zero-sphere: each disc has the sign of the contraction along its leg.

## Main results

* `HandleCalculus.IsSaddleBetween.exists_footSphere`: the framed zero-sphere.
-/

open Set Function Filter Metric Module Manifold Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace HandleCalculus

/-- The one-dimensional model space. -/
private abbrev V1 := EuclideanSpace ℝ (Fin (0 + 1))

/-- The three-dimensional model space. -/
private abbrev V3 := EuclideanSpace ℝ (Fin 3)

/-- The zero-sphere. -/
private abbrev S0 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace V3 N₀] [IsManifold (𝓡 3) ∞ N₀]
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace V3 N₁] [IsManifold (𝓡 3) ∞ N₁]

/-- The plane filled in the disc of radius two, fixed on that of radius `√2`. -/
private def clip (w : V3) : V3 := Real.smoothTransition (3 - ‖w‖ ^ 2) • w

private theorem contDiff_clip : ContDiff ℝ ∞ clip :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))).smul contDiff_id

private theorem norm_clip_lt (w : V3) : ‖clip w‖ < 2 := by
  rcases lt_or_ge (‖w‖ ^ 2) 3 with h | h
  · refine lt_of_le_of_lt ?_ (show ‖w‖ < 2 by nlinarith [norm_nonneg w])
    rw [clip, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg w) (Real.smoothTransition.le_one _)
  · simp [clip, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

private theorem clip_eq {w : V3} (hw : ‖w‖ ^ 2 ≤ 2) : clip w = w := by
  rw [clip, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

private theorem eventually_clip_eq {w : V3} (hw : ‖w‖ ≤ 1) : ∀ᶠ v in 𝓝 w, clip v = v := by
  filter_upwards [(isOpen_lt (continuous_norm.pow 2) continuous_const).mem_nhds
    (show ‖w‖ ^ 2 < 2 by nlinarith [norm_nonneg w])] with v hv
  exact clip_eq hv.le

variable {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {c : ℝ × V3 → M}
  {Φ₀ : ℝ × N₀ → M} {Φ₁ : ℝ × N₁ → M} {δ : ℝ} {oM : Manifold.Orientation (𝓡 4) M}
  {o₀ : Manifold.Orientation (𝓡 3) N₀} {o₁ : Manifold.Orientation (𝓡 3) N₁}

namespace IsSaddleBetween

variable (h : IsSaddleBetween X φ c Φ₀ Φ₁ δ oM o₀ o₁)
include h

variable [Nonempty N₀]

/-- The foot of a leg of the zero-sphere: it has the sign of the contraction along the leg. -/
theorem preservesAt_leg {σ : ℝ} (hσ : |σ| = 1) {oL : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ}
    {o : Manifold.Orientation (𝓡 3) N₀}
    (hL : lineOrientation.PreservesAt oL (fun t => δ * σ * Real.exp (-t)) 0)
    {oM' : Manifold.Orientation (𝓡 4) M}
    (hc : ∀ q ∈ boxDomain, (oL.prod (Manifold.Orientation.euclidean 3)).PreservesAt oM' c q)
    (ho : (lineOrientation.prod o).Preserves oM' Φ₀) {w : V3} (hw : ‖w‖ ≤ 1) :
    (Manifold.Orientation.euclidean 3).PreservesAt o
        (fun v => crossing Φ₀ (c (δ * σ, δ • v))) w ∧
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun v => crossing Φ₀ (c (δ * σ, δ • v))) w := by
  have hδ := h.pos
  have hbox : ((δ * σ, δ • w) : ℝ × V3) ∈ boxDomain := by
    refine ⟨?_, ?_⟩
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hσ, mul_one, abs_of_pos hδ]
      linarith [h.le_one]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      exact lt_of_le_of_lt (mul_le_one₀ h.le_one (norm_nonneg w) hw) one_lt_two
  have hne : δ * σ ≠ 0 := mul_ne_zero hδ.ne' fun e => by simp [e] at hσ
  have hQ : ContMDiffAt (𝓡 3) (𝓡 4) ∞ (fun v : V3 => c (δ * σ, δ • v)) w :=
    (h.contMDiffAt_box hbox).comp w (contMDiff_const.prodMk
      (contDiff_id.const_smul δ).contMDiff).contMDiffAt
  have hp : c (δ * σ, δ • w) ∈ range Φ₀ := (h.mem_low_iff _ hbox).2 hne
  refine ⟨?_, contMDiffAt_crossing_comp h.isLocalDiffeomorph_low h.injective_low hQ hp⟩
  set P : ℝ → ℝ := fun t => δ * σ * Real.exp (-t)
  set A : ℝ × V3 → ℝ × V3 := fun q => (q.1, Real.exp q.1 • q.2)
  set D : V3 → V3 := fun v => δ • v
  -- the stretch of the expanding plane
  have hAd : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) A ((0 : ℝ), w)
      (ContinuousLinearMap.id ℝ (ℝ × V3) + (0 : ℝ × V3 →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.fst ℝ ℝ V3).smulRight w)) := by
    have hf : HasFDerivAt A (ContinuousLinearMap.id ℝ (ℝ × V3) + (0 : ℝ × V3 →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.fst ℝ ℝ V3).smulRight w)) ((0 : ℝ), w) := by
      refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), w))).prodMk
        (hasFDerivAt_fst.exp.smul hasFDerivAt_snd)).congr_fderiv ?_
      ext v <;> simp [add_comm]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hf.hasMFDerivAt
  have hA : (lineOrientation.prod (Manifold.Orientation.euclidean 3)).PreservesAt
      (lineOrientation.prod (Manifold.Orientation.euclidean 3)) A ((0 : ℝ), w) := by
    refine Manifold.Orientation.preservesAt_of_hasMFDerivAt_id_add _ _ ?_ hAd
      (by rw [Manifold.Orientation.prod_toFun, Manifold.Orientation.prod_toFun]; rfl)
    exact ContinuousLinearMap.ext fun v => by simp
  have hD : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) D w :=
    Manifold.Orientation.euclidean_preserves_of_det_pos
      (ContinuousLinearEquiv.smulLeft (Units.mk0 δ hδ.ne')) (by
        rw [show ((ContinuousLinearEquiv.smulLeft (Units.mk0 δ hδ.ne') :
          V3 ≃L[ℝ] V3).toLinearEquiv : V3 →ₗ[ℝ] V3) = δ • LinearMap.id from rfl,
          LinearMap.det_smul]
        simp [hδ]) w
  have hPd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) P 0 :=
    (by fun_prop : DifferentiableAt ℝ P 0).mdifferentiableAt
  have hDd : MDifferentiableAt (𝓡 3) (𝓡 3) D w :=
    (differentiableAt_id.const_smul δ).mdifferentiableAt
  have hA0 : A ((0 : ℝ), w) = ((0 : ℝ), w) := by simp [A]
  have hPD : (lineOrientation.prod (Manifold.Orientation.euclidean 3)).PreservesAt
      (oL.prod (Manifold.Orientation.euclidean 3)) (Prod.map P D) (A ((0 : ℝ), w)) := by
    rw [hA0]; exact Manifold.Orientation.PreservesAt.prodMap hL hD hPd hDd
  have hPDd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map P D)
      (A ((0 : ℝ), w)) := by
    rw [hA0]; exact hPd.prodMap hDd
  have hR := hPD.comp hA hPDd hAd.mdifferentiableAt
  have hR0 : (Prod.map P D ∘ A) ((0 : ℝ), w) = ((δ * σ, δ • w) : ℝ × V3) := by simp [A, P, D]
  have hcd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) c
      ((Prod.map P D ∘ A) ((0 : ℝ), w)) := by
    rw [hR0]; exact (h.contMDiffAt_box hbox).mdifferentiableAt (by simp)
  have hcR := (show (oL.prod (Manifold.Orientation.euclidean 3)).PreservesAt oM' c
      ((Prod.map P D ∘ A) ((0 : ℝ), w)) by rw [hR0]; exact hc _ hbox).comp hR hcd
    (hPDd.comp _ hAd.mdifferentiableAt)
  have hev : (fun q : ℝ × V3 => φ q.1 (c (δ * σ, δ • q.2))) =ᶠ[𝓝 ((0 : ℝ), w)]
      c ∘ (Prod.map P D ∘ A) := by
    refine (h.orbitMap_box (a := fun v : V3 => (δ * σ, δ • v)) (by fun_prop) hbox).trans ?_
    refine Eventually.of_forall fun q => congrArg c (Prod.ext ?_ ?_)
    · simp [A, P, mul_comm]
    · simp [A, D, smul_comm δ]
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
      (fun q : ℝ × V3 => φ q.1 (c (δ * σ, δ • q.2))) ((0 : ℝ), w) :=
    (hcd.comp _ (hPDd.comp _ hAd.mdifferentiableAt)).congr_of_eventuallyEq hev
  have hΨ := hcR.congr_of_eventuallyEq hev.symm
  exact preservesAt_crossing_comp h.isLocalDiffeomorph_low h.injective_low h.flow_low hQ hp hd
    (by obtain ⟨L, hL, -⟩ := hΨ; rw [← funext hL]; exact L.bijective) ho hΨ

/-- The side of the box crosses the lower section in distinct points. -/
theorem eq_of_crossing_footPoint {u u' : S0} {w w' : V3} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1)
    (he : crossing Φ₀ (c (footPoint δ (u, w))) = crossing Φ₀ (c (footPoint δ (u', w')))) :
    u = u' ∧ w = w' := by
  obtain ⟨hm, hne⟩ := h.footPoint_mem u (hw.trans_lt one_lt_two)
  obtain ⟨hm', hne'⟩ := h.footPoint_mem u' (hw'.trans_lt one_lt_two)
  obtain ⟨h₁, h₂⟩ := h.norm_footPoint u w
  obtain ⟨h₁', h₂'⟩ := h.norm_footPoint u' w'
  obtain ⟨t, ht⟩ := h.exists_eq_boxFlow h.flow_low
    ⟨h₁.le, h₂.trans_le (mul_le_of_le_one_right h.pos.le hw)⟩
    ⟨h₁'.le, h₂'.trans_le (mul_le_of_le_one_right h.pos.le hw')⟩
    ((h.mem_low_iff _ hm).2 hne) ((h.mem_low_iff _ hm').2 hne') he
  have ht0 : t = 0 := by
    have h3 := congrArg (fun q : ℝ × V3 => ‖q.1‖) ht
    simp only [boxFlow_apply, smul_eq_mul, norm_mul, h₁, h₁', Real.norm_eq_abs, Real.abs_exp] at h3
    have h4 : Real.exp (-t) = 1 := mul_right_cancel₀ h.pos.ne' (by rw [one_mul]; exact h3.symm)
    linarith [(Real.exp_eq_one_iff _).1 h4]
  rw [ht0] at ht
  simp only [boxFlow_apply, neg_zero, Real.exp_zero, one_smul, footPoint, Prod.mk.injEq] at ht
  exact ⟨Subtype.ext (eq_of_coord (mul_left_cancel₀ h.pos.ne' ht.1).symm),
    (smul_right_injective V3 h.pos.ne' ht.2).symm⟩

/-- The crossing of the side of the box, extended to the plane, is smooth. -/
private theorem contMDiff_footMap :
    ContMDiff ((𝓡 0).prod (𝓡 3)) (𝓡 3) ∞
      fun p : S0 × V3 => crossing Φ₀ (c (footPoint δ (p.1, clip p.2))) := fun p => by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (0 + 1))
  obtain ⟨hm, hne⟩ := h.footPoint_mem p.1 (norm_clip_lt p.2)
  refine contMDiffAt_crossing_comp h.isLocalDiffeomorph_low h.injective_low
    (Q := fun p : S0 × V3 => c (footPoint δ (p.1, clip p.2))) ?_ ((h.mem_low_iff _ hm).2 hne)
  refine ContMDiffAt.comp (g := c) (f := fun p : S0 × V3 => footPoint δ (p.1, clip p.2)) p
    (h.contMDiffAt_box hm) ?_
  exact (((contDiff_const.mul (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).contDiff).contMDiff.comp
    ((contMDiff_coe_sphere (n := 0)).comp contMDiff_fst)).prodMk
    ((contDiff_clip.const_smul δ).contMDiff.comp contMDiff_snd)).contMDiffAt

/-- The extended crossing reverses the product orientation over the closed ball. -/
private theorem preservesAt_footMap (u : S0) {w : V3} (hw : ‖w‖ ≤ 1) :
    ((sphereOrientation 0).prod (Manifold.Orientation.euclidean 3)).PreservesAt (-o₀)
      (fun p : S0 × V3 => crossing Φ₀ (c (footPoint δ (p.1, clip p.2)))) (u, w) := by
  have hδ := h.pos
  have hc : Continuous fun q : S0 × V3 => (q.1 : V1) 0 * (u : V1) 0 :=
    ((EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).continuous.comp
      (continuous_subtype_val.comp continuous_fst)).mul continuous_const
  have hev : (fun v => crossing Φ₀ (c (δ * (u : V1) 0, δ • v))) ∘ Prod.snd =ᶠ[𝓝 (u, w)]
      fun p : S0 × V3 => crossing Φ₀ (c (footPoint δ (p.1, clip p.2))) := by
    filter_upwards [(continuous_snd.tendsto (u, w)).eventually (eventually_clip_eq hw),
      (isOpen_lt continuous_const hc).mem_nhds (x := (u, w))
        (show (0 : ℝ) < (u : V1) 0 * (u : V1) 0 by
          nlinarith [abs_coord u, sq_abs ((u : V1) 0)])] with q hq hq'
    have e : (q.1 : V1) 0 = (u : V1) 0 := by
      rcases coe_sphere_zero_apply_eq_one_or q.1 with h1 | h1 <;>
        rcases coe_sphere_zero_apply_eq_one_or u with h2 | h2 <;>
        simp [h1, h2] at hq' ⊢ <;> linarith
    simp [footPoint, hq, e]
  have hsndd : MDifferentiableAt ((𝓡 0).prod (𝓡 3)) (𝓡 3)
      (Prod.snd : S0 × V3 → V3) (u, w) := mdifferentiableAt_snd
  have hlin : HasDerivAt (fun t => δ * (u : V1) 0 * Real.exp (-t)) (-(δ * (u : V1) 0)) 0 := by
    simpa using ((hasDerivAt_neg (0 : ℝ)).exp).const_mul (δ * (u : V1) 0)
  rcases coe_sphere_zero_apply_eq_one_or u with e | e
  · -- the leg pointing forwards is contracted against the orientation of the line
    obtain ⟨hG, hGs⟩ := h.preservesAt_leg (abs_coord u) (o := -o₀)
      (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg hlin (by simp [e, hδ]) _)
      (oM' := -oM) (fun q hq => by
        rw [Manifold.Orientation.neg_prod]; exact (h.preservesAt_box hq).neg_neg)
      (fun z => by rw [Manifold.Orientation.prod_neg]; exact (h.preserves_low z).neg_neg) hw
    exact (hG.comp (Manifold.Orientation.preservesAt_snd_of_unique _ _ (u, w)
      (sphereOrientation_zero_toFun_of_pos u (by rw [e]; norm_num)))
      (hGs.mdifferentiableAt (by simp)) hsndd).congr_of_eventuallyEq hev
  · obtain ⟨hG, hGs⟩ := h.preservesAt_leg (abs_coord u) (o := o₀)
      (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hlin (by simp [e, hδ]) _)
      (oM' := oM) (fun q hq => h.preservesAt_box hq) h.preserves_low hw
    have hs := Manifold.Orientation.preservesAt_snd_of_unique (-sphereOrientation 0)
      (Manifold.Orientation.euclidean 3) (u, w)
      (neg_sphereOrientation_zero_toFun_of_neg u (by rw [e]; norm_num))
    rw [Manifold.Orientation.neg_prod] at hs
    exact (hG.neg_neg.comp hs.of_neg_left
      (hGs.mdifferentiableAt (by simp)) hsndd).congr_of_eventuallyEq hev

variable [T2Space N₀]

/-- The framed zero-sphere of the saddle. -/
theorem exists_footSphere : ∃ S : FramedSphere.Embedding o₀ 0 3, ∀ (u : S0)
    (w : closedBall (0 : V3) 1), S.toFun (u, w) = crossing Φ₀ (c (footPoint δ (u, w.1))) := by
  have hclip : ∀ w : closedBall (0 : V3) 1, clip w.1 = w.1 := fun w =>
    clip_eq (by nlinarith [norm_nonneg w.1, mem_closedBall_zero_iff.1 w.2])
  refine ⟨⟨fun p => crossing Φ₀ (c (footPoint δ (p.1, clip p.2.1))), fun p p' he => ?_,
    _, h.contMDiff_footMap, fun p => rfl,
    fun p => h.preservesAt_footMap p.1 (mem_closedBall_zero_iff.1 p.2.2)⟩, fun u w => ?_⟩
  · simp only [hclip] at he
    obtain ⟨e₁, e₂⟩ := h.eq_of_crossing_footPoint (mem_closedBall_zero_iff.1 p.2.2)
      (mem_closedBall_zero_iff.1 p'.2.2) he
    exact Prod.ext e₁ (Subtype.ext e₂)
  · show crossing Φ₀ (c (footPoint δ (u, clip w.1))) = _
    rw [hclip]

end IsSaddleBetween

end HandleCalculus

end
