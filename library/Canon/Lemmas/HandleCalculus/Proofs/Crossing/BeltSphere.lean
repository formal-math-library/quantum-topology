/-
The handle about the belt sphere of a saddle between two sections.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Crossing.Saddle
import Canon.Manifold.Surgery

/-!
# The belt sphere of a saddle

The sides of the box at a saddle of index one cross the upper section in a handle about the
crossings of the orbits leaving the saddle, and descending along the orbits reads it in the
framing of the zero-sphere of the saddle.

## Main results

* `HandleCalculus.IsSaddleBetween.isBeltSphere`: the belt sphere.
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

/-- The two-sphere. -/
private abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace V3 N₀] [IsManifold (𝓡 3) ∞ N₀]
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace V3 N₁] [IsManifold (𝓡 3) ∞ N₁]

variable {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {c : ℝ × V3 → M}
  {Φ₀ : ℝ × N₀ → M} {Φ₁ : ℝ × N₁ → M} {δ : ℝ} {oM : Manifold.Orientation (𝓡 4) M}
  {o₀ : Manifold.Orientation (𝓡 3) N₀} {o₁ : Manifold.Orientation (𝓡 3) N₁}

namespace IsSaddleBetween

variable (h : IsSaddleBetween X φ c Φ₀ Φ₁ δ oM o₀ o₁)
include h

/-- The box over a point of the handle is smooth in the point. -/
theorem contMDiffAt_beltPoint {x : V1} (hx : ‖x‖ ≤ 1) (v : S2) :
    ContMDiffAt ((𝓡 (0 + 1)).prod (𝓡 2)) (𝓡 4) ∞ (c ∘ beltPoint δ) (x, v) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  exact (h.contMDiffAt_box (h.beltPoint_mem hx v).1).comp (x, v)
    (((contDiff_const.mul (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).contDiff).contMDiff.comp
      contMDiff_fst).prodMk ((contDiff_id.const_smul δ).contMDiff.comp
        ((contMDiff_coe_sphere (n := 2)).comp contMDiff_snd))).contMDiffAt

variable [Nonempty N₁]

/-- The crossing of the handle has bijective differential. -/
theorem bijective_mfderiv_handle {x : V1} (hp' : ‖x‖ ≤ 1) (v : S2) :
    Bijective (mfderiv ((𝓡 (0 + 1)).prod (𝓡 2)) (𝓡 3)
      (fun p => crossing Φ₁ (c (beltPoint δ p))) (x, v)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (2 + 1))
  have hδ := h.pos
  -- the contraction, the sweep and the box
  set R : ℝ × (ℝ × V3) → ℝ × V3 := fun q =>
    (Real.exp (-q.1) * (δ * q.2.1), Real.exp q.1 • δ • q.2.2)
  set J : ℝ × (EuclideanSpace ℝ (Fin (0 + 1)) × S2) → ℝ × (ℝ × V3) :=
    Prod.map id (Prod.map (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)) Subtype.val)
  have hpd : MDifferentiableAt (𝓡 (0 + 1)) 𝓘(ℝ, ℝ)
      (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)) x :=
    (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).differentiableAt.mdifferentiableAt
  have hvd : MDifferentiableAt (𝓡 2) (𝓡 3) (Subtype.val : S2 → V3) v :=
    (show ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : S2 → V3) from
      contMDiff_coe_sphere).mdifferentiableAt (by simp)
  have hJd : MDifferentiableAt (𝓘(ℝ, ℝ).prod ((𝓡 (0 + 1)).prod (𝓡 2)))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) J (0, (x, v)) :=
    mdifferentiableAt_id.prodMap (hpd.prodMap hvd)
  set L : ℝ × (ℝ × V3) →L[ℝ] ℝ × V3 :=
    ((δ • (ContinuousLinearMap.fst ℝ ℝ V3).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × V3))) -
        (δ * x 0) • ContinuousLinearMap.fst ℝ ℝ (ℝ × V3)).prod
      ((δ • (ContinuousLinearMap.snd ℝ ℝ V3).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × V3))) +
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × V3)).smulRight (δ • v.1))
  have hR : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) (𝓘(ℝ, ℝ).prod (𝓡 3)) R
      ((0 : ℝ), (x 0, v.1)) L := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (x 0, v.1)))).neg.exp.mul
      ((hasFDerivAt_fst.comp ((0 : ℝ), (x 0, v.1)) hasFDerivAt_snd).const_mul δ)
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (x 0, v.1)))).exp.smul
      ((hasFDerivAt_snd.comp ((0 : ℝ), (x 0, v.1)) hasFDerivAt_snd).const_smul δ)
    have hf : HasFDerivAt R L ((0 : ℝ), (x 0, v.1)) := by
      refine (h1.prodMk h2).congr_fderiv ?_
      ext q <;> simp [L]
    exact hf.hasMFDerivAt
  have hJ : J ((0 : ℝ), (x, v)) = ((0 : ℝ), (x 0, v.1)) := rfl
  have hAd : HasMFDerivAt (𝓘(ℝ, ℝ).prod ((𝓡 (0 + 1)).prod (𝓡 2))) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (R ∘ J) ((0 : ℝ), (x, v)) (L.comp (mfderiv _ _ J ((0 : ℝ), (x, v)))) :=
    (hJ ▸ hR).comp _ hJd.hasMFDerivAt
  have hinj : Injective (L.comp (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 (0 + 1)).prod (𝓡 2)))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) J ((0 : ℝ), (x, v)))) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨s, b, e⟩ hs => ?_
    set e' : V3 := mfderiv (𝓡 2) (𝓡 3) (Subtype.val : S2 → V3) v e
    have hJv : mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 (0 + 1)).prod (𝓡 2)))
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) J ((0 : ℝ), (x, v)) (s, b, e) =
          (s, b.ofLp 0, e') := by
      rw [mfderiv_prodMap mdifferentiableAt_id (hpd.prodMap hvd), mfderiv_id,
        mfderiv_prodMap hpd hvd, mfderiv_eq_fderiv,
        (EuclideanSpace.proj (0 : Fin 1) (𝕜 := ℝ)).fderiv]
      rfl
    change L (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 (0 + 1)).prod (𝓡 2)))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) J ((0 : ℝ), (x, v)) (s, b, e)) = 0 at hs
    rw [hJv] at hs
    have h1 : δ * b.ofLp 0 - δ * x 0 * s = 0 := congrArg Prod.fst hs
    have h2 : δ • e' + s • δ • v.1 = 0 := congrArg Prod.snd hs
    have horth : ⟪v.1, e'⟫ = 0 := by
      have hmem : e' ∈ (mvfderiv (𝓡 2) (Subtype.val : S2 → V3) v).range := ⟨e, rfl⟩
      rw [range_mvfderiv_subtypeVal] at hmem
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hmem
    have hs0 : s = 0 := by
      have := congrArg (fun z : V3 => ⟪v.1, z⟫) h2
      simp only [inner_add_right, real_inner_smul_right, horth, inner_zero_right,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 v.2] at this
      simpa [hδ.ne'] using this
    subst hs0
    rw [zero_smul, add_zero, smul_eq_zero_iff_right hδ.ne'] at h2
    rw [mul_zero, sub_zero, mul_eq_zero] at h1
    refine Prod.ext rfl (Prod.ext (PiLp.ext fun i => ?_)
      (injective_mvfderiv_subtypeVal_sphere v (h2.trans (map_zero _).symm)))
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact h1.resolve_left hδ.ne'
  have hRJ : (R ∘ J) ((0 : ℝ), (x, v)) = beltPoint δ (x, v) := by simp [R, J, beltPoint]
  have hcd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) c ((R ∘ J) ((0 : ℝ), (x, v))) := by
    rw [hRJ]; exact (h.contMDiffAt_box (h.beltPoint_mem hp' v).1).mdifferentiableAt (by simp)
  have hev : (fun q : ℝ × (EuclideanSpace ℝ (Fin (0 + 1)) × S2) => φ q.1 (c (beltPoint δ q.2)))
      =ᶠ[𝓝 ((0 : ℝ), (x, v))] c ∘ (R ∘ J) :=
    (h.orbitMap_box (a := beltPoint δ) (by unfold beltPoint; fun_prop)
      (h.beltPoint_mem hp' v).1).trans
      (Eventually.of_forall fun q => by simp [R, J, beltPoint])
  refine bijective_mfderiv_crossing_comp h.isLocalDiffeomorph_high h.injective_high h.flow_high
    (h.contMDiffAt_beltPoint hp' v)
    ((h.mem_high_iff _ (h.beltPoint_mem hp' v).1).2 (h.beltPoint_mem hp' v).2)
    ((hcd.comp _ hAd.mdifferentiableAt).congr_of_eventuallyEq hev) ?_
  rw [hev.mfderiv_eq, mfderiv_comp _ hcd hAd.mdifferentiableAt, hAd.mfderiv]
  refine (hRJ ▸ h.bijective_box (h.beltPoint_mem hp' v).1).comp ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
    (V := ℝ × (V1 × EuclideanSpace ℝ (Fin 2))) (V₂ := ℝ × V3) (by simp)
    (f := (show ℝ × (V1 × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ × V3 from
      L.comp (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 (0 + 1)).prod (𝓡 2)))
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) J ((0 : ℝ), (x, v)))).toLinearMap)).1 hinj

/-- The handle crosses the upper section in distinct points. -/
theorem eq_of_crossing_beltPoint {x x' : V1} (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) {v v' : S2}
    (he : crossing Φ₁ (c (beltPoint δ (x, v))) = crossing Φ₁ (c (beltPoint δ (x', v')))) :
    x = x' ∧ v = v' := by
  obtain ⟨hm, hne⟩ := h.beltPoint_mem hx v
  obtain ⟨hm', hne'⟩ := h.beltPoint_mem hx' v'
  obtain ⟨h₁, h₂⟩ := h.norm_beltPoint hx v
  obtain ⟨h₁', h₂'⟩ := h.norm_beltPoint hx' v'
  obtain ⟨t, ht⟩ := h.exists_eq_boxFlow h.flow_high ⟨h₁, h₂.le⟩ ⟨h₁', h₂'.le⟩
    ((h.mem_high_iff _ hm).2 hne) ((h.mem_high_iff _ hm').2 hne') he
  have ht0 : t = 0 := by
    have h3 := congrArg (fun q : ℝ × V3 => ‖q.2‖) ht
    simp only [boxFlow_apply, norm_smul, h₂, h₂', Real.norm_eq_abs, Real.abs_exp] at h3
    exact (Real.exp_eq_one_iff _).1 (mul_right_cancel₀ h.pos.ne' (by rw [one_mul]; exact h3.symm))
  rw [ht0] at ht
  simp only [boxFlow_apply, neg_zero, Real.exp_zero, one_smul, beltPoint, Prod.mk.injEq] at ht
  exact ⟨eq_of_coord (mul_left_cancel₀ h.pos.ne' ht.1).symm,
    Subtype.ext (smul_right_injective V3 h.pos.ne' ht.2).symm⟩

/-- The crossings of the orbits leaving the saddle are those of the middle of the handle. -/
theorem beltSet_eq :
    beltSet Φ₀ Φ₁ = (fun p => crossing Φ₁ (c (beltPoint δ p))) '' (({0} : Set V1) ×ˢ univ) := by
  have hδ := h.pos
  have hzero := h.isFlow.map_zero
  have hadd := h.isFlow.map_add
  have h0 : ‖(0 : V1)‖ ≤ 1 := by simp
  ext y
  simp only [mem_image, mem_prod, mem_singleton_iff, mem_univ, and_true, Prod.exists]
  constructor
  · intro hy
    obtain ⟨t, q, hq, hq1, he⟩ := h.exists_of_notMem_low _ (hy : Φ₁ (0, y) ∉ range Φ₀)
    have hhigh : c q ∈ range Φ₁ := he ▸ (flow_mem_range_iff h.flow_high hadd hzero t).2 ⟨_, rfl⟩
    have hq2 : 0 < ‖q.2‖ := norm_pos_iff.2 ((h.mem_high_iff q hq).1 hhigh)
    let v : S2 := ⟨‖q.2‖⁻¹ • q.2, by simp [norm_smul, hq2.ne']⟩
    have hflow : boxFlow (Real.log (δ / ‖q.2‖)) q = beltPoint δ (0, v) := by
      rw [boxFlow_apply, hq1, smul_zero, Real.exp_log (div_pos hδ hq2)]
      refine Prod.ext (by simp [beltPoint]) ?_
      simp [beltPoint, v, smul_smul, div_eq_mul_inv]
    refine ⟨0, v, rfl, ?_⟩
    rw [← hflow, ← h.isFlowBox.flow_eq q hq _ (hflow ▸ (h.beltPoint_mem h0 v).1),
      crossing_flow h.injective_high h.flow_high hhigh, ← he, h.flow_high,
      crossing_apply h.injective_high]
  · rintro ⟨x, v, rfl, rfl⟩ hy
    obtain ⟨hm, hne⟩ := h.beltPoint_mem h0 v
    obtain ⟨s, hs⟩ := exists_eq_crossing ((h.mem_high_iff _ hm).2 hne)
    have hc : c (beltPoint δ (0, v)) ∈ range Φ₀ := by
      rw [← hs, ← add_zero s, ← h.flow_high]
      exact (flow_mem_range_iff h.flow_low hadd hzero s).2 hy
    exact (h.mem_low_iff _ hm).1 hc (by simp [beltPoint])

variable [Nonempty N₀]

/-- Descending reads the handle in the side of the box. -/
theorem descent_handle (u : S0) (v : S2) {w : V3} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hw : w = θ • (v : V3)) :
    descent Φ₀ Φ₁ (crossing Φ₁ (c (beltPoint δ (θ • (u : V1), v)))) =
      crossing Φ₀ (c (footPoint δ (u, w))) := by
  have hwn : ‖w‖ = θ := by
    rw [hw, norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_eq_abs, abs_of_pos hθ0]
  have hpt : ‖θ • (u : V1)‖ ≤ 1 := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one, Real.norm_eq_abs, abs_of_pos hθ0]
    exact hθ1
  have hflow : boxFlow (Real.log θ) (beltPoint δ (θ • (u : V1), v)) = footPoint δ (u, w) := by
    rw [boxFlow_apply, Real.exp_neg, Real.exp_log hθ0]
    refine Prod.ext ?_ ?_
    · simp only [beltPoint, footPoint, PiLp.smul_apply, smul_eq_mul]; field_simp
    · simp only [beltPoint, footPoint, hw, smul_smul, mul_comm]
  obtain ⟨hm, hne⟩ := h.beltPoint_mem hpt v
  have hne' : (beltPoint δ (θ • (u : V1), v)).1 ≠ 0 := fun e => by
    have := abs_coord u
    simp [beltPoint, h.pos.ne', hθ0.ne'] at e
    simp [e] at this
  obtain ⟨s, hs⟩ := exists_eq_crossing ((h.mem_high_iff _ hm).2 hne)
  have e : Φ₁ (0, crossing Φ₁ (c (beltPoint δ (θ • (u : V1), v)))) =
      φ (-s) (c (beltPoint δ (θ • (u : V1), v))) := by
    conv_rhs => rw [← hs, h.flow_high, neg_add_cancel]
  rw [descent, e, crossing_flow h.injective_low h.flow_low ((h.mem_low_iff _ hm).2 hne'), ← hflow,
    h.crossing_boxFlow hm (hflow ▸ (h.footPoint_mem u (by linarith)).1) hne']

variable [T2Space N₀]

/-- The crossings of the orbits leaving the saddle are the belt sphere. -/
theorem isBeltSphere {S : FramedSphere.Embedding o₀ 0 3}
    (hS : ∀ (u : S0) (w : closedBall (0 : V3) 1),
      S.toFun (u, w) = crossing Φ₀ (c (footPoint δ (u, w.1)))) :
    S.IsBeltSphere (descent Φ₀ Φ₁) (beltSet Φ₀ Φ₁) := by
  refine ⟨fun p => crossing Φ₁ (c (beltPoint δ p)), ?_, ?_,
    fun p hp => h.bijective_mfderiv_handle (mem_ball_zero_iff.1 hp.1).le p.2, h.beltSet_eq, ?_⟩
  · rintro ⟨x, v⟩ hx ⟨x', v'⟩ hx' he
    obtain ⟨e₁, e₂⟩ := h.eq_of_crossing_beltPoint (mem_closedBall_zero_iff.1 hx.1)
      (mem_closedBall_zero_iff.1 hx'.1) he
    exact Prod.ext e₁ e₂
  · intro p hp
    have hp' : ‖p.1‖ ≤ 1 := (mem_ball_zero_iff.1 hp.1).le
    obtain ⟨hm, hne⟩ := h.beltPoint_mem hp' p.2
    exact (contMDiffAt_crossing_comp h.isLocalDiffeomorph_high h.injective_high
      (h.contMDiffAt_beltPoint hp' p.2) ((h.mem_high_iff _ hm).2 hne)).contMDiffWithinAt
  · intro u v w θ hθ hw
    rw [hS]
    exact h.descent_handle u v hθ.1 hθ.2 hw

end IsSaddleBetween

end HandleCalculus

end
