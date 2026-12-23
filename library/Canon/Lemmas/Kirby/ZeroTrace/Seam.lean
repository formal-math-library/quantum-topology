/-
The inverse of the map of the ball of a 0-trace, extended across the attaching region.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Kirby.ZeroTrace.Gluing
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The seam of a 0-trace

Let `g` and `η` be the maps of the ball and of the handle of a 0-trace `W`.  In a chart of `W`
both extend smoothly across the boundaries of their domains, to local diffeomorphisms.  So along
the open attaching region `W` has no boundary, since otherwise both maps would cover the points
just inside; and the inverse of `g` extends to a smooth map `L : W → ℝ⁴` which is a
diffeomorphism of a neighbourhood of any compact part of that region onto an open set of `ℝ⁴`.

## Main results

* `Kirby.TraceGluing.isInteriorPoint_seam`: the open attaching region is interior.
* `Kirby.TraceGluing.exists_seamInverse`: the extended inverse.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

namespace Kirby

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

/-- In a chart, a local diffeomorphism within a region with smooth boundary extends to a local
diffeomorphism across the boundary. -/
theorem exists_chart_extension {f : E → W} {s : Set E} {ρ : E → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    {p v : E} (hv : fderiv ℝ ρ p v ≠ 0) (hs : ∀ᶠ y in 𝓝 p, y ∈ s ↔ 0 ≤ ρ y) (hps : p ∈ s)
    (hud : UniqueDiffWithinAt ℝ s p)
    (hf : ∀ᶠ y in 𝓝 p, y ∈ s → ContMDiffWithinAt 𝓘(ℝ, E) (𝓡∂ 4) ∞ f s y)
    (hfp : IsLocalDiffeomorphWithinAt (𝓡∂ 4) f s p) :
    ∃ Γ : OpenPartialHomeomorph E (EuclideanSpace ℝ (Fin 4)), p ∈ Γ.source ∧
      ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target ∧
      ∀ y ∈ Γ.source, (y ∈ s ↔ 0 ≤ ρ y) ∧ (y ∈ s →
        f y ∈ (extChartAt (𝓡∂ 4) (f p)).source ∧ Γ y = extChartAt (𝓡∂ 4) (f p) (f y)) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨hfp, A, hA, hAb⟩ := hfp
  set κ := extChartAt (𝓡∂ 4) (f p) with hκ
  have hsrc : ∀ᶠ y in 𝓝 p, y ∈ s → f y ∈ κ.source :=
    eventually_nhdsWithin_iff.1
      (hfp.continuousWithinAt.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (f p)))
  obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 (hs.and (hf.and hsrc))
  have hκf : ContDiffOn ℝ ∞ (κ ∘ f) (U ∩ {y | 0 ≤ ρ y}) := by
    intro y hy
    have hys : y ∈ s := (hU y hy.1).1.2 hy.2
    have h1 : ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ κ (f y) :=
      contMDiffAt_extChartAt' (by simpa [κ, extChartAt_source] using (hU y hy.1).2.2 hys)
    exact (contMDiffWithinAt_iff_contDiffWithinAt.1
      (h1.comp_contMDiffWithinAt y ((hU y hy.1).2.1 hys))).mono fun z hz => (hU z hz.1).1.2 hz.2
  obtain ⟨g, O, hO, hpO, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_of_regular
    hUo hpU (hρ.contDiffOn) hv (hUo.mem_nhds hpU) hκf
  have hgκ : ∀ y ∈ O ∩ U, y ∈ s → g y = κ (f y) := fun y hy hys =>
    hgf y hy.1 ((hU y hy.2).1.1 hys)
  -- its differential is that of the map
  have hκfd : HasFDerivWithinAt (κ ∘ f) (A : E →L[ℝ] EuclideanSpace ℝ (Fin 4)) s p := by
    have h := hA.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, inter_univ, preimage_id,
      Function.comp_id, id] at h
    exact h
  have heq : g =ᶠ[𝓝[s] p] κ ∘ f := by
    filter_upwards [nhdsWithin_le_nhds ((hO.inter hUo).mem_nhds ⟨hpO, hpU⟩),
      self_mem_nhdsWithin] with y hy hys using hgκ y hy hys
  have hgd : fderiv ℝ g p = (A : E →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
    hud.eq (((hg.contDiffAt (hO.mem_nhds hpO)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (hκfd.congr_of_eventuallyEq heq (hgκ p ⟨hpO, hpU⟩ hps))
  let Ae : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4) := ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.2 hAb.1) (LinearMap.range_eq_top.2 hAb.2)
  obtain ⟨Γ, hpΓ, hΓU, hΓg, hΓs, hΓs'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (hO.inter hUo) ⟨hpO, hpU⟩ (hg.mono inter_subset_left) (A := Ae)
    (((hg.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (hgd.trans (ContinuousLinearMap.ext fun w => rfl)))
  exact ⟨Γ, hpΓ, hΓs, hΓs', fun y hy => ⟨(hU y (hΓU hy).2).1, fun hys =>
    ⟨(hU y (hΓU hy).2).2.2 hys, by rw [hΓg, hgκ y (hΓU hy) hys]⟩⟩⟩

/-- A local diffeomorphism within a region with smooth boundary that sends a boundary point of
the region to a boundary point covers the points just inside from the open region. -/
theorem eventually_mem_image_of_isBoundaryPoint {f : E → W} {s : Set E} {ρ : E → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) {p v : E} (hv : fderiv ℝ ρ p v ≠ 0) (hρp : ρ p = 0)
    (hs : ∀ᶠ y in 𝓝 p, y ∈ s ↔ 0 ≤ ρ y) (hps : p ∈ s) (hud : UniqueDiffWithinAt ℝ s p)
    (hf : ∀ᶠ y in 𝓝 p, y ∈ s → ContMDiffWithinAt 𝓘(ℝ, E) (𝓡∂ 4) ∞ f s y)
    (hfp : IsLocalDiffeomorphWithinAt (𝓡∂ 4) f s p) (hb : (𝓡∂ 4).IsBoundaryPoint (f p))
    {U : Set E} (hU : U ∈ 𝓝 p) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y ∈ U, y ∈ s ∧ 0 < ρ y ∧ f y = (extChartAt (𝓡∂ 4) (f p)).symm
      (extChartAt (𝓡∂ 4) (f p) (f p) + t • EuclideanSpace.single 0 1) := by
  obtain ⟨Γ, hpΓ, hΓ, hΓ', hΓf⟩ := exists_chart_extension hρ hv hs hps hud hf hfp
  set κ := extChartAt (𝓡∂ 4) (f p) with hκ
  set e₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1 with he₀
  let h : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  have hh : h e₀ = 1 := by simp [h, e₀]
  have hnn : ∀ y ∈ Γ.source, 0 ≤ ρ y → 0 ≤ h (Γ y) := fun y hy hρy => by
    rw [((hΓf y hy).2 ((hΓf y hy).1.2 hρy)).2]
    have : κ (f y) ∈ range (𝓡∂ 4) := mem_range_self _
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have hzero : h (Γ p) = 0 := by
    rw [((hΓf p hpΓ).2 hps).2]
    have h1 := ((𝓡∂ 4)).isBoundaryPoint_iff.1 hb
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1.symm
  have hΓd : HasFDerivAt Γ (fderiv ℝ Γ p) p :=
    ((hΓ.contDiffAt (Γ.open_source.mem_nhds hpΓ)).differentiableAt (by simp)).hasFDerivAt
  have hρd : HasFDerivAt ρ (fderiv ℝ ρ p) p := (hρ.differentiable (by simp) p).hasFDerivAt
  set A := fderiv ℝ Γ p
  set dρ := fderiv ℝ ρ p
  -- vectors into the region go to vectors into the half-space
  have hside : ∀ w, 0 < dρ w → 0 ≤ h (A w) := by
    intro w hw
    have hl : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have h1 : HasDerivAt (fun t : ℝ => h (Γ (p + t • w))) (h (A w)) 0 :=
      h.hasFDerivAt.comp_hasDerivAt 0 (hΓd.comp_hasDerivAt_of_eq 0 hl (by simp))
    have h2 : HasDerivAt (fun t : ℝ => ρ (p + t • w)) (dρ w) 0 :=
      hρd.comp_hasDerivAt_of_eq 0 hl (by simp)
    refine ge_of_tendsto h1.tendsto_slope_zero_right ?_
    have hsrc : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • w ∈ Γ.source := by
      have hc : Continuous fun t : ℝ => p + t • w := by fun_prop
      exact nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
        (Γ.open_source.mem_nhds (by simpa using hpΓ)))
    filter_upwards [hsrc, h2.tendsto_slope_zero_right.eventually (eventually_gt_nhds hw),
      self_mem_nhdsWithin] with t ht hρt (htpos : 0 < t)
    simp only [zero_add, zero_smul, add_zero, hρp, sub_zero, smul_eq_mul, hzero] at hρt ⊢
    exact mul_nonneg (inv_nonneg.2 htpos.le)
      (hnn _ ht ((pos_iff_pos_of_mul_pos hρt).1 (inv_pos.2 htpos)).le)
  obtain ⟨Ainv, hAinv⟩ : ∃ B : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      (B : E →L[ℝ] EuclideanSpace ℝ (Fin 4)) = A := by
    obtain ⟨-, Ag, hAg, hAgb⟩ := hfp
    have hfd : HasFDerivWithinAt Γ (Ag : E →L[ℝ] EuclideanSpace ℝ (Fin 4)) s p := by
      have h3 : HasFDerivWithinAt (κ ∘ f) (Ag : E →L[ℝ] EuclideanSpace ℝ (Fin 4)) s p := by
        have h := hAg.2
        simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
          PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, inter_univ, preimage_id,
          Function.comp_id, id] at h
        exact h
      refine h3.congr_of_eventuallyEq ?_ ((hΓf p hpΓ).2 hps).2
      filter_upwards [nhdsWithin_le_nhds (Γ.open_source.mem_nhds hpΓ), self_mem_nhdsWithin]
        with y hy hys using ((hΓf y hy).2 hys).2
    refine ⟨ContinuousLinearEquiv.ofBijective Ag (LinearMap.ker_eq_bot.2 hAgb.1)
      (LinearMap.range_eq_top.2 hAgb.2), ?_⟩
    rw [hud.eq hΓd.hasFDerivWithinAt hfd]
    rfl
  set w := Ainv.symm e₀ with hw
  have hAw : A w = e₀ := by rw [← hAinv]; exact Ainv.apply_symm_apply e₀
  set e : E := (dρ v)⁻¹ • v with he
  have hρe : dρ e = 1 := by rw [he, map_smul, smul_eq_mul, inv_mul_cancel₀ hv]
  have hker : ∀ u, dρ u = 0 → 0 ≤ h (A u) := by
    intro u hu
    by_contra hlt
    rw [not_le] at hlt
    have hc := hside e (by rw [hρe]; exact one_pos)
    obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, ε * h (A e) < -h (A u) := by
      refine ⟨-h (A u) / (2 * (h (A e) + 1)), div_pos (by linarith) (by linarith), ?_⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    have := hside (u + ε • e) (by simp [hu, hρe, hε])
    simp only [map_add, map_smul, smul_eq_mul] at this
    linarith
  have hwpos : 0 < dρ w := by
    have h0 : h (A (w - dρ w • e)) = 0 := by
      have hu : dρ (w - dρ w • e) = 0 := by simp [hρe]
      refine le_antisymm ?_ (hker _ hu)
      have := hker (-(w - dρ w • e)) (by rw [map_neg, hu, neg_zero])
      rw [map_neg, map_neg] at this
      linarith
    simp only [map_sub, map_smul, smul_eq_mul, hAw, hh] at h0
    have hc := hside e (by rw [hρe]; exact one_pos)
    by_contra hle
    rw [not_lt] at hle
    nlinarith
  -- the inward segment is covered
  set q₀ := Γ p
  have hl : HasDerivAt (fun t : ℝ => q₀ + t • e₀) e₀ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add q₀
  have hq : q₀ ∈ Γ.target := Γ.map_source hpΓ
  have hsymm : HasFDerivAt Γ.symm (Ainv.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] E) q₀ :=
    Γ.hasFDerivAt_symm hq (by rw [Γ.left_inv hpΓ, hAinv]; exact hΓd)
  have hu : HasDerivAt (fun t : ℝ => Γ.symm (q₀ + t • e₀)) w 0 :=
    hsymm.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hr : HasDerivAt (fun t : ℝ => ρ (Γ.symm (q₀ + t • e₀))) (dρ w) 0 :=
    hρd.comp_hasDerivAt_of_eq 0 hu (by simp [q₀, Γ.left_inv hpΓ])
  have htgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), q₀ + t • e₀ ∈ Γ.target ∧ Γ.symm (q₀ + t • e₀) ∈ U :=
    nhdsWithin_le_nhds <| Filter.Eventually.and
      (hl.continuousAt.preimage_mem_nhds (Γ.open_target.mem_nhds (by simpa using hq)))
      (hu.continuousAt.preimage_mem_nhds (by simpa [q₀, Γ.left_inv hpΓ] using hU))
  filter_upwards [htgt, hr.tendsto_slope_zero_right.eventually (eventually_gt_nhds hwpos),
    self_mem_nhdsWithin] with t ht hρt (htpos : 0 < t)
  simp only [zero_add, zero_smul, add_zero, q₀, Γ.left_inv hpΓ, hρp, sub_zero,
    smul_eq_mul] at hρt
  set y := Γ.symm (q₀ + t • e₀) with hy
  have hρy : 0 < ρ y := (pos_iff_pos_of_mul_pos hρt).1 (inv_pos.2 htpos)
  have hys : y ∈ Γ.source := Γ.map_target ht.1
  have hyss : y ∈ s := (hΓf y hys).1.2 hρy.le
  refine ⟨y, ht.2, hyss, hρy, ?_⟩
  obtain ⟨h1, h2⟩ := (hΓf y hys).2 hyss
  rw [Γ.right_inv ht.1] at h2
  rw [← κ.left_inv h1, ← h2]
  show κ.symm (Γ p + t • e₀) = κ.symm (κ (f p) + t • e₀)
  rw [((hΓf p hpΓ).2 hps).2]

namespace TraceGluing

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  (G : TraceGluing T W)

/-- The torus of the tube in `ℝ⁴` is closed. -/
theorem isClosed_torus (T : Knot.Tube K) : IsClosed (Subtype.val '' T.boundaryTorus 0 :
    Set (EuclideanSpace ℝ (Fin 4))) := by
  have h : Subtype.val '' T.boundaryTorus 0 = tubePoint T '' (univ ×ˢ sphere (0 : ℂ) 1) := by
    ext p
    constructor
    · rintro ⟨_, ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩, rfl⟩
      exact ⟨(Circle.exp s, w), ⟨mem_univ _, hw⟩, tubePoint_exp T s w⟩
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      exact (tubePoint_mem_boundaryTorus_iff T q).2 (mem_sphere_zero_iff_norm.1 hq)
  rw [h]
  exact ((isCompact_univ.prod (isCompact_sphere 0 1)).image (continuous_tubePoint T)).isClosed

/-- The defining function of the closed ball. -/
theorem eventually_ball_iff (p : EuclideanSpace ℝ (Fin 4)) :
    ∀ᶠ y in 𝓝 p, y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ↔ 0 ≤ 1 - ‖y‖ ^ 2 :=
  .of_forall fun y => by
    rw [mem_closedBall_zero_iff, sub_nonneg, sq_le_one_iff₀ (norm_nonneg y)]

/-- The differential of `1 - ‖y‖²` at `p` in the direction `p` is `-2‖p‖²`. -/
theorem fderiv_one_sub_norm_sq (p : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) => 1 - ‖y‖ ^ 2) p p = -2 * ‖p‖ ^ 2 := by
  rw [((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_sub 1).fderiv]
  simp

include G

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Off the torus the map of the ball is smooth near a point, within the closed ball. -/
theorem eventually_contMDiffWithinAt_ball {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∉ Subtype.val '' T.boundaryTorus 0) :
    ∀ᶠ y in 𝓝 p, y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      ContMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ G.ball (closedBall 0 1) y := by
  filter_upwards [(isClosed_torus T).isOpen_compl.mem_nhds hp] with y hy hys
  exact (G.ball_diffeo y ⟨hys, hy⟩).1

/-- The open attaching region has no boundary points. -/
theorem isInteriorPoint_seam (a : Circle) {b : ℂ} (hb : ‖b‖ < 1) :
    (𝓡∂ 4).IsInteriorPoint (G.ball (tubePoint T (a, b))) := by
  set p := tubePoint T (a, b) with hp
  by_contra hI
  have hbd : (𝓡∂ 4).IsBoundaryPoint (G.ball p) :=
    ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint _).2 hI
  have hp1 : ‖p‖ = 1 := norm_tubePoint T _
  have hpt : p ∉ Subtype.val '' T.boundaryTorus 0 := by
    rw [hp, tubePoint_mem_boundaryTorus_iff]
    exact hb.ne
  have hpc : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := mem_closedBall_zero_iff.2 hp1.le
  have h1 := eventually_mem_image_of_isBoundaryPoint (v := p)
    (contDiff_const.sub (contDiff_norm_sq ℝ))
    (by rw [fderiv_one_sub_norm_sq, hp1]; norm_num) (by simp [hp1])
    (eventually_ball_iff p) hpc
    (uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall]) p hpc)
    (G.eventually_contMDiffWithinAt_ball hpt) (G.ball_diffeo p ⟨hpc, hpt⟩) hbd univ_mem
  set q : ℂ × ℂ := ((a : ℂ), b)
  have hqe : G.handle q = G.ball p := (G.ball_tubePoint hb.le).symm
  set D := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1
  have hqD : q ∈ D := ⟨mem_closedBall_zero_iff.2 a.norm_coe.le, mem_closedBall_zero_iff.2 hb.le⟩
  have hb' : ∀ᶠ y : ℂ × ℂ in 𝓝 q, ‖y.2‖ < 1 :=
    (continuous_snd.norm).continuousAt.eventually_lt continuousAt_const hb
  have hoff : ∀ y : ℂ × ℂ, ‖y.2‖ < 1 → y ∉ sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 :=
    fun y hy h => hy.ne (mem_sphere_zero_iff_norm.1 h.2)
  have h2 := eventually_mem_image_of_isBoundaryPoint (f := G.handle) (s := D)
    (ρ := fun y : ℂ × ℂ => 1 - ‖y.1‖ ^ 2) (v := (q.1, 0))
    (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_fst))
    (by
      have hd : HasFDerivAt (fun y : ℂ × ℂ => 1 - ‖y.1‖ ^ 2)
          (-((2 • innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))) q :=
        ((hasStrictFDerivAt_norm_sq q.1).hasFDerivAt.comp q
          (hasFDerivAt_fst (𝕜 := ℝ))).const_sub 1
      rw [hd.fderiv]
      simp [q])
    (by show 1 - ‖(a : ℂ)‖ ^ 2 = 0; rw [a.norm_coe]; norm_num)
    (by
      filter_upwards [hb'] with y hy
      simp [D, sq_le_one_iff₀ (norm_nonneg y.1), hy.le])
    hqD (uniqueDiffOn_convex ((convex_closedBall _ _).prod (convex_closedBall _ _))
      (by
        rw [interior_prod_eq, interior_closedBall _ one_ne_zero]
        exact ⟨0, mem_ball_self one_pos, mem_ball_self one_pos⟩) q hqD)
    (by
      filter_upwards [hb'] with y hy hyD
      exact (G.handle_diffeo y ⟨hyD, hoff y hy⟩).1)
    (G.handle_diffeo q ⟨hqD, hoff q hb⟩) (hqe ▸ hbd) univ_mem
  rw [hqe] at h2
  obtain ⟨t, ⟨y, -, hy, hyρ, e1⟩, ⟨z, -, hz, hzρ, e2⟩⟩ := (h1.and h2).exists
  refine G.ball_ne_handle (mem_closedBall_zero_iff.1 hy) ?_ (mem_closedBall_zero_iff.1 hz.2)
    (e1.trans e2.symm)
  have : ‖z.1‖ ^ 2 < 1 := by linarith
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 this

/-- **The seam inverse.**  For `r < 1` the inverse of the map of the ball extends to a smooth map
`L` of `W` into `ℝ⁴` which, on an open set `O` of interior points around the points
`T (t, b)`, `‖b‖ ≤ r`, is injective with bijective differential, and has no other points over
the closed ball. -/
theorem exists_seamInverse {r : ℝ} (hr : r < 1) :
    ∃ (L : W → EuclideanSpace ℝ (Fin 4)) (O : Set W),
      ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ L ∧ IsOpen O ∧
      O ⊆ (𝓡∂ 4).interior W ∧ InjOn L O ∧
      (∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ L x) ∧
      (∀ p ∈ seamSet T r, G.ball p ∈ O) ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, G.ball p ∈ O → L (G.ball p) = p) ∧
      ∀ x ∈ O, ‖L x‖ ≤ 1 → G.ball (L x) = x := by
  classical
  have := G.t2Space
  have := G.compactSpace
  have hseam : ∀ p ∈ seamSet T r, ‖p‖ = 1 ∧ p ∉ Subtype.val '' T.boundaryTorus 0 ∧
      (𝓡∂ 4).IsInteriorPoint (G.ball p) := by
    rintro _ ⟨⟨a, b⟩, ⟨-, hb⟩, rfl⟩
    have hb1 : ‖b‖ < 1 := (mem_closedBall_zero_iff.1 hb).trans_lt hr
    exact ⟨norm_tubePoint T _, fun h => hb1.ne ((tubePoint_mem_boundaryTorus_iff T _).1 h),
      G.isInteriorPoint_seam a hb1⟩
  obtain ⟨C₁, hC₁, hsC₁, hC₁sub⟩ := exists_compact_between (isCompact_seamSet T r)
    ((isClosed_torus T).isOpen_compl.inter (isOpen_compl_singleton (x := (0 : EuclideanSpace ℝ (Fin 4)))))
    fun p hp => ⟨(hseam p hp).2.1, fun h0 => by
      have := (hseam p hp).1
      rw [mem_singleton_iff] at h0
      rw [h0, norm_zero] at this
      exact zero_ne_one this⟩
  set A : Set (EuclideanSpace ℝ (Fin 4)) := C₁ ∩ closedBall 0 1 with hAdef
  have hA : IsCompact A := hC₁.inter_right isClosed_closedBall
  set C : Set W := G.ball '' A with hCdef
  have hC : IsClosed C := (hA.image_of_continuousOn
    (G.continuousOn_ball.mono inter_subset_right)).isClosed
  set inv : W → EuclideanSpace ℝ (Fin 4) := invFunOn G.ball (closedBall 0 1)
  have hinv : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, inv (G.ball p) = p := fun p hp =>
    G.injOn_ball.leftInvOn_invFunOn hp
  obtain ⟨L, hL, hLeq⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓡∂ 4) hC (f := inv)
    (by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨hpt, hp0⟩ := hC₁sub hp.1
      obtain ⟨Γ, hpΓ, -, hΓ', hΓf⟩ := exists_chart_extension (v := p)
        (contDiff_const.sub (contDiff_norm_sq ℝ))
        (by rw [fderiv_one_sub_norm_sq]; simpa using hp0) (eventually_ball_iff p) hp.2
        (uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall]) p hp.2)
        (G.eventually_contMDiffWithinAt_ball hpt) (G.ball_diffeo p ⟨hp.2, hpt⟩)
      set κ := extChartAt (𝓡∂ 4) (G.ball p)
      set B : Set W := G.ball '' (closedBall 0 1 \ Γ.source)
      have hB : IsClosed B := (((isCompact_closedBall 0 1).diff Γ.open_source).image_of_continuousOn
        (G.continuousOn_ball.mono sdiff_subset)).isClosed
      have hpB : G.ball p ∉ B := by
        rintro ⟨p', ⟨hp', hp'Γ⟩, e⟩
        exact hp'Γ (G.injOn_ball hp' hp.2 e ▸ hpΓ)
      have hκp : κ (G.ball p) ∈ Γ.target := by
        rw [← ((hΓf p hpΓ).2 hp.2).2]
        exact Γ.map_source hpΓ
      refine ⟨(κ.source ∩ κ ⁻¹' Γ.target) ∩ Bᶜ,
        inter_mem (inter_mem (extChartAt_source_mem_nhds _)
          ((continuousAt_extChartAt _).preimage_mem_nhds (Γ.open_target.mem_nhds hκp)))
          (hB.isOpen_compl.mem_nhds hpB), Γ.symm ∘ κ, ?_, ?_⟩
      · exact (contMDiffOn_iff_contDiffOn.2 hΓ').comp
          (contMDiffOn_extChartAt.mono fun z hz => by
            simpa [κ, extChartAt_source] using hz.1.1) fun z hz => hz.1.2
      · rintro _ ⟨⟨-, hzB⟩, p', hp', rfl⟩
        have hp'Γ : p' ∈ Γ.source := by
          by_contra h
          exact hzB ⟨p', ⟨hp'.2, h⟩, rfl⟩
        show Γ.symm (κ (G.ball p')) = inv (G.ball p')
        rw [← ((hΓf p' hp'Γ).2 hp'.2).2, Γ.left_inv hp'Γ, hinv p' hp'.2])
  have hLA : ∀ p ∈ A, L (G.ball p) = p := fun p hp => by
    rw [hLeq ⟨p, hp, rfl⟩, hinv p hp.2]
  -- bijective differential along the seam
  have hbij : ∀ p ∈ seamSet T r,
      Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) L (G.ball p)) := by
    intro p hp
    have hpc : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := mem_closedBall_zero_iff.2 (hseam p hp).1.le
    obtain ⟨-, Ag, hAg, hAgb⟩ := G.ball_diffeo p ⟨hpc, (hseam p hp).2.1⟩
    set dL := mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) L (G.ball p)
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (L ∘ G.ball) (closedBall 0 1) p
        (dL.comp Ag) :=
      ((hL.mdifferentiableAt (by simp)).hasMFDerivAt).comp_hasMFDerivWithinAt p hAg
    have h2 : HasFDerivWithinAt (L ∘ G.ball)
        ((dL.comp Ag : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) (closedBall 0 1) p :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
    have hA' : A ∈ 𝓝[closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1] p :=
      inter_mem (nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 (hsC₁ hp))) self_mem_nhdsWithin
    have h3 : HasFDerivWithinAt (L ∘ G.ball)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) (closedBall 0 1) p := by
      refine (hasFDerivWithinAt_id p _).congr_of_eventuallyEq ?_
        (hLA p (mem_of_mem_nhdsWithin hpc hA'))
      filter_upwards [hA'] with y hy using hLA y hy
    have hud : UniqueDiffWithinAt ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) p :=
      uniqueDiffOn_convex (convex_closedBall _ _) (by simp [interior_closedBall]) p hpc
    obtain ⟨M, hM, hMw⟩ : ∃ M : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
        HasFDerivWithinAt (L ∘ G.ball) M (closedBall 0 1) p ∧ ∀ w, M w = dL (Ag w) :=
      ⟨dL.comp Ag, h2, fun _ => rfl⟩
    have key : ∀ w : EuclideanSpace ℝ (Fin 4), (dL (Ag w) : EuclideanSpace ℝ (Fin 4)) = w :=
      fun w => (hMw w).symm.trans (by rw [hud.eq hM h3]; rfl)
    refine ⟨fun x y hxy => ?_, fun w => ⟨Ag w, key w⟩⟩
    obtain ⟨x', rfl⟩ := hAgb.2 x
    obtain ⟨y', rfl⟩ := hAgb.2 y
    have e : x' = y' := (key x').symm.trans (hxy.trans (key y'))
    rw [e]
  have hK : IsCompact (G.ball '' seamSet T r) := (isCompact_seamSet T r).image_of_continuousOn
    (G.continuousOn_ball.mono fun p hp => mem_closedBall_zero_iff.2 (hseam p hp).1.le)
  let O₁ : Set W := interior {x | Bijective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) L x)} ∩ (𝓡∂ 4).interior W
  have hO₁ : IsOpen O₁ := isOpen_interior.inter ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp))
  have hld : ∀ x ∈ O₁, IsLocalDiffeomorphAt (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ L x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx.2
      (.of_forall fun y => hL.contMDiffAt) (interior_subset hx.1 :)
  have hKO₁ : G.ball '' seamSet T r ⊆ O₁ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨mem_interior_iff_mem_nhds.2
      (Manifold.eventually_bijective_mfderiv (hL.contMDiffAt.of_le (by simp)) (hbij p hp)),
      (hseam p hp).2.2⟩
  have hKinj : InjOn L (G.ball '' seamSet T r) := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ e
    rw [hLA p ⟨interior_subset (hsC₁ hp), mem_closedBall_zero_iff.2 (hseam p hp).1.le⟩,
      hLA p' ⟨interior_subset (hsC₁ hp'), mem_closedBall_zero_iff.2 (hseam p' hp').1.le⟩] at e
    rw [e]
  obtain ⟨N, hN, hNinj⟩ := hKinj.exists_mem_nhdsSet hK (fun x _ => hL.continuous.continuousAt)
    fun x hx => by
      obtain ⟨Φ, hxΦ, hΦ⟩ := hld x (hKO₁ hx)
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ,
        fun a ha b hb e => Φ.injOn ha hb (by rwa [← hΦ ha, ← hΦ hb])⟩
  set F : Set W := G.ball '' (closedBall 0 1 \ interior C₁) with hFdef
  have hF : IsClosed F := (((isCompact_closedBall 0 1).diff isOpen_interior).image_of_continuousOn
    (G.continuousOn_ball.mono sdiff_subset)).isClosed
  set O₂ : Set W := O₁ ∩ interior N ∩ Fᶜ with hO₂def
  have hO₂ : IsOpen O₂ := (hO₁.inter isOpen_interior).inter hF.isOpen_compl
  have hKO₂ : ∀ p ∈ seamSet T r, G.ball p ∈ O₂ := fun p hp =>
    ⟨⟨hKO₁ ⟨p, hp, rfl⟩, subset_interior_iff_mem_nhdsSet.2 hN ⟨p, hp, rfl⟩⟩,
      fun ⟨p', ⟨hp', hp'C⟩, e⟩ => hp'C
        (G.injOn_ball hp' (mem_closedBall_zero_iff.2 (hseam p hp).1.le) e ▸ hsC₁ hp)⟩
  have hLO₂ : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, G.ball p ∈ O₂ → L (G.ball p) = p := fun p hp hpO =>
    hLA p ⟨interior_subset (not_not.1 fun h => hpO.2 ⟨p, ⟨hp, h⟩, rfl⟩), hp⟩
  obtain ⟨V, hV, hVeq⟩ := (continuousOn_iff'.1 G.continuousOn_ball) O₂ hO₂
  refine ⟨L, O₂ ∩ L ⁻¹' V, hL, hO₂.inter (hV.preimage hL.continuous), fun x hx => hx.1.1.1.2,
    hNinj.mono fun x hx => interior_subset hx.1.1.2, fun x hx => hld x hx.1.1.1,
    fun p hp => ?_, fun p hp hpO => hLO₂ p hp hpO.1, fun x hx hx1 => ?_⟩
  · have hpc : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := mem_closedBall_zero_iff.2 (hseam p hp).1.le
    refine ⟨hKO₂ p hp, ?_⟩
    show L (G.ball p) ∈ V
    rw [hLO₂ p hpc (hKO₂ p hp)]
    exact (Set.ext_iff.1 hVeq p).1 ⟨hKO₂ p hp, hpc⟩ |>.1
  · have hpc : L x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := mem_closedBall_zero_iff.2 hx1
    have hgO : G.ball (L x) ∈ O₂ := ((Set.ext_iff.1 hVeq (L x)).2 ⟨hx.2, hpc⟩).1
    exact hNinj (interior_subset hgO.1.2) (interior_subset hx.1.1.2) (hLO₂ _ hpc hgO)

end TraceGluing

end Kirby
