/-
The push of curves at a marked point of the boundary.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.BoxPush

/-!
# Ends of curves under the push at a marked point

The push of a marked surface off its boundary inside a box is not smooth at a marked centre.  But an
immersed curve that starts there stays smooth, also in families: near the centre the curve is the
parameter times a curve of vectors, and the push commutes with positive multiples.  The direction in
which the curve leaves is moved off the boundary, different directions to different ones.

## Main results

* `Published2.Links.MarkedSurface.contMDiffWithinAt_boxPush_comp`: pushed families are smooth.
* `Published2.Links.MarkedSurface.differential_velocity_boxPush`: the pushed directions.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {p : S.carrier} (B : BoundaryBox S p)

/-- **Immersed curves that start at the point of a box** are, in its coordinates, the parameter
times a smooth family of vectors of the half plane. -/
theorem exists_germ {J : Set ℝ} (hJ : Convex ℝ J) (hJd : UniqueDiffOn ℝ J) {γ : ℝ × ℝ → S.carrier}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ γ (J ×ˢ Icc 0 1)) (h0 : ∀ s ∈ J, γ (s, 0) = p) {s₀ : ℝ}
    (hs₀ : s₀ ∈ J) (hv : curveVelocityWithin S true (fun t => γ (s₀, t)) 0 ≠ 0) :
    ∃ (T : Set (ℝ × ℝ)) (g : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)),
      T ∈ 𝓝[J ×ˢ Icc (0 : ℝ) 1] (s₀, 0) ∧ ContDiffOn ℝ ∞ g T ∧
      g (s₀, 0) = Canon.differential (𝓡∂ 2) (𝓡 2) B.coord p
        (curveVelocityWithin S true (fun t => γ (s₀, t)) 0) ∧ 0 ≤ g (s₀, 0) 0 ∧
      ∀ q ∈ T, 0 ≤ q.2 ∧ g q ∈ HalfPolar.domain ∧ γ q ∈ B.nbhd ∧ B.coord (γ q) = q.2 • g q ∧
        ‖q.2 • g q‖ ≤ 1 / 4 := by
  set D : Set (ℝ × ℝ) := J ×ˢ Icc (0 : ℝ) 1
  have hD0 : ((s₀, 0) : ℝ × ℝ) ∈ D := ⟨hs₀, le_rfl, zero_le_one⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((hγ.continuousOn _ hD0).preimage_mem_nhdsWithin (B.isOpen_nbhd.mem_nhds
      (by rw [h0 s₀ hs₀]; exact B.mem_nbhd)))
  set ε := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  set J' := J ∩ Metric.ball s₀ δ
  have hs₀' : s₀ ∈ J' := ⟨hs₀, Metric.mem_ball_self hδ⟩
  have hsub : J' ×ˢ Ico (0 : ℝ) ε ⊆ D := fun q hq =>
    ⟨hq.1.1, hq.2.1, hq.2.2.le.trans (min_le_right _ _)⟩
  have hN : ∀ q ∈ J' ×ˢ Ico (0 : ℝ) ε, γ q ∈ B.nbhd := fun q hq => by
    refine hball ⟨?_, hsub hq⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hq.1.2, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hq.2.1]
    exact hq.2.2.trans_le (min_le_left _ _)
  have hf : ContDiffOn ℝ ∞ (fun q => B.coord (γ q)) (J' ×ˢ Ico (0 : ℝ) ε) :=
    contMDiffOn_iff_contDiffOn.1 (B.contMDiffOn_coord.comp (hγ.mono hsub) hN)
  obtain ⟨g, hg, hgeq, hg0⟩ := Canon.exists_eq_smul_slope (hJ.inter (convex_ball s₀ δ))
    (hJd.inter Metric.isOpen_ball) hε hf fun s hs => by rw [h0 s hs.1]; exact B.coord_self
  have hgd : g (s₀, 0) = Canon.differential (𝓡∂ 2) (𝓡 2) B.coord p
      (curveVelocityWithin S true (fun t => γ (s₀, t)) 0) := by
    have hm : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => γ (s₀, t)) (Icc 0 1) 0 :=
      ((hγ (s₀, 0) hD0).mdifferentiableWithinAt (by simp)).comp 0
        ((contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiable (n := ∞) (by simp)
          |>.mdifferentiableAt.mdifferentiableWithinAt) fun t ht => ⟨hs₀, ht⟩
    have h := (B.hasDerivWithinAt_coord (a := true) (c := fun t => γ (s₀, t)) (t := 0) hm
      (by rw [h0 s₀ hs₀]; exact B.mem_nbhd)).mono (t := paramDomain true) (s := Ico (0 : ℝ) ε)
        fun t ht => ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩
    rw [hg0 s₀ hs₀', h.derivWithin (uniqueDiffOn_Ico 0 ε 0 ⟨le_rfl, hε⟩), h0 s₀ hs₀]
  have hJ0 : J' ×ˢ Ico (0 : ℝ) ε ∈ 𝓝[D] (s₀, 0) :=
    mem_nhdsWithin.2 ⟨Metric.ball s₀ δ ×ˢ Iio ε, Metric.isOpen_ball.prod isOpen_Iio,
      ⟨Metric.mem_ball_self hδ, hε⟩, fun q hq => ⟨⟨hq.2.1, hq.1.1⟩, hq.2.2.1, hq.1.2⟩⟩
  have hc := hg.continuousOn (s₀, 0) ⟨hs₀', le_rfl, hε⟩
  have hpos : 0 ≤ g (s₀, 0) 0 := by
    have hcont : Tendsto (fun t => g (s₀, t) 0) (𝓝[Ioo 0 ε] 0) (𝓝 (g (s₀, 0) 0)) :=
      ((PiLp.continuous_apply 2 _ 0).tendsto _).comp (hc.tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨((Continuous.prodMk_right s₀).tendsto' 0 (s₀, 0) rfl).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun t ht => ⟨hs₀', Ioo_subset_Ico_self ht⟩⟩))
    have : (𝓝[Ioo (0 : ℝ) ε] 0).NeBot := left_nhdsWithin_Ioo_neBot hε
    refine ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun t ht => ?_)
    have h := B.coord_nonneg _ (hN (s₀, t) ⟨hs₀', Ioo_subset_Ico_self ht⟩)
    rw [hgeq s₀ hs₀' t (Ioo_subset_Ico_self ht), PiLp.smul_apply, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h ht.1
  have hdom : g (s₀, 0) ∈ HalfPolar.domain := HalfPolar.mem_domain hpos fun h =>
    hv (B.eq_zero_of_differential_coord B.mem_nbhd (hgd.symm.trans h))
  have hsm : ContinuousWithinAt (fun q : ℝ × ℝ => ‖q.2 • g q‖) (J' ×ˢ Ico (0 : ℝ) ε) (s₀, 0) :=
    (continuousWithinAt_snd.smul hc).norm
  refine ⟨J' ×ˢ Ico (0 : ℝ) ε ∩ {q | g q ∈ HalfPolar.domain ∧ ‖q.2 • g q‖ < 1 / 4}, g,
    inter_mem hJ0 (nhdsWithin_le_iff.2 hJ0 ((hc.eventually
      (HalfPolar.isOpen_domain.mem_nhds hdom)).and (hsm.eventually_lt_const (by simp)))),
    hg.mono inter_subset_left, hgd, hpos, fun q hq => ⟨hq.1.2.1, hq.2.1, hN q hq.1,
      hgeq q.1 hq.1.1 q.2 hq.1.2, hq.2.2.le⟩⟩

/-- The push of the vectors is smooth in the time and the vector together. -/
theorem contDiffOn_rayPush : ContDiffOn ℝ ∞
    (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => rayPush q.1 q.2) (univ ×ˢ HalfPolar.domain) :=
  HalfPolar.contDiffOn_twist (P := ℝ) (σ := 0) (A := fun x => Real.smoothTransition x.1 / 2)
    ((Real.smoothTransition.contDiff.comp contDiff_fst).div_const 2)

/-- A marked centre stays. -/
theorem boxPush_centre (u : ℝ) : boxPush B true u p = p := by
  have h : planePush true u 0 = 0 := planePush_pushCentre (b := true)
  rw [boxPush, if_pos B.mem_nbhd, B.coord_self, h]
  exact (congrArg B.point B.coord_self).symm.trans (B.point_coord p B.mem_nbhd)

/-- **Pushed families are smooth** where they start at the marked centre. -/
theorem contMDiffWithinAt_boxPush_comp {J : Set ℝ} (hJ : Convex ℝ J) (hJd : UniqueDiffOn ℝ J)
    {γ : ℝ × ℝ → S.carrier} (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ γ (J ×ˢ Icc 0 1))
    (h0 : ∀ s ∈ J, γ (s, 0) = p) {s₀ : ℝ} (hs₀ : s₀ ∈ J)
    (hv : curveVelocityWithin S true (fun t => γ (s₀, t)) 0 ≠ 0) {u : ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => boxPush B true (u q.1) (γ q))
      (J ×ˢ Icc 0 1) (s₀, 0) := by
  obtain ⟨T, g, hT, hg, -, -, hTg⟩ := exists_germ B hJ hJd hγ h0 hs₀ hv
  have hD0 : ((s₀, 0) : ℝ × ℝ) ∈ J ×ˢ Icc (0 : ℝ) 1 := ⟨hs₀, le_rfl, zero_le_one⟩
  have hmem : ((s₀, 0) : ℝ × ℝ) ∈ T := mem_of_mem_nhdsWithin hD0 hT
  have heq : ∀ q ∈ T, planePush true (u q.1) (B.coord (γ q)) = q.2 • rayPush (u q.1) (g q) :=
    fun q hq => by
      obtain ⟨h1, -, -, h2, h3⟩ := hTg q hq
      rw [h2, planePush_smul h1 h3]
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (u q.1, g q)) T :=
    (hu.comp contDiff_fst).contDiffOn.prodMk hg
  have h2 : MapsTo (fun q : ℝ × ℝ => (u q.1, g q)) T (univ ×ˢ HalfPolar.domain) :=
    fun q hq => ⟨mem_univ _, (hTg q hq).2.1⟩
  have h3 := contDiff_snd.contDiffOn.smul (contDiffOn_rayPush.comp h1 h2)
  have hsm : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => q.2 • rayPush (u q.1) (g q)) T := h3
  have h := B.contMDiffOn_point.comp hsm.contMDiffOn fun q hq => by
    rw [mem_preimage, ← heq q hq]; exact planePush_coord_mem (hTg q hq).2.2.1
  have he : ∀ q ∈ T, boxPush B true (u q.1) (γ q) = B.point (q.2 • rayPush (u q.1) (g q)) :=
    fun q hq => by rw [boxPush, if_pos (hTg q hq).2.2.1, heq q hq]
  exact ((h _ hmem).congr he (he _ hmem)).mono_of_mem_nhdsWithin hT

/-- **The pushed directions.**  The vector along which an immersed curve leaves the marked centre is
moved, in the coordinates of the box, by the push of the vectors. -/
theorem differential_velocity_boxPush {c : ℝ → S.carrier}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ c (Icc 0 1)) (h0 : c 0 = p)
    (hv : curveVelocityWithin S true c 0 ≠ 0) (u : ℝ) :
    0 ≤ Canon.differential (𝓡∂ 2) (𝓡 2) B.coord p (curveVelocityWithin S true c 0) 0 ∧
    Canon.differential (𝓡∂ 2) (𝓡 2) B.coord p
        (curveVelocityWithin S true (fun t => boxPush B true u (c t)) 0) =
      rayPush u (Canon.differential (𝓡∂ 2) (𝓡 2) B.coord p (curveVelocityWithin S true c 0)) := by
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q : ℝ × ℝ => c q.2) (univ ×ˢ Icc 0 1) :=
    hc.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2
  obtain ⟨T, g, hT, hg, hg0, hpos, hTg⟩ := exists_germ B convex_univ uniqueDiffOn_univ hγ
    (fun _ _ => h0) (mem_univ 0) hv
  refine ⟨hg0 ▸ hpos, ?_⟩
  have hsm := contMDiffWithinAt_boxPush_comp B convex_univ uniqueDiffOn_univ hγ (fun _ _ => h0)
    (mem_univ 0) hv (contDiff_const (c := u))
  have hi : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝[Icc 0 1] 0) (𝓝[univ ×ˢ Icc (0 : ℝ) 1] (0, 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨((Continuous.prodMk_right 0).tendsto' 0 _ rfl).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => ⟨mem_univ _, ht⟩⟩
  have hic : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t) := contDiff_const.prodMk contDiff_id
  have hm : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => boxPush B true u (c t)) (Icc 0 1) 0 :=
    (hsm.mdifferentiableWithinAt (by simp)).comp 0
      (hic.contMDiff.mdifferentiable (n := ∞) (by simp)).mdifferentiableAt.mdifferentiableWithinAt
      fun t ht => ⟨mem_univ _, ht⟩
  have h1 := B.hasDerivWithinAt_coord (a := true) (c := fun t => boxPush B true u (c t)) hm
    (by rw [h0, boxPush_centre]; exact B.mem_nbhd)
  rw [h0, boxPush_centre] at h1
  have hd : DifferentiableWithinAt ℝ (fun t => rayPush u (g (0, t))) (Icc 0 1) 0 := by
    have h2 := (contDiffOn_rayPush.comp ((contDiff_const (c := u)).contDiffOn.prodMk hg)
      fun q hq => ⟨mem_univ _, (hTg q hq).2.1⟩).comp hic.contDiffOn
      (fun t ht => ht : MapsTo (fun t : ℝ => ((0 : ℝ), t)) {t | ((0 : ℝ), t) ∈ T} T)
    exact (h2.differentiableOn (by simp) 0 (mem_of_mem_nhdsWithin (s := univ ×ˢ Icc (0 : ℝ) 1)
      ⟨mem_univ _, le_rfl, zero_le_one⟩ hT)).mono_of_mem_nhdsWithin (hi hT)
  have h2 : HasDerivWithinAt (fun t : ℝ => t • rayPush u (g (0, t))) (rayPush u (g (0, 0)))
      (Icc 0 1) 0 := by
    simpa using (hasDerivWithinAt_id (0 : ℝ) (Icc 0 1)).fun_smul hd.hasDerivWithinAt
  rw [← hg0]
  refine (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).eq_deriv _ h1
    (h2.congr_of_eventuallyEq ((hi.eventually hT).mono fun t ht => ?_) ?_)
  · obtain ⟨h3, -, h4, h5, h6⟩ := hTg _ ht
    show B.coord (boxPush B true u (c t)) = t • rayPush u (g (0, t))
    rw [(boxPush_mem h4).2, h5, planePush_smul h3 h6]
  · rw [h0, boxPush_centre, B.coord_self, zero_smul]

end Published2.Links.MarkedSurface
