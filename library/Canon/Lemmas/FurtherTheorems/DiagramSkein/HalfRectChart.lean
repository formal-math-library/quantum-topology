/-
Half-plane charts of a surface made from the ends of immersed rectangles.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Skein.Relative.Rails.StandardEnds
import Canon.Skein.BoundaryTangle

/-!
# Half-plane charts at the ends of rectangles

A smooth map of a rectangle to a surface with boundary, which is an immersion at the middle of one
end and takes this end to the boundary, is near that point the inverse of a half-plane chart.  So a
function on the rectangle which vanishes on this end is, near that point, the restriction of a
smooth function on the surface which vanishes on the boundary.

## Main results

* `MixedLemmas.Skein.exists_forall_isSmoothChart_of_rect`: half-plane charts with a half-disc as their
  target, in which the rectangle is the half-plane in a smaller scale.
* `MixedLemmas.Skein.exists_contMDiff_height`: one function on the surface for the ends of several
  rectangles.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.RelFibred SurfaceDiagram

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {g : ℝ × ℝ → F}

/-- Near the middle of an end which it takes to the boundary, an immersed rectangle is the inverse of
a half-plane chart. -/
theorem exists_isSmoothChart_of_rect (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g bandRect)
    (hi : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g bandRect (0, 0)))
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, g (0, t) ∈ (𝓡∂ 2).boundary F) :
    ∃ ψ : OpenPartialHomeomorph F (EuclideanHalfSpace 2), IsSmoothChart (𝓡∂ 2) ψ ∧
      halfPoint 0 0 ∈ ψ.target ∧
      ∀ z ∈ ψ.target, (z.1 0, z.1 1) ∈ bandRect ∧ ψ.symm z = g (z.1 0, z.1 1) := by
  -- the rectangle as a map of the half-plane
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let T : ℝ → ℝ := fun x => b x * x
  have hT : ContDiff ℝ ∞ T := b.contDiff.mul contDiff_id
  have hT1 : ∀ x, |T x| ≤ 1 := fun x => by
    rw [abs_mul, abs_of_nonneg b.nonneg]
    rcases le_or_gt 1 |x| with hx | hx
    · rw [b.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero]), zero_mul]
      exact zero_le_one
    · exact mul_le_one₀ b.le_one (abs_nonneg _) hx.le
  have hTe : ∀ x, |x| ≤ 1 / 2 → T x = x := fun x hx => by
    show b x * x = x
    rw [b.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero]), one_mul]
  let τ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun p => (T (p 0), T (p 1))
  have hτ : ContDiff ℝ ∞ τ := (hT.comp (by fun_prop)).prodMk (hT.comp (by fun_prop))
  have hτm : ∀ z : EuclideanHalfSpace 2, τ z.1 ∈ bandRect := fun z =>
    ⟨⟨mul_nonneg b.nonneg z.2, (abs_le.1 (hT1 _)).2⟩, abs_le.1 (hT1 _)⟩
  have hτe : ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ < 1 / 2 → τ p = (p 0, p 1) := fun p hp =>
    Prod.ext (hTe _ ((PiLp.norm_apply_le p 0).trans hp.le))
      (hTe _ ((PiLp.norm_apply_le p 1).trans hp.le))
  let f : EuclideanHalfSpace 2 → F := fun z => g (τ z.1)
  have hval : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ fun z : EuclideanHalfSpace 2 => τ z.1 :=
    hτ.contMDiff.comp (𝓡∂ 2).contMDiff
  have hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f := hg.comp_contMDiff hval hτm
  -- its differential at the origin
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod (EuclideanSpace.proj 1)
  have hL : Injective L := fun v w h => by
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  have hz : (0 : EuclideanHalfSpace 2).1 = 0 := rfl
  have hτ0 : τ (0 : EuclideanHalfSpace 2).1 = (0, 0) := hτe _ (by rw [hz, norm_zero]; norm_num)
  have hτd : HasFDerivAt τ L (0 : EuclideanHalfSpace 2).1 := by
    refine L.hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2)] with p hp
    exact hτe p (mem_ball_zero_iff.1 hp)
  have hd : HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) f 0
      ((mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g bandRect (0, 0)).comp L) := by
    have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) (fun z : EuclideanHalfSpace 2 => τ z.1) 0 L :=
      hτd.hasMFDerivAt.comp 0 (𝓡∂ 2).hasMFDerivAt
    have h2 := ((hg.mdifferentiableOn (by simp)) (0, 0)
      ⟨by norm_num, by norm_num⟩).hasMFDerivWithinAt
    rw [← hτ0] at h2 ⊢
    exact hasMFDerivWithinAt_univ.1 (h2.comp (f := fun z : EuclideanHalfSpace 2 => τ z.1) 0
      (hasMFDerivWithinAt_univ.2 h1) fun z _ => hτm z)
  have hbij : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f 0) := by
    rw [hd.mfderiv]
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g bandRect (0, 0)).comp L
    have hA : Injective A := hi.comp hL
    exact ⟨hA, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).1 hA⟩
  have hb' : ∀ᶠ y in 𝓝 (0 : EuclideanHalfSpace 2),
      y ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) → f y ∈ (𝓡∂ 2).boundary F :=
    Filter.Eventually.of_forall fun y hy => by
      have hy0 : y.1 0 = 0 := SurfaceDiagram.isBoundaryPoint_halfSpace_iff y |>.1 hy
      have h1 : τ y.1 = (0, T (y.1 1)) := by
        show (T (y.1 0), _) = _
        rw [hy0, hTe 0 (by norm_num)]
      show g (τ y.1) ∈ _
      rw [h1]
      exact hb _ (abs_le.1 (hT1 _))
  obtain ⟨Φ, h0, hΦ⟩ :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hf hbij hb'
  have hV : IsOpen {z : EuclideanHalfSpace 2 | ‖z.1‖ < 1 / 2} :=
    isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  set e := Φ.toOpenPartialHomeomorph.restrOpen _ hV
  have hes : e.source = Φ.source ∩ {z | ‖z.1‖ < 1 / 2} :=
    Φ.toOpenPartialHomeomorph.restrOpen_source _ hV
  have h00 : halfPoint 0 0 = (0 : EuclideanHalfSpace 2) := Subtype.ext (by
    rw [hz]
    ext i
    fin_cases i <;> simp [halfPoint])
  refine ⟨e.symm, ⟨Φ.contMDiffOn_invFun.mono fun y hy => ?_,
    Φ.contMDiffOn_toFun.mono fun z hz => ?_⟩, ?_, fun z hz => ?_⟩
  · have hy' : y ∈ (Φ.toPartialEquiv.restr {z | ‖z.1‖ < 1 / 2}).target := hy
    rw [PartialEquiv.restr_target] at hy'
    exact hy'.1
  · exact (hes.subset hz).1
  · rw [h00]
    refine hes.superset ⟨h0, ?_⟩
    show ‖(0 : EuclideanHalfSpace 2).1‖ < 1 / 2
    rw [hz, norm_zero]
    norm_num
  · obtain ⟨h1, h2⟩ := hes.subset hz
    have h3 := hτe z.1 h2
    refine ⟨h3 ▸ hτm z, ?_⟩
    rw [← h3]
    exact (hΦ h1).symm

/-- **Half-plane charts at the end of an immersed rectangle**, in any small scale and with the same
half-disc as their target. -/
theorem exists_forall_isSmoothChart_of_rect (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g bandRect)
    (hi : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g bandRect (0, 0)))
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, g (0, t) ∈ (𝓡∂ 2).boundary F) {U : Set F} (hU : IsOpen U)
    (h0 : g (0, 0) ∈ U) :
    ∃ ε > 0, ∀ d ∈ Ioc 0 ε, ∃ χ : OpenPartialHomeomorph F (EuclideanHalfSpace 2),
      IsSmoothChart (𝓡∂ 2) χ ∧ χ.target = {z | ‖z.1‖ < 2} ∧ χ.source ⊆ U ∧
      ∀ z ∈ χ.target, (d * z.1 0, d * z.1 1) ∈ bandRect ∧
        χ.symm z = g (d * z.1 0, d * z.1 1) := by
  obtain ⟨ψ, hψ, hψ0, hψg⟩ := exists_isSmoothChart_of_rect hg hi hb
  have h1 : (halfPoint 0 0).1 = 0 := by
    ext i
    fin_cases i <;> simp [halfPoint]
  obtain ⟨O, hO, hOT⟩ := isOpen_induced_iff.1 (ψ.symm.isOpen_inter_preimage hU)
  have h0O : (0 : EuclideanSpace ℝ (Fin 2)) ∈ O := by
    rw [← h1]
    refine hOT.superset ⟨hψ0, ?_⟩
    rw [mem_preimage, (hψg _ hψ0).2, h1]
    exact h0
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO 0 h0O
  refine ⟨ρ / 2, half_pos hρ, fun d hd => ?_⟩
  set S₀ := stretchChart d d hd.1 hd.1.ne' (OpenPartialHomeomorph.refl ℝ)
  have hV : IsOpen {z : EuclideanHalfSpace 2 | ‖z.1‖ < 2} :=
    isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  have hS₀s : IsSmoothChart (𝓡∂ 2) S₀ :=
    ⟨contMDiffOn_stretchChart hd.1 hd.1.ne' _ contDiffOn_id,
      contMDiffOn_stretchChart_symm hd.1 hd.1.ne' _ contDiffOn_id⟩
  have hS := hS₀s.restrOpen _ hV
  set S := S₀.restrOpen _ hV with hSd
  have hSs : S.source = {z | ‖z.1‖ < 2} := by
    rw [hSd, S₀.restrOpen_source]
    exact inter_eq_right.2 fun z _ => mem_univ _
  have hSv : ∀ z, (S z).1 = !₂[d * z.1 0, d * z.1 1] := fun z => rfl
  have hSm : ∀ z : EuclideanHalfSpace 2, ‖z.1‖ < 2 → S z ∈ ψ.target ∩ ψ.symm ⁻¹' U := fun z hz => by
    refine hOT.subset (hball ?_)
    have h2 : (S z).1 = d • z.1 := by
      rw [hSv]
      ext i
      fin_cases i <;> simp
    rw [mem_ball_zero_iff, h2, norm_smul, Real.norm_of_nonneg hd.1.le]
    nlinarith [norm_nonneg z.1, hd.1, hd.2]
  have hχt : (ψ.trans S.symm).target = {z | ‖z.1‖ < 2} := by
    ext z
    exact ⟨fun hz => hSs.subset hz.1, fun hz => ⟨hSs.superset hz, (hSm z hz).1⟩⟩
  refine ⟨ψ.trans S.symm, hψ.trans hS.2 hS.1, hχt, fun x hx => ?_, fun z hz => ?_⟩
  · have h2 := (hSm _ (hχt.subset ((ψ.trans S.symm).map_source hx))).2
    have h3 := (ψ.trans S.symm).left_inv hx
    rw [← h3]
    exact h2
  · have h2 := hψg _ (hSm z (hχt.subset hz)).1
    rw [hSv] at h2
    exact h2

/-- **Heights over the end of an immersed rectangle**: a function on the rectangle which vanishes at
the end comes, near the middle of the end, from a function on the surface. -/
theorem exists_contMDiff_height_of_rect [T2Space F]
    (hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g bandRect)
    (hi : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) g bandRect (0, 0)))
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, g (0, t) ∈ (𝓡∂ 2).boundary F) {H : ℝ × ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ H bandRect) (hH0 : ∀ t ∈ Icc (-1 : ℝ) 1, H (0, t) = 0) {U : Set F}
    (hU : IsOpen U) (h0 : g (0, 0) ∈ U) :
    ∃ f : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ y ∉ U, f y = 0) ∧
      (∀ y ∈ (𝓡∂ 2).boundary F, f y = 0) ∧
      ∃ ε > 0, ∀ p ∈ bandRect, ‖p‖ < ε → f (g p) = H p := by
  obtain ⟨d, hd, hχ⟩ := exists_forall_isSmoothChart_of_rect hg hi hb hU h0
  obtain ⟨χ, hχs, hχt, hχU, hχg⟩ := hχ d ⟨hd, le_rfl⟩
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let h : F → ℝ := fun y => b (χ y).1 * H (d * (χ y).1 0, d * (χ y).1 1)
  have hlt : ∀ z : EuclideanHalfSpace 2, ‖z.1‖ ≤ 1 → ‖z.1‖ < 2 := fun z hz => hz.trans_lt one_lt_two
  have hK : IsClosed (χ.symm '' {z | ‖z.1‖ ≤ 1}) := by
    refine (IsCompact.image_of_continuousOn ?_ (χ.continuousOn_symm.mono fun z hz => ?_)).isClosed
    · have h1 := (𝓡∂ 2).isClosedEmbedding.isCompact_preimage
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      refine (congrArg IsCompact (Set.ext fun z => ?_)).mp h1
      exact mem_closedBall_zero_iff
    · exact hχt.superset (hlt z hz)
  have hh : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h χ.source := by
    have h1 : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun y => (χ y).1) χ.source :=
      (𝓡∂ 2).contMDiff.comp_contMDiffOn hχs.1
    have h2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => (d * v 0, d * v 1) := by fun_prop
    exact (b.contDiff.contMDiff.comp_contMDiffOn h1).mul
      (hH.contMDiffOn.comp (h2.contMDiff.comp_contMDiffOn h1) fun y hy =>
        (hχg _ (χ.map_source hy)).1)
  refine ⟨χ.source.indicator h, fun y => ?_,
    fun y hy => indicator_of_notMem (fun h => hy (hχU h)) _,
    fun y hy => indicator_apply_eq_zero.2 fun hys => ?_, ?_⟩
  · by_cases hy : y ∈ χ.source
    · refine (hh.contMDiffAt (χ.open_source.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [χ.open_source.mem_nhds hy] with x hx
      exact indicator_of_mem hx _
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨z, hz, e⟩ => hy
        (e ▸ χ.map_target (hχt.superset (hlt z hz)))] with x hx
      refine indicator_apply_eq_zero.2 fun hxs => ?_
      show b _ * _ = 0
      rw [b.zero_of_le_dist, zero_mul]
      rw [dist_zero_right]
      by_contra! h1
      exact hx ⟨χ x, h1.le, χ.left_inv hxs⟩
  · have h1 : (χ y).1 0 = 0 := (Brouwer.isBoundaryPoint_halfSpace_iff χ hys).1 hy
    have h2 := (hχg _ (χ.map_source hys)).1.2
    show _ * H _ = 0
    rw [h1, mul_zero]
    rw [hH0 _ h2, mul_zero]
  · refine ⟨d / 4, by positivity, fun p hp hpe => ?_⟩
    set z := halfPoint (p.1 / d) (p.2 / d)
    have hz0 : z.1 0 = p.1 / d := max_eq_left (div_nonneg hp.1.1 hd.le)
    have hz1 : z.1 1 = p.2 / d := rfl
    have hz : ‖z.1‖ ≤ 1 / 2 := by
      have h1 : ∀ x : ℝ, ‖x‖ < d / 4 → ‖x / d‖ ^ 2 ≤ 1 / 16 := fun x hx => by
        have h2 : ‖x / d‖ ≤ 1 / 4 := by
          rw [norm_div, Real.norm_of_nonneg hd.le, div_le_iff₀ hd]
          linarith
        nlinarith [norm_nonneg (x / d)]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hz0, hz1]
      refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
      linarith [h1 _ ((norm_fst_le p).trans_lt hpe), h1 _ ((norm_snd_le p).trans_lt hpe)]
    have hzt : z ∈ χ.target := hχt.superset (hlt z (hz.trans (by norm_num)))
    have h1 : χ.symm z = g p := by
      rw [(hχg z hzt).2, hz0, hz1, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne']
    have h2 : χ (g p) = z := by rw [← h1, χ.right_inv hzt]
    rw [indicator_of_mem (h1 ▸ χ.map_target hzt)]
    show b (χ (g p)).1 * H (d * (χ (g p)).1 0, d * (χ (g p)).1 1) = H p
    rw [h2, hz0, hz1, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne',
      b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz), one_mul]

/-- **Heights over the ends of immersed rectangles**, which end at different points. -/
theorem exists_contMDiff_height [T2Space F] {X : Type*} [Fintype X] {f : X → ℝ × ℝ → F}
    (hf : ∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (f x) bandRect)
    (hi : ∀ x, Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (f x) bandRect (0, 0)))
    (hb : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, f x (0, t) ∈ (𝓡∂ 2).boundary F)
    (hinj : Injective fun x => f x (0, 0)) {H : X → ℝ × ℝ → ℝ}
    (hH : ∀ x, ContDiffOn ℝ ∞ (H x) bandRect)
    (hH0 : ∀ x, ∀ t ∈ Icc (-1 : ℝ) 1, H x (0, t) = 0) :
    ∃ h : F → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h ∧ (∀ y ∈ (𝓡∂ 2).boundary F, h y = 0) ∧
      ∃ ε > 0, ∀ x, ∀ p ∈ bandRect, ‖p‖ < ε → h (f x p) = H x p := by
  classical
  obtain ⟨U, hU, hUd⟩ := (Set.finite_range fun x => f x (0, 0)).t2_separation
  choose h hh hhU hhb ε hε hhH using fun x =>
    exists_contMDiff_height_of_rect (hf x) (hi x) (hb x) (hH x) (hH0 x) (hU (f x (0, 0))).2
      (hU (f x (0, 0))).1
  have hev : ∀ᶠ p in 𝓝[bandRect] (0 : ℝ × ℝ), ∀ x, ‖p‖ < ε x ∧ f x p ∈ U (f x (0, 0)) := by
    refine Filter.eventually_all.2 fun x => Filter.Eventually.and ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ × ℝ) (hε x))]
        with p hp
      exact mem_ball_zero_iff.1 hp
    · exact (hf x).continuousOn _ (show (0, 0) ∈ bandRect from ⟨by norm_num, by norm_num⟩)
        |>.eventually ((hU (f x (0, 0))).2.mem_nhds (hU (f x (0, 0))).1)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨fun y => ∑ x, h x y, ?_, fun y hy => Finset.sum_eq_zero fun x _ => hhb x y hy, ρ, hρ,
    fun x p hp hpρ => ?_⟩
  · exact contMDiff_finsetSum fun x _ => hh x
  · have hp' := hball ⟨mem_ball_zero_iff.2 hpρ, hp⟩
    refine (Finset.sum_eq_single x (fun y _ hyx => hhU y _ fun hy => ?_) fun h =>
      absurd (Finset.mem_univ x) h).trans (hhH x p hp (hp' x).1)
    exact disjoint_left.1 (hUd (mem_range_self x) (mem_range_self y) (hinj.ne hyx.symm))
      (hp' x).2 hy

end MixedLemmas.Skein
