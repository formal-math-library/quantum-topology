/-
Coordinates of a surface at the end of an embedded rectangle which continue those of the rectangle.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Skein.StripGraph.EndChart
import Canon.Skein.BoundaryTangle

/-!
# Coordinates at the end of a rectangle

At an inner point of an end of an embedded rectangle in a surface the parameters of the rectangle
extend, by Seeley's theorem, to coordinates of the surface in which the rectangle is the left half
plane.

## Main results

* `FurtherTheory.ColouredRelExists.exists_rectChart`: the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Skein

noncomputable section

namespace FurtherTheory.ColouredRelExists

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- **Coordinates at an end of a rectangle, continuing those of the rectangle.**  At an inner point
of its end an embedded rectangle is, in smooth coordinates, the left half plane, and on the left
the inverse of the coordinates is the rectangle. -/
theorem exists_rectChart {S : ℝ × ℝ → F} (hSs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ S bandRect)
    (hinjS : InjOn S bandRect) {y₀ : ℝ} (hy : y₀ ∈ Ioo (-1 : ℝ) 1)
    (hSd : Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) S bandRect (0, y₀))) :
    ∃ E : OpenPartialHomeomorph F ℂ, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E E.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E.symm E.target ∧ (0 : ℂ) ∈ E.target ∧
      E.symm 0 = S (0, y₀) ∧ ∀ z ∈ E.target,
        (E.symm z ∈ S '' (Ioo 0 1 ×ˢ Ioo (-1) 1) ↔ z.re < 0) ∧
        (0 < z.re → E.symm z ∉ S '' bandRect) ∧
        (z.re ≤ 0 → (-z.re, y₀ + z.im) ∈ bandRect ∧ E.symm z = S (-z.re, y₀ + z.im)) := by
  set rect : Set (ℝ × ℝ) := bandRect with hrect
  set p := S (0, y₀) with hpdef
  have h0 : ((0 : ℝ), y₀) ∈ rect := ⟨⟨le_rfl, zero_le_one⟩, Ioo_subset_Icc_self hy⟩
  have hSp : S (0, y₀) = p := rfl
  -- a chart and a square inside it
  let ι : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set c : OpenPartialHomeomorph F ℂ :=
    (chartAt (EuclideanSpace ℝ (Fin 2)) p).transHomeomorph ι.symm.toHomeomorph
  have hpc : p ∈ c.source := mem_chart_source _ p
  have hc : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ c c.source :=
    ι.symm.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_chart (x := p))
  have hc' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ c.symm c.target :=
    (contMDiffOn_chart_symm (x := p)).comp ι.contDiff.contMDiff.contMDiffOn fun z hz => hz
  obtain ⟨η, hη, hη1, hηy, hηc⟩ : ∃ η > 0, η ≤ 1 ∧ Icc (y₀ - η) (y₀ + η) ⊆ Ioo (-1 : ℝ) 1 ∧
      ∀ q ∈ Icc (0 : ℝ) η ×ˢ Icc (y₀ - η) (y₀ + η), S q ∈ c.source := by
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      ((hSs (0, y₀) h0).continuousWithinAt.preimage_mem_nhdsWithin
        (c.open_source.mem_nhds (hSp ▸ hpc)))
    set η := min (min (ρ / 2) 1) (min ((y₀ + 1) / 2) ((1 - y₀) / 2)) with hη
    have h1 : η ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have h3 : η ≤ (y₀ + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h4 : η ≤ (1 - y₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hy1 : ∀ y ∈ Icc (y₀ - η) (y₀ + η), y ∈ Ioo (-1 : ℝ) 1 := fun y hy' =>
      ⟨by linarith [hy'.1, hy.1], by linarith [hy'.2, hy.2]⟩
    refine ⟨η, lt_min (lt_min (half_pos hρ) one_pos) (lt_min (by linarith [hy.1])
      (by linarith [hy.2])), h2, hy1, fun q hq => hsub ⟨?_, ⟨hq.1.1, hq.1.2.trans h2⟩,
        Ioo_subset_Icc_self (hy1 _ hq.2)⟩⟩
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt]
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1],
      by linarith [hq.2.2]⟩
  -- the parameters read in the chart, extended to the plane
  set A : ℝ × ℝ → ℝ × ℝ := fun q => (η * q.1, y₀ + η * q.2)
  have hA : MapsTo A rect (Icc (0 : ℝ) η ×ˢ Icc (y₀ - η) (y₀ + η)) := fun q hq =>
    ⟨⟨mul_nonneg hη.le hq.1.1, mul_le_of_le_one_right hη.le hq.1.2⟩,
      by nlinarith [hq.2.1], by nlinarith [hq.2.2]⟩
  have hAr : MapsTo A rect rect := fun q hq =>
    ⟨⟨(hA hq).1.1, (hA hq).1.2.trans hη1⟩, Ioo_subset_Icc_self (hηy (hA hq).2)⟩
  have hAs : ContDiff ℝ ∞ A := by fun_prop
  have hSA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (S ∘ A) rect :=
    hSs.comp hAs.contMDiff.contMDiffOn hAr
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn
    (fun q => c (S (A q))) (contMDiffOn_iff_contDiffOn.1
      (hc.comp hSA fun q hq => hηc _ (hA hq)))
  -- its differential at the end is injective
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ rect := ⟨⟨le_rfl, zero_le_one⟩, by norm_num⟩
  have hA0 : A (0, 0) = (0, y₀) := by simp [A]
  have hg0 : g (0, 0) = c p := by rw [hgf _ h00, hA0, hSp]
  have hAd : HasFDerivAt A ((η • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (η • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 0) :=
    (hasFDerivAt_fst.const_mul η).prodMk ((hasFDerivAt_snd.const_mul η).const_add y₀)
  have hinjD : Function.Injective (fderiv ℝ g (0, 0)) := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) rect (0, 0) :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) _ h00)
    have hsym : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) c.symm (g (0, 0)) :=
      (hc'.contMDiffAt (c.open_target.mem_nhds (hg0 ▸ c.map_source hpc))).mdifferentiableAt
        (by simp)
    have h1 := (hsym.hasMFDerivAt.comp ((0 : ℝ), (0 : ℝ))
      (hg.differentiable (by simp) (0, 0)).hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt (s := rect)
    have h1' := h1.congr_of_eventuallyEq (f₁ := S ∘ A)
      (eventually_nhdsWithin_of_forall fun q hq => by
        show S (A q) = c.symm (g q)
        rw [hgf q hq, c.left_inv (hηc _ (hA hq))])
      (by show S (A (0, 0)) = c.symm (g (0, 0)); rw [hg0, c.left_inv hpc, hA0, hSp])
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (S ∘ A) rect (0, 0) _ :=
      ((hSs _ (hAr h00)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp
        ((0 : ℝ), (0 : ℝ)) hAd.hasMFDerivAt.hasMFDerivWithinAt hAr
    have h3 := hu.eq h1' h2
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    let D₀ : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) S rect (A (0, 0))
    let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c.symm (g (0, 0))
    have h9 : B (fderiv ℝ g (0, 0) v) = D₀ (η * v.1, η * v.2) := DFunLike.congr_fun h3 v
    rw [hv, map_zero, ← map_zero D₀] at h9
    have hD₀ : Function.Injective D₀ := by
      simp only [D₀]
      rw [hA0]
      exact hSd
    obtain ⟨e1, e2⟩ := Prod.mk.inj (hD₀ h9.symm)
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_left hη.ne') ((mul_eq_zero.1 e2).resolve_left hη.ne')
  -- the map to invert
  set Ψ : ℂ → ℂ := fun z => g (-z.re / η, z.im / η)
  have hΨ : ContDiff ℝ ∞ Ψ := hg.comp
    ((Complex.reCLM.contDiff.neg.div_const η).prodMk (Complex.imCLM.contDiff.div_const η))
  let K₀ : ℂ →L[ℝ] ℝ × ℝ := ((-η⁻¹) • Complex.reCLM).prod (η⁻¹ • Complex.imCLM)
  have hΨd : HasFDerivAt Ψ ((fderiv ℝ g (0, 0)).comp K₀) 0 := by
    have h1 : Ψ = g ∘ K₀ := funext fun z => by simp [Ψ, K₀, div_eq_inv_mul]
    rw [h1]
    refine HasFDerivAt.comp 0 ?_ K₀.hasFDerivAt
    rw [map_zero]
    exact (hg.differentiable (by simp) _).hasFDerivAt
  have hinjL : Function.Injective ((fderiv ℝ g (0, 0)).comp K₀) := by
    refine hinjD.comp fun z w hzw => ?_
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hzw
    simp [K₀, hη.ne'] at e1 e2
    exact Complex.ext e1 e2
  let L : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofInjectiveEndo ((fderiv ℝ g (0, 0)).comp K₀ : ℂ →ₗ[ℝ] ℂ)
      hinjL).toContinuousLinearEquiv
  have hL : HasFDerivAt Ψ (L : ℂ →L[ℝ] ℂ) 0 :=
    hΨd.congr_fderiv (ContinuousLinearMap.ext fun z => rfl)
  obtain ⟨H, h0H, -, hHΨ, hHs⟩ :=
    exists_smooth_localInverse isOpen_univ hΨ.contDiffOn (mem_univ _) hL
  set E₀ := c.trans H.symm
  have hsym : ∀ z, E₀.symm z = c.symm (Ψ z) := fun z => congrArg c.symm (hHΨ z)
  have htgt : ∀ z, z ∈ E₀.target ↔ z ∈ H.source ∧ Ψ z ∈ c.target := fun z => by
    simp [E₀, hHΨ]
  have hE0 : (0 : ℂ) ∈ E₀.target ∧ E₀.symm 0 = p := by
    have h : Ψ 0 = c p := by simp [Ψ, hg0]
    exact ⟨(htgt 0).2 ⟨h0H, h ▸ c.map_source hpc⟩, by rw [hsym, h, c.left_inv hpc]⟩
  have hform : ∀ z : ℂ, z.re ≤ 0 → -η ≤ z.re → |z.im| ≤ η →
      (-z.re, y₀ + z.im) ∈ rect ∧ E₀.symm z = S (-z.re, y₀ + z.im) := by
    intro z h1 h2 h3
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    have hq : (-z.re / η, z.im / η) ∈ rect :=
      ⟨⟨div_nonneg (by linarith) hη.le, by rw [div_le_one hη]; linarith⟩,
        by rw [le_div_iff₀ hη]; linarith, by rw [div_le_one hη]; linarith⟩
    have hAq : A (-z.re / η, z.im / η) = (-z.re, y₀ + z.im) := by
      simp only [A]
      rw [mul_div_cancel₀ _ hη.ne', mul_div_cancel₀ _ hη.ne']
    refine ⟨hAq ▸ hAr hq, ?_⟩
    rw [hsym, show Ψ z = c (S (A (-z.re / η, z.im / η))) from hgf _ hq, hAq,
      c.left_inv (hAq ▸ hηc _ (hA hq))]
  -- near the point the strip is read on the left only
  obtain ⟨r₀, hr₀, hr₀t⟩ := Metric.mem_nhds_iff.1 (inter_mem (E₀.open_target.mem_nhds hE0.1)
    (ball_mem_nhds (0 : ℂ) hη))
  set Ω : Set (ℝ × ℝ) := ball (0 : ℝ) (r₀ / 2) ×ˢ ball y₀ (r₀ / 2)
  set R : Set (ℝ × ℝ) := rect ∩ Ωᶜ
  have hRc : IsCompact (S '' R) :=
    (((isCompact_Icc.prod isCompact_Icc).inter_right
      (isOpen_ball.prod isOpen_ball).isClosed_compl)).image_of_continuousOn
        (hSs.continuousOn.mono inter_subset_left)
  have hpR : E₀.symm 0 ∉ S '' R := by
    rw [hE0.2]
    rintro ⟨q, hq, hqp⟩
    exact hq.2 (hinjS hq.1 h0 (hqp.trans hSp.symm) ▸
      ⟨mem_ball_self (half_pos hr₀), mem_ball_self (half_pos hr₀)⟩)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (ball_mem_nhds (0 : ℂ) hr₀)
    ((E₀.continuousAt_symm hE0.1).preimage_mem_nhds (hRc.isClosed.isOpen_compl.mem_nhds hpR)))
  set E := (E₀.symm.restrOpen (ball (0 : ℂ) r) isOpen_ball).symm
  have hEt : ∀ z, z ∈ E.target ↔ z ∈ E₀.target ∧ z ∈ ball (0 : ℂ) r := fun z => Iff.rfl
  have hE₀ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ E₀ E₀.source :=
    (contMDiffOn_iff_contDiffOn.2 hHs).comp (hc.mono fun x hx => hx.1) fun x hx => hx.2
  have hE₀' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E₀.symm E₀.target :=
    (hc'.comp hΨ.contMDiff.contMDiffOn fun z hz => ((htgt z).1 hz).2).congr fun z _ => hsym z
  refine ⟨E, hE₀.mono fun x hx => hx.1, hE₀'.mono fun z hz => hz.1,
    (hEt 0).2 ⟨hE0.1, mem_ball_self hr⟩, hE0.2, fun z hz => ?_⟩
  obtain ⟨hzr, hzW⟩ := hrsub ((hEt z).1 hz).2
  have hzη : z.re ∈ Icc (-η) η ∧ |z.im| ≤ η := by
    have h1 := mem_ball_zero_iff.1 (hr₀t hzr).2
    exact ⟨abs_le.1 ((Complex.abs_re_le_norm z).trans h1.le),
      (Complex.abs_im_le_norm z).trans h1.le⟩
  have hright : 0 < z.re → E₀.symm z ∉ S '' rect := by
    intro hre ⟨q, hq, hqz⟩
    have hqΩ : q ∈ Ω := by
      by_contra hn
      exact hzW ⟨_, ⟨hq, hn⟩, hqz⟩
    obtain ⟨h1, h2⟩ := hqΩ
    rw [mem_ball, Real.dist_eq] at h1 h2
    rw [sub_zero] at h1
    set w : ℂ := ⟨-q.1, q.2 - y₀⟩
    have hwb : w ∈ ball (0 : ℂ) r₀ := mem_ball_zero_iff.2
      ((Complex.norm_le_abs_re_add_abs_im w).trans_lt (by simp only [w, abs_neg]; linarith))
    have hwη := mem_ball_zero_iff.1 (hr₀t hwb).2
    have hwz := hform w (neg_nonpos.2 hq.1.1)
      (abs_le.1 ((Complex.abs_re_le_norm w).trans hwη.le)).1
      ((Complex.abs_im_le_norm w).trans hwη.le)
    have hw : E₀.symm w = E₀.symm z := by
      rw [hwz.2, show ((-w.re, y₀ + w.im) : ℝ × ℝ) = q by simp [w], hqz]
    have := congrArg Complex.re (E₀.symm.injOn (hr₀t hwb).1 (hr₀t hzr).1 hw)
    simp only [w] at this
    linarith [hq.1.1]
  have hleft : z.re ≤ 0 → (-z.re, y₀ + z.im) ∈ rect ∧ E₀.symm z = S (-z.re, y₀ + z.im) :=
    fun h => hform z h hzη.1.1 hzη.2
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ rect :=
    Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  refine ⟨⟨fun hK => ?_, fun hre => ?_⟩, hright, hleft⟩
  · by_contra hre
    rcases (not_lt.1 hre).lt_or_eq with h | h
    · exact hright h (image_mono hsub hK)
    · obtain ⟨hm, hz0⟩ := hleft h.ge
      obtain ⟨q, hq, hqz⟩ := hK
      have h2 := hq.1.1
      rw [hinjS (hsub hq) hm (hqz.trans hz0), ← h] at h2
      simp at h2
  · obtain ⟨hm, hz0⟩ := hleft hre.le
    refine ⟨_, ⟨⟨by linarith, ?_⟩, ?_⟩, hz0.symm⟩
    · exact lt_of_lt_of_le (by
        linarith [(abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt
          (mem_ball_zero_iff.1 (hr₀t hzr).2))).1]) hη1
    · obtain ⟨h4, h5⟩ := abs_le.1 hzη.2
      exact hηy ⟨by linarith, by linarith⟩

end FurtherTheory.ColouredRelExists
