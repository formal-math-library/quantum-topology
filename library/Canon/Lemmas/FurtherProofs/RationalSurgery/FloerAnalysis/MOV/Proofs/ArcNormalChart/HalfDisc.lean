/-
The arc of a knot cut off by a half disc, parametrised to run down the collar at its ends.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.HalfDiscShadow
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmoothShadow
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StraightEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.Analysis.EndInverse

/-!
# Arcs with a half disc

A closed side `A` with a bicollar `u` holds an embedded disc which meets the surface in the upper
half of its rim and a knot in the lower half, and the knot is straight where it meets the surface.
The lower half is the image of a smooth regular curve on `[-1, 1]` which runs down the lines of
the collar with unit speed at its two ends.  The vertical segments of the disc, followed by the
smooth shadow of its upper half, join it in the side, off itself, to the shadow of a parametrised
plane.

## Main results

* `FloerAnalysis.MOV.exists_straightHeight`: the height of a knot at a straight crossing.
* `FloerAnalysis.MOV.exists_arcParam`: a smooth parameter on an arc with straight ends.
* `FloerAnalysis.MOV.exists_arcCurve`: a smooth regular curve on such an arc, either way round.
* `FloerAnalysis.MOV.exists_arcHalfDisc`: the curve, its shadow and the half disc between them.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open Canon

variable {M : ClosedOrientedManifold 3} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {A : Set M.carrier} {u : S × ℝ → M.carrier}
  {L : Knot.Link (𝓡 3) M.carrier 1}

/-- At a straight crossing the knot is the line of the collar at a smooth height with nonzero
speed. -/
theorem exists_straightHeight [IsManifold (𝓡 2) ∞ S] (hu : Bridge.IsSideBicollar A u) {θ : ℝ}
    {p : S} (h0 : L 0 θ = u (p, 0)) (hs : IsStraightAt u (range (L 0)) p) :
    ∃ (h : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ deriv h 0 ≠ 0 ∧
      ∀ v, |v| < δ → L 0 (θ + v) = u (p, h v) := by
  have : Nonempty (S × ℝ) := ⟨(p, 0)⟩
  set I := invFun u
  have hIu : ∀ z, I (u z) = z := leftInverse_invFun hu.injective
  obtain ⟨W, hW, η, hη, heq⟩ := hs
  have hbox : u '' (W ×ˢ Ioo (-η) η) ∈ 𝓝 (L 0 θ) := h0 ▸
    hu.isOpenEmbedding.isOpenMap.image_mem_nhds
      (prod_mem_nhds hW (Ioo_mem_nhds (by linarith) hη))
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun v => L 0 (θ + v) :=
    (L.contMDiff 0).comp (contDiff_const.add contDiff_id).contMDiff
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (hc.continuous.continuousAt.preimage_mem_nhds
      (show u '' (W ×ˢ Ioo (-η) η) ∈ 𝓝 (L 0 (θ + 0)) by rwa [add_zero]))
  set f : ℝ → ℝ := fun v => (I (L 0 (θ + v))).2
  have hline : ∀ v ∈ ball (0 : ℝ) δ, L 0 (θ + v) = u (p, f v) := fun v hv => by
    obtain ⟨⟨q, t⟩, ⟨rfl, -⟩, hqt⟩ := heq.le ⟨mem_range_self _, hball hv⟩
    simp only [f, ← hqt, hIu]
  have hfs : ∀ v ∈ ball (0 : ℝ) δ, ContDiffAt ℝ ∞ f v := fun v hv => by
    obtain ⟨z, -, hz⟩ := hball hv
    change u z = L 0 (θ + v) at hz
    have hI : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ I (L 0 (θ + v)) := by
      rw [← hz]
      refine (hu.isLocalDiffeomorph z).localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hu.isLocalDiffeomorph z).localInverse_eventuallyEq_right] with x hx
      replace hx : u ((hu.isLocalDiffeomorph z).localInverse x) = x := hx
      exact (congrArg I hx.symm).trans (hIu _)
    exact (ContMDiffAt.comp v (g := fun x => (I x).2) (f := fun v => L 0 (θ + v))
      (contMDiffAt_snd.comp _ hI) hc.contMDiffAt).contDiffAt
  have hf0 : f 0 = 0 := by simp [f, h0, hIu]
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  set h : ℝ → ℝ := fun v => χ v * f v
  have hhf : ∀ v, |v| ≤ δ / 4 → h v = f v := fun v hv => by
    simp only [h, χ.one_of_mem_closedBall (by simpa using hv), one_mul]
  have hh : ContDiff ℝ ∞ h := contDiff_iff_contDiffAt.2 fun v => by
    by_cases hv : v ∈ ball (0 : ℝ) δ
    · exact χ.contDiff.contDiffAt.mul (hfs v hv)
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_closedBall (x := (0 : ℝ)) (ε := δ / 2)).isOpen_compl.mem_nhds
        (fun hv' => hv (closedBall_subset_ball (by linarith) hv'))] with w hw
      simp only [h, χ.zero_of_le_dist (show χ.rOut ≤ dist w 0 from
        (not_le.1 fun hle => hw hle).le), zero_mul]
  have hlin : ∀ v, |v| < δ / 4 → L 0 (θ + v) = u (p, h v) := fun v hv => by
    rw [hhf v hv.le]
    exact hline v (by rw [mem_ball, Real.dist_eq, sub_zero]; linarith)
  refine ⟨h, δ / 4, by positivity, hh, by simp [h, hf0], fun hd => ?_, hlin⟩
  set line : ℝ → M.carrier := fun r => u (p, r)
  have hline' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ line :=
    hu.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hev : L 0 =ᶠ[𝓝 θ] line ∘ fun s => h (s - θ) := by
    filter_upwards [ball_mem_nhds θ (show (0 : ℝ) < δ / 4 by linarith)] with s hs
    rw [comp_apply, ← add_sub_cancel θ s]
    simp only [line, add_sub_cancel_left]
    exact hlin _ (by simpa [Real.dist_eq] using hs)
  have hk : HasDerivAt (fun s => h (s - θ)) 0 θ := by
    have h1 : HasDerivAt h (deriv h 0) (θ - θ) := by
      rw [sub_self]
      exact (hh.differentiable (by simp) 0).hasDerivAt
    rw [hd] at h1
    simpa [Function.comp_def] using h1.comp θ (h := fun s => s - θ) ((hasDerivAt_id θ).sub_const θ)
  refine L.mfderiv_ne_zero 0 θ ?_
  rw [hev.mfderiv_eq, mfderiv_comp θ (hline'.mdifferentiableAt (by simp))
    hk.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hk.hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_zero]
  exact ContinuousLinearMap.comp_zero _

/-- An arc of the knot in the side with straight ends is the image of a smooth increasing
parameter on `[-1, 1]` which runs down the collar with unit speed at the ends. -/
theorem exists_arcParam [IsManifold (𝓡 2) ∞ S] (hu : Bridge.IsSideBicollar A u) {θ θ' : ℝ}
    (hlt : θ < θ') {p p' : S} (hp : L 0 θ = u (p, 0)) (hp' : L 0 θ' = u (p', 0))
    (hs : IsStraightAt u (range (L 0)) p) (hs' : IsStraightAt u (range (L 0)) p')
    (hA : ∀ s ∈ Icc θ θ', L 0 s ∈ A) :
    ∃ (φ : ℝ → ℝ) (η : ℝ), 0 < η ∧ ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ φ (-1) = θ ∧
      φ 1 = θ' ∧ ∀ t ∈ Ico (0 : ℝ) η,
        L 0 (φ (-1 + t)) = u (p, -t) ∧ L 0 (φ (1 - t)) = u (p', -t) := by
  obtain ⟨h, δ, hδ, hh, hh0, hhd, hhl⟩ := exists_straightHeight hu hp hs
  obtain ⟨k, δ', hδ', hk, hk0, hkd, hkl⟩ := exists_straightHeight hu hp' hs'
  set Δ := θ' - θ with hΔ
  have hΔ0 : 0 < Δ := by linarith
  set e : ℝ := min (min δ δ') Δ / (2 * Δ) with he
  have he0 : 0 < e := by positivity
  have heδ : ∀ σ ∈ Icc 0 e, |Δ * σ| < δ ∧ |Δ * σ| < δ' ∧ Δ * σ ≤ Δ := fun σ hσ => by
    have h1 : Δ * σ ≤ min (min δ δ') Δ / 2 := by
      calc Δ * σ ≤ Δ * e := mul_le_mul_of_nonneg_left hσ.2 hΔ0.le
        _ = _ := by rw [he]; field_simp
    rw [abs_of_nonneg (mul_nonneg hΔ0.le hσ.1)]
    have h2 := min_le_left (min δ δ') Δ
    have h3 := min_le_right (min δ δ') Δ
    refine ⟨?_, ?_, ?_⟩ <;> linarith [min_le_left δ δ', min_le_right δ δ']
  set ρ₀ : ℝ → ℝ := fun σ => -h (Δ * σ) / 2 with hρ₀
  set ρ₁ : ℝ → ℝ := fun σ => -k (-(Δ * σ)) / 2 with hρ₁
  have hder : ∀ (g : ℝ → ℝ) (c : ℝ), ContDiff ℝ ∞ g →
      HasDerivAt (fun σ => -g (c * σ) / 2) (-(deriv g 0 * c) / 2) 0 := fun g c hg => by
    have h1 : HasDerivAt g (deriv g 0) (c * 0) := by
      rw [mul_zero]; exact (hg.differentiable (by simp) 0).hasDerivAt
    have h2 : HasDerivAt (fun σ : ℝ => c * σ) c 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul c
    exact ((h1.comp 0 h2).neg).div_const 2
  obtain ⟨Θ, ε, hε, hΘ, hΘd, hΘ0, hΘ1, hΘinv⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_rightInverse_ends he0
      (ρ₀ := ρ₀) (ρ₁ := ρ₁) ((hh.comp (contDiff_const.mul contDiff_id)).neg.div_const 2)
      ((hk.comp (contDiff_const.mul contDiff_id).neg).neg.div_const 2) (by simp [hρ₀, hh0])
      (by simp [hρ₁, hk0])
      (fun σ hσ => by
        have h1 := hA (θ + Δ * σ) ⟨by linarith [mul_nonneg hΔ0.le hσ.1],
          by linarith [(heδ σ hσ).2.2]⟩
        rw [hhl _ (heδ σ hσ).1, hu.mem_iff] at h1
        simp only [hρ₀]; linarith)
      (fun σ hσ => by
        have h1 := hA (θ' + -(Δ * σ)) ⟨by linarith [(heδ σ hσ).2.2],
          by linarith [mul_nonneg hΔ0.le hσ.1]⟩
        rw [hkl _ (by rw [abs_neg]; exact (heδ σ hσ).2.1), hu.mem_iff] at h1
        simp only [hρ₁]; linarith)
      (by
        rw [(hder h Δ hh).deriv]
        simp [hhd, hΔ0.ne'])
      (by
        have := (hder k (-Δ) hk).deriv
        simp only [neg_mul] at this
        rw [hρ₁, this]
        simp [hkd, hΔ0.ne'])
  set φ : ℝ → ℝ := fun t => θ + Δ * Θ ((t + 1) / 2) with hφ
  have hφd : ∀ t, HasDerivAt φ (Δ * (deriv Θ ((t + 1) / 2) * (1 / 2))) t := fun t => by
    have h2 : HasDerivAt (fun s : ℝ => (s + 1) / 2) (1 / 2) t :=
      ((hasDerivAt_id t).add_const 1).div_const 2
    exact ((((hΘ.differentiable (by simp) _).hasDerivAt).comp t h2).const_mul Δ).const_add θ
  refine ⟨φ, 2 * ε, by positivity,
    contDiff_const.add
      (contDiff_const.mul (hΘ.comp ((contDiff_id.add contDiff_const).div_const 2))),
    fun t => ?_, by simp [hφ, hΘ0], ?_, fun t ht => ?_⟩
  · rw [(hφd t).deriv]
    exact mul_pos hΔ0 (mul_pos (hΘd _) (by norm_num))
  · rw [hφ]
    norm_num [hΘ1, hΔ]
  · obtain ⟨h1, h2, h3, h4⟩ := hΘinv (t / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    constructor
    · rw [show φ (-1 + t) = θ + Δ * Θ (t / 2) by simp only [hφ]; congr 3; ring,
        hhl _ (heδ _ h1).1]
      simp only [hρ₀] at h2
      congr 2; linarith
    · rw [show φ (1 - t) = θ' + -(Δ * (1 - Θ (1 - t / 2))) by
        simp only [hφ, hΔ]; rw [show (1 - t + 1) / 2 = 1 - t / 2 by ring]; ring,
        hkl _ (by rw [abs_neg]; exact (heδ _ h3).2.1)]
      simp only [hρ₁] at h4
      congr 2; linarith

/-- An arc of the knot in the side, between two straight crossings less than a period apart in
either order, is the image of a smooth regular curve on `[-1, 1]` from the first to the second,
which runs down the collar with unit speed at its ends and has its interior in the interior of
the side. -/
theorem exists_arcCurve [IsManifold (𝓡 2) ∞ S] (hu : Bridge.IsSideBicollar A u) {θ θ' : ℝ}
    (hne : θ ≠ θ') (hper : |θ' - θ| < 2 * Real.pi) {p p' : S} (hp : L 0 θ = u (p, 0))
    (hp' : L 0 θ' = u (p', 0)) (hs : IsStraightAt u (range (L 0)) p)
    (hs' : IsStraightAt u (range (L 0)) p')
    (hI : ∀ s ∈ Ioo (min θ θ') (max θ θ'), L 0 s ∈ interior A) :
    ∃ (ψ : ℝ → ℝ) (η : ℝ), 0 < η ∧ Continuous ψ ∧ ψ (-1) = θ ∧ ψ 1 = θ' ∧
      ψ '' Icc (-1) 1 = uIcc θ θ' ∧ MapsTo ψ (Ioo (-1) 1) (Ioo (min θ θ') (max θ θ')) ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t => L 0 (ψ t)) ∧
      InjOn (fun t => L 0 (ψ t)) (Icc (-1) 1) ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => L 0 (ψ t)) t ≠ 0) ∧
      (∀ t ∈ Ico (0 : ℝ) η,
        L 0 (ψ (-1 + t)) = u (p, -t) ∧ L 0 (ψ (1 - t)) = u (p', -t)) ∧
      MapsTo (fun t => L 0 (ψ t)) (Ioo (-1) 1) (interior A) := by
  have hA : ∀ s ∈ uIcc θ θ', L 0 s ∈ A := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      rcases min_choice θ θ' with e | e <;> rw [e] <;> simp [hp, hp', hu.mem_iff]
    rcases hs.2.eq_or_lt with h' | h'
    · rw [h']
      rcases max_choice θ θ' with e | e <;> rw [e] <;> simp [hp, hp', hu.mem_iff]
    exact interior_subset (hI s ⟨h, h'⟩)
  -- the parameter, turned round when the second angle is the smaller one
  obtain ⟨ψ, η, hη, hψ, hψd, hψ0, hψ1, hψe⟩ : ∃ (ψ : ℝ → ℝ) (η : ℝ), 0 < η ∧ ContDiff ℝ ∞ ψ ∧
      (∀ t, deriv ψ t ≠ 0) ∧ ψ (-1) = θ ∧ ψ 1 = θ' ∧ ∀ t ∈ Ico (0 : ℝ) η,
        L 0 (ψ (-1 + t)) = u (p, -t) ∧ L 0 (ψ (1 - t)) = u (p', -t) := by
    rcases hne.lt_or_gt with h | h
    · obtain ⟨φ, η, hη, hφ, hφd, hφ0, hφ1, hφe⟩ := exists_arcParam hu h hp hp' hs hs'
        fun s hs => hA s (Icc_subset_uIcc hs)
      exact ⟨φ, η, hη, hφ, fun t => (hφd t).ne', hφ0, hφ1, hφe⟩
    · obtain ⟨φ, η, hη, hφ, hφd, hφ0, hφ1, hφe⟩ := exists_arcParam hu h hp' hp hs' hs
        fun s hs => hA s (Icc_subset_uIcc' hs)
      refine ⟨fun t => φ (-t), η, hη, hφ.comp contDiff_neg, fun t => ?_, by simpa using hφ1,
        hφ0, fun t ht => ⟨?_, ?_⟩⟩
      · rw [deriv_comp_neg]
        exact neg_ne_zero.2 (hφd _).ne'
      · show L 0 (φ (-(-1 + t))) = _
        rw [neg_add, neg_neg, ← sub_eq_add_neg]
        exact (hφe t ht).2
      · show L 0 (φ (-(1 - t))) = _
        rw [neg_sub, sub_eq_neg_add]
        exact (hφe t ht).1
  have hψinj : InjOn ψ (Icc (-1) 1) := by
    intro a ha b hb hab
    by_contra hne'
    wlog hle : a < b generalizing a b
    · exact this hb ha hab.symm (Ne.symm hne')
        (lt_of_le_of_ne (not_lt.1 hle) (Ne.symm hne'))
    obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero hle hψ.continuous.continuousOn hab
    exact hψd c hc
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 (by norm_num)
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
  have hsub : uIcc θ θ' ⊆ ψ '' Icc (-1) 1 := by
    rw [← hψ0, ← hψ1, ← uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    exact intermediate_value_uIcc hψ.continuous.continuousOn
  have hmaps : MapsTo ψ (Icc (-1) 1) (uIcc θ θ') := fun t ht => by
    rcases hne.lt_or_gt with h | h
    · have hm := hψ.continuous.continuousOn.strictMonoOn_of_injOn_Icc (by norm_num)
        (by rw [hψ0, hψ1]; exact h.le) hψinj
      exact Icc_subset_uIcc
        ⟨hψ0.ge.trans (hm.monotoneOn hm1 ht ht.1), (hm.monotoneOn ht hp1 ht.2).trans hψ1.le⟩
    · have hm := hψ.continuous.continuousOn.strictAntiOn_of_injOn_Icc (by norm_num)
        (by rw [hψ0, hψ1]; exact h.le) hψinj
      exact Icc_subset_uIcc'
        ⟨hψ1.ge.trans (hm.antitoneOn ht hp1 ht.2), (hm.antitoneOn hm1 ht ht.1).trans hψ0.le⟩
  have him : ψ '' Icc (-1) 1 = uIcc θ θ' := (image_subset_iff.2 hmaps).antisymm hsub
  have hio : MapsTo ψ (Ioo (-1) 1) (Ioo (min θ θ') (max θ θ')) := fun t ht => by
    have ht' := Ioo_subset_Icc_self ht
    have h0 : ψ t ≠ θ := fun h => ht.1.ne' (hψinj ht' hm1 (h.trans hψ0.symm))
    have h1 : ψ t ≠ θ' := fun h => ht.2.ne (hψinj ht' hp1 (h.trans hψ1.symm))
    obtain ⟨a, b⟩ := hmaps ht'
    refine ⟨lt_of_le_of_ne a ?_, lt_of_le_of_ne b ?_⟩
    · rcases min_choice θ θ' with e | e <;> rw [e]
      exacts [h0.symm, h1.symm]
    · rcases max_choice θ θ' with e | e <;> rw [e]
      exacts [h0, h1]
  refine ⟨ψ, η, hη, hψ.continuous, hψ0, hψ1, him, hio, (L.contMDiff 0).comp hψ.contMDiff,
    fun a ha b hb h => hψinj ha hb ?_, fun t h => ?_, hψe, fun t ht => hI _ (hio ht)⟩
  · obtain ⟨-, j, hj⟩ := L.injective h
    have h1 : |ψ a - ψ b| < 2 * Real.pi :=
      lt_of_le_of_lt (abs_sub_le_of_uIcc_subset_uIcc
        (uIcc_subset_uIcc (hmaps hb) (hmaps ha))) hper
    rw [hj, abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos,
      ← Int.cast_abs] at h1
    have : j = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [this, Int.cast_zero, zero_mul, sub_eq_zero] at hj
    exact hj
  · refine L.mfderiv_ne_zero 0 (ψ t) (ContinuousLinearMap.ext_ring ?_)
    rw [show (fun t => L 0 (ψ t)) = L 0 ∘ ψ from rfl,
      mfderiv_comp t ((L.contMDiff 0).mdifferentiableAt (by simp))
        (hψ.differentiable (by simp) t).mdifferentiableAt, mfderiv_eq_fderiv] at h
    have h1 := DFunLike.congr_fun h (1 : ℝ)
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L 0) (ψ t) (fderiv ℝ ψ t 1) = 0 at h1
    rw [fderiv_apply_one_eq_deriv] at h1
    set D' : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L 0) (ψ t)
    change D' (deriv ψ t) = 0 at h1
    rw [← mul_one (deriv ψ t), ← smul_eq_mul, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left (hψd t)

/-- The curve on the lower half of the rim of an embedded disc between the surface and the knot,
a smooth shadow of it, and a half disc between them in the side and a given open set. -/
theorem exists_arcHalfDisc [IsManifold (𝓡 2) ∞ S] [T2Space S] (hu : Bridge.IsSideBicollar A u)
    {D : closedBall (0 : ℂ) 1 → M.carrier} (hD : IsEmbedding D) (hDA : range D ⊆ A)
    (hDs : ∀ x, D x ∈ frontier A ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im)
    (hDK : ∀ x, D x ∈ range (L 0) ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0)
    (hst : ∀ p, u (p, 0) ∈ range (L 0) → IsStraightAt u (range (L 0)) p) {U : Set M.carrier}
    (hU : IsOpen U) (hDU : range D ⊆ U) :
    ∃ (σ : EuclideanSpace ℝ (Fin 2) → S) (η : ℝ) (α : ℝ → M.carrier) (G : ℝ × ℝ → M.carrier),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ ∧ Injective σ ∧ 0 < η ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ α ∧ InjOn α (Icc (-1) 1) ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) α t ≠ 0) ∧
      (∀ t ∈ Ico (0 : ℝ) η,
        α (-1 + t) = u (σ !₂[-1, 0], -t) ∧ α (1 - t) = u (σ !₂[1, 0], -t)) ∧
      MapsTo α (Ioo (-1) 1) (interior A) ∧
      ContinuousOn G (Icc (-1) 1 ×ˢ Icc 0 1) ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, G (s, 0) = α s ∧ G (s, 1) = u (σ !₂[s, 0], 0)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, G (-1, t) = α (-1) ∧ G (1, t) = α 1) ∧
      MapsTo G (Icc (-1) 1 ×ˢ Icc 0 1) (U ∩ A) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, G (s, t) ∉ α '' Icc (-1) 1) ∧
      α '' Icc (-1) 1 = D '' {x | ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0} ∧
      ∀ x : closedBall (0 : ℂ) 1, ((x : ℂ) = -1 → u (σ !₂[-1, 0], 0) = D x) ∧
        ((x : ℂ) = 1 → u (σ !₂[1, 0], 0) = D x) := by
  classical
  have hι : IsEmbedding fun p : S => u (p, (0 : ℝ)) :=
    hu.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hK : IsEmbedding (L.toCircle 0) := (L.isSmoothEmbedding_toCircle 0).isEmbedding
  have hrange : range (L.toCircle 0) = range (L 0) := L.range_toCircle 0
  obtain ⟨θ, θ', hlt, hends, ⟨hθB, hθ'B⟩, hθD, hθI, -⟩ :=
    BP.exists_hasShadow_of_halfDisc hK hι (A := range D) (B := frontier A) (avoid := ∅)
      (fun y hy => by rw [hu.frontier_eq] at hy; exact hy.2) hD subset_rfl (by simp) hDs
      (fun x => by rw [hrange]; exact hDK x)
  simp only [Knot.Link.toCircle_exp, hrange] at hends hθB hθ'B hθD hθI
  set one : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩ with hone
  set neg : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩ with hneg
  have hne : D neg ≠ D one := fun h => by
    have h1 := congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ).re) (hD.injective h)
    norm_num [hone, hneg] at h1
  have hcn := hends neg ((hDK neg).2 (by simp [hneg])) ((hDs neg).2 (by simp [hneg]))
  have hco := hends one ((hDK one).2 (by simp [hone])) ((hDs one).2 (by simp [hone]))
  -- the angles of the two corners
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, L 0 a = D neg ∧ L 0 b = D one ∧
      (a = θ ∧ b = θ' ∨ a = θ' ∧ b = θ) := by
    rcases hcn with hcn | hcn <;> rcases hco with hco | hco
    · exact absurd (hcn.trans hco.symm) hne
    · exact ⟨θ, θ', hcn.symm, hco.symm, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨θ', θ, hcn.symm, hco.symm, .inr ⟨rfl, rfl⟩⟩
    · exact absurd (hcn.trans hco.symm) hne
  have hIoo : Ioo (min a b) (max a b) = Ioo θ θ' ∧ uIcc a b = Icc θ θ' := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hlt.le, uIcc_of_le, uIcc_of_ge]
  have hper : |b - a| < 2 * Real.pi := by
    have h2 : θ' < θ + 2 * Real.pi := by
      by_contra! hge
      rcases hge.lt_or_eq with h | h
      · exact hθI (θ + 2 * Real.pi) ⟨by linarith [Real.pi_pos], h⟩
          (by rw [L.periodic 0 θ]; exact hθB)
      · rw [← h, L.periodic 0 θ] at hcn hco
        exact hne ((or_self_iff.1 hcn).trans (or_self_iff.1 hco).symm)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [abs_lt] <;> constructor <;> linarith
  obtain ⟨q, hq⟩ : ∃ q, u (q, 0) = L 0 a := by
    have h : L 0 a ∈ frontier A := ha ▸ (hDs neg).2 (by simp [hneg])
    rw [hu.frontier_eq] at h
    exact h
  obtain ⟨q', hq'⟩ : ∃ q', u (q', 0) = L 0 b := by
    have h : L 0 b ∈ frontier A := hb ▸ (hDs one).2 (by simp [hone])
    rw [hu.frontier_eq] at h
    exact h
  obtain ⟨ψ, η, hη, -, hψ0, hψ1, hψI, -, hαs, hαinj, hαd, hψe, hαI⟩ :=
    exists_arcCurve hu (by rintro rfl; exact hne (ha.symm.trans hb)) hper hq.symm hq'.symm
      (hst q (hq ▸ mem_range_self _)) (hst q' (hq' ▸ mem_range_self _)) fun s hs => by
        rw [← self_sdiff_frontier]
        rw [hIoo.1] at hs
        exact ⟨hDA (hθD s (Ioo_subset_Icc_self hs)), hθI s hs⟩
  rw [hIoo.2] at hψI
  have hψs : L 0 (ψ (-1)) = D neg ∧ L 0 (ψ 1) = D one := by rw [hψ0, hψ1]; exact ⟨ha, hb⟩
  set α : ℝ → M.carrier := fun t => L 0 (ψ t) with hα
  -- the position in the disc
  have hpre : ∀ t : Icc (-1 : ℝ) 1, ∃ x, D x = α t := fun t =>
    hθD _ (hψI ▸ mem_image_of_mem ψ t.2)
  choose w₀ hw₀ using hpre
  have hw₀c : Continuous w₀ := hD.continuous_iff.2 <| by
    rw [show D ∘ w₀ = fun t : Icc (-1 : ℝ) 1 => α t from funext hw₀]
    exact hαs.continuous.comp continuous_subtype_val
  set w : ℝ → closedBall (0 : ℂ) 1 := IccExtend (by norm_num) w₀ with hw
  have hwc : Continuous w := hw₀c.Icc_extend'
  have hDw : ∀ t ∈ Icc (-1 : ℝ) 1, D (w t) = α t := fun t ht => by
    rw [hw, IccExtend_of_mem _ _ ht, hw₀]
  have hlow : ∀ t, ‖(w t : ℂ)‖ = 1 ∧ (w t : ℂ).im ≤ 0 := fun t => by
    show ‖((IccExtend (show (-1 : ℝ) ≤ 1 by norm_num) w₀ t : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 ∧ _
    simp only [IccExtend, comp_apply]
    exact (hDK _).1 (by rw [hw₀]; exact mem_range_self _)
  set r : ℝ → ℝ := fun t => √(1 - (w t : ℂ).re ^ 2) with hr
  have hwim : ∀ t, (w t : ℂ).im = -r t := fun t => by
    have h1 : (w t : ℂ).re ^ 2 + (w t : ℂ).im ^ 2 = 1 := by
      have h := Complex.sq_norm (w t : ℂ)
      rw [(hlow t).1, Complex.normSq_apply] at h
      linarith
    simp only [hr]
    rw [show 1 - (w t : ℂ).re ^ 2 = (-(w t : ℂ).im) ^ 2 by linarith,
      Real.sqrt_sq (neg_nonneg.2 (hlow t).2), neg_neg]
  have hreinj : InjOn (fun t => (w t : ℂ).re) (Icc (-1) 1) := fun a ha b hb h => by
    refine hαinj ha hb ?_
    rw [← hDw a ha, ← hDw b hb]
    refine congrArg D (Subtype.ext (Complex.ext h ?_))
    simp only at h
    simp only [hwim, hr, h]
  have hwend : (w (-1) : ℂ) = -1 ∧ (w 1 : ℂ) = 1 := by
    have h1 : w (-1) = neg :=
      hD.injective ((hDw _ (left_mem_Icc.2 (by norm_num))).trans hψs.1)
    have h2 : w 1 = one :=
      hD.injective ((hDw _ (right_mem_Icc.2 (by norm_num))).trans hψs.2)
    exact ⟨by rw [h1, hneg], by rw [h2, hone]⟩
  have hrpos : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < r s := fun s hs => by
    refine lt_of_le_of_ne (Real.sqrt_nonneg _) fun h0 => ?_
    have him : (w s : ℂ).im = 0 := by rw [hwim, neg_eq_zero]; exact h0.symm
    have hm := hαI hs
    rw [← self_sdiff_frontier, ← hDw s (Ioo_subset_Icc_self hs)] at hm
    exact hm.2 ((hDs _).2 ⟨(hlow s).1, him.ge⟩)
  -- the vertical segments
  have hsegm : ∀ q : ℝ × ℝ, ((w q.1 : ℂ).re : ℂ) +
      (((2 * (projIcc (0 : ℝ) 1 zero_le_one q.2 : ℝ) - 1) * r q.1 : ℝ) : ℂ) * Complex.I ∈
        closedBall (0 : ℂ) 1 := fun q => by
    obtain ⟨τ, hτ0, hτ1⟩ := projIcc (0 : ℝ) 1 zero_le_one q.2
    rw [mem_closedBall_zero_iff, Complex.norm_add_mul_I, Real.sqrt_le_one]
    have h2 := (hwim q.1)
    have h3 := Complex.sq_norm (w q.1 : ℂ)
    rw [(hlow q.1).1, Complex.normSq_apply, h2] at h3
    simp only
    nlinarith [mul_nonneg hτ0 (sub_nonneg.2 hτ1), sq_nonneg (r q.1),
      mul_nonneg (mul_nonneg hτ0 (sub_nonneg.2 hτ1)) (sq_nonneg (r q.1))]
  set seg : ℝ × ℝ → closedBall (0 : ℂ) 1 := fun q => ⟨_, hsegm q⟩ with hseg
  have hrc : Continuous r := by rw [hr]; fun_prop
  have hsegc : Continuous seg := Continuous.subtype_mk (by fun_prop) _
  have hseg0 : ∀ s, seg (s, 0) = w s := fun s => Subtype.ext (Complex.ext (by simp [hseg]) (by
    rw [hwim]; simp [hseg]))
  have hsegre : ∀ q, (seg q : ℂ).re = (w q.1 : ℂ).re := fun q => by simp [hseg]
  have hsegim : ∀ q : ℝ × ℝ, q.2 ∈ Icc (0 : ℝ) 1 →
      (seg q : ℂ).im = (2 * q.2 - 1) * r q.1 := fun q hq => by
    simp [hseg, projIcc_of_mem zero_le_one hq]
  have hupper : ∀ s, ‖(seg (s, 1) : ℂ)‖ = 1 ∧ 0 ≤ (seg (s, 1) : ℂ).im := fun s => by
    have him : (seg (s, 1) : ℂ).im = r s := by
      rw [hsegim (s, 1) ⟨by norm_num, le_rfl⟩]; norm_num
    refine ⟨?_, him ▸ Real.sqrt_nonneg _⟩
    refine Eq.trans ?_ (hlow s).1
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq, him, hsegre, hwim, neg_sq]
  have hfoot : ∀ s, ∃ c, u (c, 0) = D (seg (s, 1)) := fun s => by
    have h := (hDs _).2 (hupper s)
    rw [hu.frontier_eq] at h
    exact h
  choose c hc using hfoot
  have hcc : Continuous c := hι.continuous_iff.2 <| by
    rw [show (fun p : S => u (p, (0 : ℝ))) ∘ c = fun s => D (seg (s, 1)) from funext hc]
    exact hD.continuous.comp (hsegc.comp (by fun_prop))
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := left_mem_Icc.2 (by norm_num)
  have hp1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := right_mem_Icc.2 (by norm_num)
  have hsegend : ∀ τ, seg (-1, τ) = w (-1) ∧ seg (1, τ) = w 1 := fun τ => by
    constructor <;> refine Subtype.ext (Complex.ext (hsegre _) ?_) <;>
      simp [hseg, hr, hwend.1, hwend.2]
  have hcq : c (-1) = q ∧ c 1 = q' := by
    have h0 := hψe 0 ⟨le_rfl, hη⟩
    rw [add_zero, sub_zero, neg_zero] at h0
    constructor <;> refine hι.injective ?_ <;> show u (_, (0 : ℝ)) = u (_, 0)
    · rw [hc, (hsegend 1).1, hDw _ hm1]; exact h0.1
    · rw [hc, (hsegend 1).2, hDw _ hp1]; exact h0.2
  set V : Set S := {p | u (p, 0) ∈ U} with hV
  obtain ⟨σ, H, hσl, hσi, hσV, hσm, hσp, hHc, hHV, hH0, hH1, hHne⟩ :=
    exists_smoothShadow (V := V) (hU.preimage hι.continuous) hcc.continuousOn
      (fun a ha b hb h => hreinj ha hb (by
        have h' : seg (a, 1) = seg (b, 1) := hD.injective (by rw [← hc, ← hc, h])
        simpa only [hsegre] using congrArg (fun x : closedBall (0 : ℂ) 1 => (x : ℂ).re) h'))
      fun s _ => by show u (c s, 0) ∈ U; rw [hc]; exact hDU (mem_range_self _)
  set G : ℝ × ℝ → M.carrier := fun x =>
    if x.2 ≤ 1 / 2 then D (seg (x.1, 2 * x.2)) else u (H (x.1, 2 * x.2 - 1), 0) with hG
  have hGlow : ∀ x : ℝ × ℝ, x.2 ≤ 1 / 2 → G x = D (seg (x.1, 2 * x.2)) := fun x hx => if_pos hx
  have hGhigh : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1,
      G x = u (H (x.1, 2 * x.2 - 1), 0) := fun x hx => by
    rcases hx.2.1.eq_or_lt with h | h
    · rw [hGlow x h.ge, ← h, show 2 * (1 / 2 : ℝ) = 1 by norm_num, sub_self, (hH0 _ hx.1).1, hc]
    · exact if_neg h.not_ge
  have hmem : ∀ x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1,
      (x.1, 2 * x.2 - 1) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  refine ⟨σ, η, α, G, hσl, hσi, hη, hαs, hαinj, hαd, fun t ht => ?_, hαI, ?_,
    fun s hs => ⟨?_, ?_⟩, fun t ht => ⟨?_, ?_⟩, ?_, fun s hs t ht => ?_, ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [hσm, hσp, hcq.1, hcq.2]
    exact hψe t ht
  · rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num), prod_union]
    refine ((hD.continuous.comp (hsegc.comp (by fun_prop))).continuousOn.congr
      fun x hx => hGlow x hx.2.2).union_of_isClosed ?_ (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
    exact (hι.continuous.comp_continuousOn (hHc.comp (by fun_prop) hmem)).congr hGhigh
  · rw [hGlow (s, 0) (by norm_num)]
    show D (seg (s, 2 * 0)) = _
    rw [mul_zero, hseg0, hDw s hs]
  · rw [hGhigh (s, 1) ⟨hs, by norm_num, le_rfl⟩, ← (hH0 s hs).2]
    norm_num
  · rcases le_or_gt t (1 / 2) with h | h
    · rw [hGlow _ h]
      show D (seg (-1, _)) = _
      rw [(hsegend _).1, hDw _ hm1]
    · rw [hGhigh _ ⟨hm1, h.le, ht.2⟩]
      show u (H (-1, _), 0) = _
      rw [(hH1 _ ⟨by linarith, by linarith [ht.2]⟩).1, hc, (hsegend 1).1, hDw _ hm1]
  · rcases le_or_gt t (1 / 2) with h | h
    · rw [hGlow _ h]
      show D (seg (1, _)) = _
      rw [(hsegend _).2, hDw _ hp1]
    · rw [hGhigh _ ⟨hp1, h.le, ht.2⟩]
      show u (H (1, _), 0) = _
      rw [(hH1 _ ⟨by linarith, by linarith [ht.2]⟩).2, hc, (hsegend 1).2, hDw _ hp1]
  · rintro x ⟨hx, ht⟩
    rcases le_or_gt x.2 (1 / 2) with h | h
    · rw [hGlow _ h]
      exact ⟨hDU (mem_range_self _), hDA (mem_range_self _)⟩
    · rw [hGhigh _ ⟨hx, h.le, ht.2⟩]
      exact ⟨hHV (hmem _ ⟨hx, h.le, ht.2⟩), (hu.mem_iff _ _).2 le_rfl⟩
  · rintro ⟨a, ha, he⟩
    have hs' := Ioo_subset_Icc_self hs
    rcases le_or_gt t (1 / 2) with h | h
    · have hp : G (s, t) ∈ range (L 0) := ⟨ψ a, he⟩
      rw [hGlow _ h] at hp
      obtain ⟨hn, hi⟩ := (hDK _).1 hp
      have him : (seg (s, 2 * t) : ℂ).im = (2 * (2 * t) - 1) * r s :=
        hsegim (s, 2 * t) ⟨by linarith [ht.1], by linarith⟩
      have h3 := Complex.sq_norm (seg (s, 2 * t) : ℂ)
      rw [hn, Complex.normSq_apply, him, hsegre] at h3
      have h4 := Complex.sq_norm (w s : ℂ)
      rw [(hlow s).1, Complex.normSq_apply, hwim] at h4
      rw [him] at hi
      have hr0 := hrpos s hs
      have h5 : (2 * (2 * t) - 1) ^ 2 = 1 := by
        have : ((2 * (2 * t) - 1) ^ 2 - 1) * (r s * r s) = 0 := by simp only at h3; linarith
        rcases mul_eq_zero.1 this with h6 | h6
        · linarith
        · exact absurd h6 (mul_pos hr0 hr0).ne'
      rcases sq_eq_one_iff.1 h5 with h6 | h6
      · rw [h6] at hi; linarith
      · linarith [ht.1]
    · rw [hGhigh _ ⟨hs', h.le, ht.2⟩] at he
      obtain ⟨hne1, hne2⟩ := hHne s hs (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
      rcases ha.1.eq_or_lt with h1 | h1
      · rw [← h1, show α (-1) = u (c (-1), 0) by rw [hc, (hsegend 1).1, hDw _ hm1]] at he
        exact hne1 (hι.injective he).symm
      rcases ha.2.eq_or_lt with h2 | h2
      · rw [h2, show α 1 = u (c 1, 0) by rw [hc, (hsegend 1).2, hDw _ hp1]] at he
        exact hne2 (hι.injective he).symm
      have h3 := hαI ⟨h1, h2⟩
      rw [← self_sdiff_frontier, hu.frontier_eq] at h3
      exact h3.2 ⟨_, he.symm⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨w t, hlow t, hDw t ht⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hre : |(x : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hx.1.le
      obtain ⟨t, ht, htx⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
        (f := fun t => (w t : ℂ).re) (Continuous.continuousOn (by fun_prop))
        (show (x : ℂ).re ∈ _ from ⟨by rw [hwend.1]; simpa using (abs_le.1 hre).1,
          by rw [hwend.2]; simpa using (abs_le.1 hre).2⟩)
      refine ⟨t, ht, (hDw t ht).symm.trans (congrArg D (Subtype.ext (Complex.ext htx ?_)))⟩
      simp only at htx
      have h1 := Complex.sq_norm (x : ℂ)
      rw [hx.1, Complex.normSq_apply] at h1
      simp only [hwim, hr, htx]
      rw [show 1 - (x : ℂ).re ^ 2 = (-(x : ℂ).im) ^ 2 by linarith,
        Real.sqrt_sq (neg_nonneg.2 hx.2), neg_neg]
  · intro hx
    rw [hσm, hc, (hsegend 1).1]
    exact congrArg D (Subtype.ext (hwend.1.trans hx.symm))
  · intro hx
    rw [hσp, hc, (hsegend 1).2]
    exact congrArg D (Subtype.ext (hwend.2.trans hx.symm))

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
