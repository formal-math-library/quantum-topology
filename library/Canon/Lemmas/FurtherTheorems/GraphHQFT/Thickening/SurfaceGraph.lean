/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Isomorphism
import Canon.Lemmas.HQFT.StateSum.Existence.Gluing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.CouponChart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.HeightChange

/-!
# The boundary of a part of a manifold near a coupon

A part of a manifold is glued on along a piece of its boundary.  An arc of a ribbon graph in this
part ends there, and a coupon of the whole manifold has its middle line on the arc, with the same
framing.  In the coordinates of the coupon the surface is the graph of a function, which is tangent
to the framing.

## Main results

* `FurtherTheorems.GraphHQFT.exists_graph`: a surface that is transverse to a direction is a graph.
* `FurtherTheorems.GraphHQFT.exists_surface_graph`: the surface near the coupon.
-/

open Set Filter Topology RibbonGraphB FurtherTheory.GraphHQFT Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- **A surface as a graph.**  A surface in space which is transverse to the upright direction at a
point and tangent to the third direction there is a graph near this point, with the same tangent. -/
theorem exists_graph {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {N : Set (ℝ × ℝ)} (hN : IsOpen N)
    (hκ : ∀ q ∈ N, ContDiffAt ℝ ∞ κ q) {q₀ : ℝ × ℝ} (hq : q₀ ∈ N) {K : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ}
    (hK : HasFDerivAt κ K q₀) (hi : ∀ v, (K v).1 = 0 → (K v).2.2 = 0 → v = 0) {w : ℝ × ℝ} {l : ℝ}
    (hl : l ≠ 0) (hw : K w = (0, 0, l)) :
    ∃ (m : ℝ × ℝ → ℝ) (O : Set (ℝ × ℝ)), IsOpen O ∧ ((κ q₀).1, (κ q₀).2.2) ∈ O ∧
      ContDiffOn ℝ ∞ m O ∧ (∀ᶠ q in 𝓝 q₀, m ((κ q).1, (κ q).2.2) = (κ q).2.1) ∧
      fderiv ℝ m ((κ q₀).1, (κ q₀).2.2) (0, 1) = 0 := by
  let π : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hd : HasFDerivAt (π ∘ κ) (π.comp K) q₀ := π.hasFDerivAt.comp q₀ hK
  have hinj : Function.Injective (π.comp K) := (injective_iff_map_eq_zero _).2 fun v hv =>
    hi v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
  have hbij : Function.Bijective (π.comp K) :=
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (π.comp K).toLinearMap)).1 hinj⟩
  obtain ⟨Φ, hqΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ))
    (J := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) (f := π ∘ κ) (by simp) BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hN.mem_nhds hq) fun q h =>
      (π.contDiff.contDiffAt.comp q (hκ q h)).contMDiffAt) (by
        rw [mfderiv_eq_fderiv]
        exact hd.fderiv.symm ▸ hbij)
  have hΦs : ∀ q ∈ Φ.source, Φ.symm (π (κ q)) = q := fun q h =>
    (congrArg Φ.symm (hΦ h)).trans (Φ.left_inv h)
  have hm : ∀ᶠ q in 𝓝 q₀, (κ (Φ.symm (π (κ q)))).2.1 = (κ q).2.1 := by
    filter_upwards [Φ.open_source.mem_nhds hqΦ] with q h
    rw [hΦs q h]
  have hO : IsOpen (Φ.target ∩ Φ.symm ⁻¹' N) :=
    Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target hN
  have hq₀ : π (κ q₀) ∈ Φ.target ∩ Φ.symm ⁻¹' N :=
    ⟨(congrArg (· ∈ Φ.target) (hΦ hqΦ)).mpr (Φ.map_source hqΦ),
      by rwa [mem_preimage, hΦs q₀ hqΦ]⟩
  have hs : ContDiffOn ℝ ∞ (fun p => (κ (Φ.symm p)).2.1) (Φ.target ∩ Φ.symm ⁻¹' N) :=
    fun p hp => (contDiff_fst.comp contDiff_snd).contDiffAt.comp_contDiffWithinAt p
      ((hκ _ hp.2).comp_contDiffWithinAt p ((contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_invFun
        p hp.1).mono inter_subset_left))
  refine ⟨fun p => (κ (Φ.symm p)).2.1, _, hO, hq₀, hs, hm, ?_⟩
  have hL := ((hs.contDiffAt (hO.mem_nhds hq₀)).differentiableAt (by simp)).hasFDerivAt
  have h1 := (hL.comp q₀ hd).congr_of_eventuallyEq (hm.mono fun _ h => h.symm)
  have h2 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp q₀ hK
  have h3 := DFunLike.congr_fun (h1.unique h2) w
  simp only [ContinuousLinearMap.comp_apply, hw] at h3
  have h4 : ((0, 1) : ℝ × ℝ) = l⁻¹ • (0, l) := by simp [hl]
  rw [h4, map_smul]
  exact (congrArg (l⁻¹ • ·) h3).trans (smul_zero _)

variable {V W : HQFT.Cobordism.{0} 2} {F : Set Bool} {c : ℝ × ℝ × ℝ → W.W}

theorem mk_level_mem_within (F : Set Bool) (e : Bool) (s z : ℝ) : (s, level e, z) ∈ within F := by
  cases e <;> simp [within, level]

/-- The change of coordinates from the box `A` of `V` to the box `c`, along `j`. -/
theorem exists_surface_graph {A : ℝ × ℝ × ℝ → V.W} {j : V.W → W.W} (hc : IsThick W ∅ c)
    (hA : IsThick V F A) {e : Bool} (he : e ∈ F)
    (hj : IsClosedEmbedding j) (hjs : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hjp : V.orientation.IsPreserving W.orientation j)
    (h : c (1 / 2, 1 / 2, 0) = j (A (1 / 2, level e, 0)))
    (hl : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∃ t' ∈ Icc (0 : ℝ) 1, c (1 / 2, t, 0) = j (A (1 / 2, t', 0)))
    (hv : SameRay ℝ (velocity fun z => c (1 / 2, 1 / 2, z))
      (velocity fun z => j (A (1 / 2, level e, z)))) :
    ∃ (m : ℝ × ℝ → ℝ) (O : Set (ℝ × ℝ)), IsOpen O ∧ (1 / 2, 0) ∈ O ∧ ContDiffOn ℝ ∞ m O ∧
      m (1 / 2, 0) = 1 / 2 ∧ fderiv ℝ m (1 / 2, 0) (0, 1) = 0 ∧
      ∀ᶠ y : ℝ × ℝ × ℝ in 𝓝 (1 / 2, 1 / 2, 0),
        c y ∈ j '' (𝓡∂ (2 + 1)).boundary V.W → y.2.1 = m (y.1, y.2.2) := by
  obtain ⟨χ⟩ := nonempty_thickChart hA
  obtain ⟨U, hU, hbU, hUi, hUd⟩ := exists_isLocalDiffeomorphAt hc
  obtain ⟨T, hT, hbT, hs, hTi, H⟩ := hA
  set y₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 0) with hy₀
  set y₁ : ℝ × ℝ × ℝ := (1 / 2, level e, 0) with hy₁
  have hb₀ : y₀ ∈ box := ⟨by norm_num, by norm_num, by norm_num⟩
  have hb₁ : y₁ ∈ box := ⟨by norm_num, RibbonGraph.level_mem e, by norm_num⟩
  have hy₀U : y₀ ∈ U := hbU y₀ hb₀ fun _ h => h.elim
  have hyT : y₁ ∈ T ∩ within F := ⟨hbT hb₁, mk_level_mem_within F e _ _⟩
  let G : W.W → ℝ × ℝ × ℝ := invFunOn c U
  have hGc : ∀ y ∈ U, G (c y) = y := hUi.leftInvOn_invFunOn
  have hG : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ G (c y) := fun y hy =>
    Manifold.isLocalDiffeomorphAt_invFunOn hU hUi hy (hUd y hy)
  have hAs : ∀ y ∈ T ∩ within F,
      ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ A (within F) y := fun y hy =>
    (contMDiffWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (hT.mem_nhds hy.1))).1
      (inter_comm T _ ▸ hs y hy)
  -- the derivative of the change of coordinates
  let DA : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) A (within F) y₁
  let Dj : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (A y₁)
  let DG : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ × ℝ × ℝ :=
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) G (c y₀)
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := DG.comp (Dj.comp DA)
  have hDA : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) A (within F) y₁ DA :=
    ((hAs y₁ hyT).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hDj : HasMFDerivAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (A y₁) Dj :=
    (hjs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hDG : HasMFDerivAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) G (c y₀) DG :=
    ((hG y₀ hy₀U).mdifferentiableAt (by simp)).hasMFDerivAt
  have hL : HasFDerivWithinAt (fun y => G (j (A y))) L (within F) y₁ := by
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => G (j (A y)))
        (within F) y₁ L :=
      (h ▸ hDG).comp_hasMFDerivWithinAt y₁ (hDj.comp_hasMFDerivWithinAt y₁ hDA)
    exact h1.hasFDerivWithinAt
  have hLi : ∀ v, L v = 0 → v = 0 := by
    have h1 : Injective DG := ((hG y₀ hy₀U).bijective_mfderiv (by simp)).1
    have h2 : Injective Dj := HQFT.StateSum.injective_mfderiv_of_isPreserving hjp (A y₁)
    exact (injective_iff_map_eq_zero L).1 (h1.comp (h2.comp (H y₁ hyT).1))
  -- the upright direction is kept
  have hL₁ : L (0, 1, 0) ∈ {v : ℝ × ℝ × ℝ | v.1 = 0 ∧ v.2.2 = 0} := by
    have hτ : ∀ t : ℝ, ∃ u : unitInterval,
        t ∈ Icc (0 : ℝ) (1 / 2) → c (1 / 2, t, 0) = j (A (1 / 2, u, 0)) := fun t => by
      by_cases ht : t ∈ Icc (0 : ℝ) (1 / 2)
      · obtain ⟨u, hu, h⟩ := hl t ht
        exact ⟨⟨u, hu⟩, fun _ => h⟩
      · exact ⟨0, fun h => absurd h ht⟩
    choose τ hτ using hτ
    have hb : ∀ u : unitInterval, ((1 / 2, (u : ℝ), 0) : ℝ × ℝ × ℝ) ∈ T ∩ within F := fun u =>
      ⟨hbT ⟨by norm_num, u.2, by norm_num⟩, fun _ => u.2.1, fun _ => u.2.2⟩
    have hle : IsClosedEmbedding fun u : unitInterval => j (A (1 / 2, u, 0)) := by
      refine Continuous.isClosedEmbedding (hj.continuous.comp
        (hs.continuousOn.comp_continuous (by fun_prop) hb)) fun u u' h => Subtype.ext ?_
      exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) (hTi (hb u) (hb u') (hj.injective h))
    have hIcc : ∀ᶠ t in 𝓝[<] (1 / 2 : ℝ), t ∈ Ico (0 : ℝ) (1 / 2) :=
      Ico_mem_nhdsLT (by norm_num)
    have h1 : Tendsto (fun t : ℝ => c (1 / 2, t, 0)) (𝓝[<] (1 / 2)) (𝓝 (c y₀)) :=
      ((hUd y₀ hy₀U).contMDiffAt.continuousAt.comp (f := fun t : ℝ => ((1 / 2, t, 0) : ℝ × ℝ × ℝ))
        (x := 1 / 2) (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto τ (𝓝[<] (1 / 2)) (𝓝 ⟨level e, RibbonGraph.level_mem e⟩) := by
      refine hle.isInducing.tendsto_nhds_iff.2 ((h ▸ h1).congr' ?_)
      filter_upwards [hIcc] with t ht using hτ t ⟨ht.1, ht.2.le⟩
    have h3 : Tendsto (fun t => ((0, (τ t : ℝ) - level e, 0) : ℝ × ℝ × ℝ)) (𝓝[<] (1 / 2))
        (𝓝 0) := by
      have h4 : Tendsto (fun t => (τ t : ℝ) - level e) (𝓝[<] (1 / 2)) (𝓝 0) := by
        simpa using (continuous_subtype_val.continuousAt.tendsto.comp h2).sub_const (level e)
      exact tendsto_const_nhds.prodMk_nhds (h4.prodMk_nhds tendsto_const_nhds)
    have hne : ∀ t ∈ Ico (0 : ℝ) (1 / 2), (τ t : ℝ) - level e ≠ 0 := fun t ht h0 => by
      have h5 := hτ t ⟨ht.1, ht.2.le⟩
      rw [sub_eq_zero.1 h0, ← h] at h5
      have h6 := hUi (hbU _ ⟨by norm_num, ⟨ht.1, by linarith [ht.2]⟩, by norm_num⟩
        fun _ h => h.elim) hy₀U h5
      exact ht.2.ne (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h6)
    have h4 := hL.lim (c := fun t => ((τ t : ℝ) - level e)⁻¹) (v := (0, 1, 0)) h3 (by
      filter_upwards [] with t
      simpa [hy₁] using (hb (τ t)).2) (tendsto_const_nhds.congr' (by
        filter_upwards [hIcc] with t ht
        simp [hne t ht]))
    refine ((isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)).mem_of_tendsto h4 ?_
    filter_upwards [hIcc] with t ht
    have h5 : G (j (A (y₁ + (0, (τ t : ℝ) - level e, 0)))) = (1 / 2, t, 0) := by
      have h6 : y₁ + (0, (τ t : ℝ) - level e, 0) = (1 / 2, (τ t : ℝ), 0) := by simp [hy₁]
      rw [h6, ← hτ t ⟨ht.1, ht.2.le⟩]
      exact hGc _ (hbU _ ⟨by norm_num, ⟨ht.1, by linarith [ht.2]⟩, by norm_num⟩ fun _ h => h.elim)
    have h6 : G (j (A y₁)) = y₀ := by rw [← h, hGc y₀ hy₀U]
    rw [h5, h6]
    simp [hy₀]
  -- and so is the framing
  obtain ⟨l, hl0, hL₂⟩ : ∃ l > 0, L (0, 0, 1) = (0, 0, l) := by
    have hz : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun z : ℝ => ((1 / 2, t, z) : ℝ × ℝ × ℝ)) 0
        ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) := fun t =>
      ((hasFDerivAt_const _ _).prodMk
        ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))).hasMFDerivAt
    let Dc : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c y₀
    have hDc : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) c y₀ Dc :=
      ((hUd y₀ hy₀U).mdifferentiableAt (by simp)).hasMFDerivAt
    have h1 : (velocity fun z => c (1 / 2, 1 / 2, z)) = Dc (0, 0, 1) :=
      DFunLike.congr_fun (hDc.comp (0 : ℝ) (hz (1 / 2))).mfderiv (1 : ℝ)
    have h2 : (velocity fun z => j (A (1 / 2, level e, z))) = Dj (DA (0, 0, 1)) := by
      have h3 := (hDj.comp_hasMFDerivWithinAt y₁ hDA).comp (0 : ℝ)
        (hz (level e)).hasMFDerivWithinAt (s := univ) (u := within F)
          fun z _ => mk_level_mem_within F e _ _
      rw [hasMFDerivWithinAt_univ] at h3
      exact DFunLike.congr_fun h3.mfderiv (1 : ℝ)
    have h3 : DG (Dc (0, 0, 1)) = (0, 0, 1) := by
      have h4 := (hDG.comp y₀ hDc).congr_of_eventuallyEq (f₁ := id) (by
        filter_upwards [hU.mem_nhds hy₀U] with y hy using (hGc y hy).symm)
      exact DFunLike.congr_fun (hasMFDerivAt_unique h4 (hasMFDerivAt_id y₀)) (0, 0, 1)
    rw [h1, h2] at hv
    have h4 := hv.map DG.toLinearMap
    have h5 : SameRay ℝ ((0, 0, 1) : ℝ × ℝ × ℝ) (L (0, 0, 1)) :=
      (congrArg (SameRay ℝ · (L (0, 0, 1))) h3).mp h4
    obtain ⟨l, hl, h6⟩ := h5.exists_pos_left (by simp) fun h => by simpa using hLi _ h
    exact ⟨l, hl, h6 ▸ by simp⟩
  -- the surface in the coordinates of `c`
  let κ : ℝ × ℝ → ℝ × ℝ × ℝ := fun q => G (j (A (q.1, level e, q.2)))
  let a : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have ha : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, level e, q.2) : ℝ × ℝ × ℝ)) a (1 / 2, 0) :=
    hasFDerivAt_fst.prodMk ((hasFDerivAt_const _ _).prodMk hasFDerivAt_snd)
  have hκ₀ : κ (1 / 2, 0) = y₀ := (congrArg G h.symm).trans (hGc y₀ hy₀U)
  have hK : HasFDerivAt κ (L.comp a) (1 / 2, 0) := by
    have h1 := HasFDerivWithinAt.comp (g := fun y => G (j (A y))) (t := within F) (s := univ)
      (1 / 2, 0) hL ha.hasFDerivWithinAt fun q _ => mk_level_mem_within F e _ _
    rwa [hasFDerivWithinAt_univ] at h1
  have hN₀ : IsOpen {q : ℝ × ℝ | ((q.1, level e, q.2) : ℝ × ℝ × ℝ) ∈ T} :=
    hT.preimage (by fun_prop)
  have hAc : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (fun q : ℝ × ℝ => j (A (q.1, level e, q.2)))
      {q | ((q.1, level e, q.2) : ℝ × ℝ × ℝ) ∈ T} :=
    hjs.comp_contMDiffOn (hs.comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun q hq =>
      ⟨hq, mk_level_mem_within F e _ _⟩)
  have hcU : IsOpen (c '' U) := Manifold.isOpen_image_of_isLocalDiffeomorphAt hU hUd
  obtain ⟨m, O, hO, h0O, hm, hmκ, hmd⟩ := exists_graph
    (hAc.continuousOn.isOpen_inter_preimage hN₀ hcU) (κ := κ) (fun q hq => by
      obtain ⟨y, hy, hyq⟩ := hq.2
      rw [← contMDiffAt_iff_contDiffAt]
      exact ContMDiffAt.comp q (hyq ▸ (hG y hy).contMDiffAt) (hAc.contMDiffAt (hN₀.mem_nhds hq.1)))
    ⟨hyT.1, y₀, hy₀U, h⟩ hK (fun v h1 h2 => by
      obtain ⟨μ, hμ⟩ : ∃ μ, L (0, 1, 0) = (0, μ, 0) := ⟨_, Prod.ext hL₁.1 (Prod.ext rfl hL₁.2)⟩
      have hμ0 : μ ≠ 0 := fun h0 => by
        simpa using hLi (0, 1, 0) (by rw [hμ, h0]; rfl)
      obtain ⟨ν, hν⟩ : ∃ ν, L (v.1, 0, v.2) = (0, ν, 0) := ⟨_, Prod.ext h1 (Prod.ext rfl h2)⟩
      have h3 := hLi ((v.1, 0, v.2) - (ν / μ) • (0, 1, 0)) (by
        rw [map_sub, map_smul, hμ, hν]
        simp [hμ0])
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_sub_mk, sub_zero, zero_sub,
        Prod.mk_eq_zero] at h3
      exact Prod.ext h3.1 h3.2.2) (w := (0, 1)) hl0.ne' hL₂
  have h00 : (((κ (1 / 2, 0)).1, (κ (1 / 2, 0)).2.2) : ℝ × ℝ) = (1 / 2, 0) := by rw [hκ₀]
  rw [h00] at h0O hmd
  refine ⟨m, O, hO, h0O, hm, ?_, hmd, ?_⟩
  · have h1 := hmκ.self_of_nhds
    rwa [h00, hκ₀] at h1
  -- points on the surface near the marked point come from the level
  obtain ⟨N, hNs, hN, hyN⟩ := mem_nhds_iff.1 (inter_mem (inter_mem
    (χ.isOpen_dom.mem_nhds (χ.box_subset hb₁))
    ((show ContinuousAt (fun y : ℝ × ℝ × ℝ => (y.1, y.2.2)) y₁ by fun_prop).eventually hmκ))
    ((isOpen_lt (f := fun y : ℝ × ℝ × ℝ => |y.2.1 - level e|) (g := fun _ => 1) (by fun_prop)
      (by fun_prop)).mem_nhds (x := y₁) (by simp [hy₁])))
  have hO' : A '' (N ∩ within F) ∈ 𝓝 (A y₁) :=
    (χ.isOpen_image_of_subset hN fun y hy => (hNs hy).1.1).mem_nhds ⟨y₁, ⟨hyN, hyT.2⟩, rfl⟩
  rw [hj.isInducing.nhds_eq_comap, mem_comap] at hO'
  obtain ⟨B, hB, hBN⟩ := hO'
  filter_upwards [hU.mem_nhds hy₀U, (hUd y₀ hy₀U).contMDiffAt.continuousAt.preimage_mem_nhds
    (h ▸ hB)] with y hyU hyB ⟨x, hx, hxy⟩
  obtain ⟨y', ⟨hyN', hyF'⟩, rfl⟩ := hBN (show j x ∈ B from hxy ▸ hyB)
  obtain ⟨⟨h1, h2⟩, h3⟩ := hNs hyN'
  obtain ⟨i, -, hi⟩ := (χ.mem_boundary y' ⟨h1, hyF'⟩).1 hx
  obtain rfl : i = e := by
    by_contra hne
    have h4 : |y'.2.1 - level e| < 1 := h3
    rw [hi] at h4
    cases i <;> cases e <;> simp [level] at hne h4
  have h4 : κ (y'.1, y'.2.2) = y := by
    have h5 : (y'.1, level i, y'.2.2) = y' := by rw [← hi]
    change G (j (A (y'.1, level i, y'.2.2))) = y
    rw [h5, hxy, hGc y hyU]
  have h5 : m ((κ (y'.1, y'.2.2)).1, (κ (y'.1, y'.2.2)).2.2) = (κ (y'.1, y'.2.2)).2.1 := h2
  rw [h4] at h5
  exact h5.symm

end FurtherTheorems.GraphHQFT

end
