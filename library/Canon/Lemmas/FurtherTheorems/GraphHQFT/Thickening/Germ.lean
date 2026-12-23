/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Local
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.ThickChart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Order

/-!
# Germs of thick boxes

If a thick box carries a part of itself into another thick box, with the same levels on the
boundary, then near this part the two boxes differ by a map of space.  It is strictly
differentiable up to the levels, and its derivatives have positive determinants.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.speed`: the velocity of a curve in a cobordism at its time `0`.
* `FurtherTheorems.GraphHQFT.Thickening.derivUpTo`: the derivative of a thick box up to its levels.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.HasStrictDerivWithinAt.det_nonneg`: a strict derivative is a
  limit of the derivatives at nearby points.
* `FurtherTheorems.GraphHQFT.Thickening.exists_germ`: the map by which the boxes differ.
-/

open Set Filter Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open Thickening
open FurtherTheory.GraphHQFT (IsThick within convex_within mem_interior_within
  centre_mem_interior_within uniqueMDiffOn_within couponOrientation)
open FieldTheoryResults.SurgeryHQFT (box)

/-- If `p` is a limit of points at which the map has derivatives with nonnegative determinants, then
its strict derivative at `p` has one too. -/
theorem Thickening.HasStrictDerivWithinAt.det_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → E} {L : E →L[ℝ] E} {D : Set E} {p : E}
    (h : HasStrictDerivWithinAt f L D p)
    (hp : ∃ᶠ q in 𝓝 p, D ∈ 𝓝 q ∧ ∃ L' : E →L[ℝ] E, HasFDerivAt f L' q ∧ 0 ≤ L'.det) :
    0 ≤ L.det := by
  have hc : IsClosed {L : E →L[ℝ] E | 0 ≤ L.det} :=
    isClosed_le continuous_const ContinuousLinearMap.continuous_det
  refine hc.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  have h₁ := h.eventually (half_pos hε)
  rw [nhdsWithin_prod_eq, Filter.Eventually, mem_prod_self_iff] at h₁
  obtain ⟨U, hU, h₁⟩ := h₁
  obtain ⟨O, hO, hpO, hOU⟩ := mem_nhdsWithin.1 hU
  obtain ⟨q, ⟨hqD, L', hL', hd⟩, hqO⟩ := (hp.and_eventually (hO.mem_nhds hpO)).exists
  refine ⟨L', hd, ?_⟩
  have h₂ : ‖L' - L‖ ≤ ε / 2 := by
    refine (hL'.sub L.hasFDerivAt).le_of_lip' (half_pos hε).le ?_
    filter_upwards [hO.mem_nhds hqO, hqD] with q' hq' hqD'
    have h₃ : ‖f q' - f q - L (q' - q)‖ ≤ ε / 2 * ‖q' - q‖ :=
      h₁ (mk_mem_prod (hOU ⟨hq', hqD'⟩) (hOU ⟨hqO, mem_of_mem_nhds hqD⟩))
    rwa [map_sub, sub_sub_sub_comm] at h₃
  rw [dist_comm, dist_eq_norm]
  linarith

variable {W : HQFT.Cobordism.{0} 2} {F : Set Bool} {A B : ℝ × ℝ × ℝ → W.W}
  {U V : Set (ℝ × ℝ × ℝ)} {p : ℝ × ℝ × ℝ}

/-- The velocity with which a curve in a cobordism passes its point at `0`. -/
def Thickening.speed (c : ℝ → W.W) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) c 0 1

/-- The derivative of a map of space into a cobordism, up to the levels in `F`. -/
def Thickening.derivUpTo (F : Set Bool) (A : ℝ × ℝ × ℝ → W.W) (p : ℝ × ℝ × ℝ) :
    ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) A (within F) p

theorem IsThickOn.contMDiffWithinAt (h : IsThickOn W F A U) (hU : IsOpen U)
    (hp : p ∈ U ∩ within F) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ A (within F) p :=
  (contMDiffWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hp.1))).1
    (inter_comm U _ ▸ h.1 p hp)

/-- In the chart at one of its points, a thick box is strictly differentiable. -/
theorem IsThickOn.hasStrictDerivWithinAt (h : IsThickOn W F A U) (hU : IsOpen U)
    (hp : p ∈ U ∩ within F) :
    HasStrictDerivWithinAt (fun q => extChartAt (𝓡∂ (2 + 1)) (A p) (A q)) (derivUpTo F A p)
      (within F) p := by
  have hs := h.contMDiffWithinAt hU hp
  refine hasStrictDerivWithinAt_of_convex (convex_within F) hp.2 ?_ ?_
    (uniqueMDiffOn_within F p hp.2).uniqueDiffWithinAt
  · exact (contMDiffWithinAt_iff_target.1 hs).2.contDiffWithinAt.of_le (by simp)
  · have h₁ : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) p A)
        (derivUpTo F A p)
        ((extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) p).symm ⁻¹' within F ∩ range 𝓘(ℝ, ℝ × ℝ × ℝ))
        (extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) p p) :=
      (hs.mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h₁
    exact h₁

/-- **The change between two thick boxes** is strictly differentiable up to the levels. -/
theorem IsThickOn.exists_hasStrictDerivWithinAt (hA : IsThickOn W F A U) (hU : IsOpen U)
    (hB : IsThickOn W F B V) (hV : IsOpen V) {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hp : p ∈ U ∩ within F)
    (hq : φ p ∈ V ∩ within F) (hφ : ContinuousWithinAt φ (within F) p)
    (h : ∀ᶠ q in 𝓝[within F] p, φ q ∈ within F ∧ B (φ q) = A q) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasStrictDerivWithinAt φ L (within F) p ∧ L.det ≠ 0 ∧
      ∀ v, derivUpTo F B (φ p) (L v) = derivUpTo F A p v := by
  have hBA : B (φ p) = A p := (h.self_of_nhdsWithin hp.2).2
  have hn : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) := by
    rw [finrank_space]
    simp
  let a := LinearMap.linearEquivOfInjective (derivUpTo F A p).toLinearMap (hA.2.2 p hp).1 hn
  let b := LinearMap.linearEquivOfInjective (derivUpTo F B (φ p)).toLinearMap (hB.2.2 _ hq).1 hn
  have hg := hB.hasStrictDerivWithinAt hV hq
  rw [hBA] at hg
  refine ⟨_, hg.of_comp (M := b.symm.toLinearMap.toContinuousLinearMap) b.symm_apply_apply
    (hA.hasStrictDerivWithinAt hU hp) hφ (h.mono fun _ h => h.1)
      (h.mono fun q hq => congrArg _ hq.2), ?_, fun v => b.apply_symm_apply _⟩
  exact (a.trans b.symm).isUnit_det'.ne_zero

/-- Off the levels the change between two thick boxes preserves the orientation. -/
theorem IsThickOn.det_pos (hA : IsThickOn W F A U) (hB : IsThickOn W F B V) (hV : IsOpen V)
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hp : p ∈ U ∩ within F) (hq : φ p ∈ V ∩ within F)
    (h : ∀ᶠ q in 𝓝[within F] p, B (φ q) = A q) (hpF : ∀ e ∈ F, p.2.1 ≠ level e)
    {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} (hL : HasFDerivAt φ L p) : 0 < L.det := by
  have hpn : within F ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 (mem_interior_within hp.2 hpF)
  rw [nhdsWithin_eq_nhds.2 hpn] at h
  have hBA : B (φ p) = A p := h.self_of_nhds
  have hAp : A p ∉ (𝓡∂ (2 + 1)).boundary W.W := fun hb =>
    let ⟨e, he, hpe⟩ := (hA.2.2 p hp).2.1.1 hb
    hpF e he hpe
  have hqn : within F ∈ 𝓝 (φ p) := mem_interior_iff_mem_nhds.1 (mem_interior_within hq.2
    fun e he hqe => hAp (hBA ▸ (hB.2.2 _ hq).2.1.2 ⟨e, he, hqe⟩))
  have hAi : A p ∈ (𝓡∂ (2 + 1)).interior W.W := by
    rwa [← ModelWithCorners.compl_boundary]
  obtain ⟨a, ha, hao⟩ := Manifold.Orientation.PreservesAt.of_comp_left
    ((hB.2.2 _ hq).2.2 (hBA ▸ hAi)) (((hA.2.2 p hp).2.2 hAi).congr_of_eventuallyEq
      (h.mono fun _ h => h.symm)) (((hB.contMDiffWithinAt hV hq).contMDiffAt
        hqn).mdifferentiableAt (by simp)) hL.differentiableAt.mdifferentiableAt
  let a' : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ := a
  have h₁ : (a' : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = L := LinearMap.ext fun v => by
    rw [← hL.fderiv, ← mfderiv_eq_fderiv]
    exact ha v
  rw [ContinuousLinearMap.det, ← h₁]
  exact (Orientation.map_eq_iff_det_pos couponOrientation a' (Fintype.card_fin _)).1
    ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hao)

/-- The change between two thick boxes preserves the orientation up to the levels. -/
theorem IsThickOn.exists_det_pos (hA : IsThickOn W F A U) (hU : IsOpen U) (hB : IsThickOn W F B V)
    (hV : IsOpen V) {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hp : p ∈ U ∩ within F) (hpt : p.2.1 ∈ Icc 0 1)
    (h : ∀ᶠ q in 𝓝[within F] p, ContinuousWithinAt φ (within F) q ∧ φ q ∈ V ∩ within F ∧
      B (φ q) = A q) :
    ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasStrictDerivWithinAt φ L (within F) p ∧ 0 < L.det ∧
      ∀ v, derivUpTo F B (φ p) (L v) = derivUpTo F A p v := by
  obtain ⟨hc, hq, -⟩ := h.self_of_nhdsWithin hp.2
  obtain ⟨L, hL, h₀, hv⟩ := hA.exists_hasStrictDerivWithinAt hU hB hV hp hq hc
    (h.mono fun q hq => ⟨hq.2.1.2, hq.2.2⟩)
  refine ⟨L, hL, lt_of_le_of_ne (hL.det_nonneg ?_) h₀.symm, hv⟩
  have h₁ : ∃ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, q.2.1 ∈ Ioo 0 1 :=
    mem_closure_iff_frequently.1 <|
      (isOpenMap_fst.comp isOpenMap_snd).preimage_closure_subset_closure_preimage <| by
        rwa [mem_preimage, closure_Ioo (zero_ne_one (α := ℝ))]
  have h₂ := eventually_nhdsWithin_iff.1 (eventually_eventually_nhdsWithin.2 h)
  refine (h₁.and_eventually (h₂.and (hU.mem_nhds hp.1))).mono fun q ⟨hqt, hq, hqU⟩ => ?_
  have hqF : q ∈ within F := ⟨fun _ => hqt.1.le, fun _ => hqt.2.le⟩
  have hql : ∀ e ∈ F, q.2.1 ≠ level e
    | false, _ => hqt.1.ne'
    | true, _ => hqt.2.ne
  have hqn := mem_interior_iff_mem_nhds.1 (mem_interior_within hqF hql)
  replace hq := hq hqF
  obtain ⟨hc', hq', -⟩ := hq.self_of_nhdsWithin hqF
  obtain ⟨L', hL', -, -⟩ := hA.exists_hasStrictDerivWithinAt hU hB hV ⟨hqU, hqF⟩ hq' hc'
    (hq.mono fun q hq => ⟨hq.2.1.2, hq.2.2⟩)
  have hL'' := (hL'.hasFDerivWithinAt hqF).hasFDerivAt hqn
  exact ⟨hqn, L', hL'', (hA.det_pos hB hV ⟨hqU, hqF⟩ hq' (hq.mono fun q hq => hq.2.2) hql hL'').le⟩

/-- A curve along the framing passes its point with the velocity given by the derivative. -/
theorem IsThickOn.speed_eq (hA : IsThickOn W F A U) (hU : IsOpen U) (hp : p ∈ U ∩ within F)
    (hz : p.2.2 = 0) : speed (fun z => A (p.1, p.2.1, z)) = derivUpTo F A p (0, 0, 1) := by
  obtain ⟨s, t, z⟩ := p
  obtain rfl : z = 0 := hz
  have hc : HasFDerivAt (fun z : ℝ => (s, t, z))
      ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) 0 :=
    (hasFDerivAt_const s 0).prodMk ((hasFDerivAt_const t 0).prodMk (hasFDerivAt_id 0))
  have h := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I'' := 𝓡∂ (2 + 1))
    (s := univ) (u := within F) (f := fun z : ℝ => (s, t, z)) (g := A) 0
    ((hA.contMDiffWithinAt hU hp).mdifferentiableWithinAt (by simp))
    hc.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt (fun _ _ => hp.2)
    (uniqueMDiffWithinAt_univ _)
  rw [mfderivWithin_univ, mfderivWithin_univ, mfderiv_eq_fderiv, hc.fderiv] at h
  exact DFunLike.congr_fun h (1 : ℝ)

/-- **Germs of thick boxes.**  Let two thick boxes have the same levels on the boundary, and let the
first carry the set `K` into the second.  Near `K` they differ by a map of space.  Its derivatives
at the points of `K` have positive determinants and carry the framing to the framing where the
boxes do. -/
theorem Thickening.exists_germ (hA : IsThick W F A) (hB : IsThick W F B) {K : Set (ℝ × ℝ × ℝ)}
    (hK : K ⊆ box) (hAB : A '' K ⊆ B '' box) :
    ∃ φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, MapsTo φ K box ∧
      (∀ᶠ p in 𝓝ˢ K, p ∈ within F → φ p ∈ within F ∧ B (φ p) = A p) ∧
      ∀ p ∈ K, ∃ L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ, HasStrictDerivWithinAt φ L (within F) p ∧
        0 < L.det ∧ (p.2.2 = 0 → (φ p).2.2 = 0 → SameRay ℝ (speed fun z => A (p.1, p.2.1, z))
          (speed fun z => B ((φ p).1, (φ p).2.1, z)) → ∃ l > 0, L (0, 0, 1) = (0, 0, l)) := by
  obtain ⟨χ⟩ := nonempty_thickChart hB
  obtain ⟨U, hU, hbU, hA⟩ := hA
  obtain ⟨V, hV, hbV, hB⟩ := hB
  replace hA : IsThickOn W F A U := hA
  replace hB : IsThickOn W F B V := hB
  have hbw : box ⊆ within F := box_subset_within F
  have hφ : ∀ p ∈ K, χ.inv (A p) ∈ box ∧ B (χ.inv (A p)) = A p := fun p hp => by
    obtain ⟨q, hq, h⟩ := hAB (mem_image_of_mem A hp)
    rw [← h, χ.inv_apply q ⟨χ.box_subset hq, hbw hq⟩]
    exact ⟨hq, rfl⟩
  have hn : ∀ p ∈ K, ∀ᶠ q in 𝓝[within F] p,
      ContinuousWithinAt (fun r => χ.inv (A r)) (within F) q ∧ χ.inv (A q) ∈ V ∩ within F ∧
        B (χ.inv (A q)) = A q := fun p hp => by
    have hpU : p ∈ U ∩ within F := ⟨hbU (hK hp), hbw (hK hp)⟩
    have hAp : A p ∈ B '' (χ.dom ∩ within F) :=
      ⟨_, ⟨χ.box_subset (hφ p hp).1, hbw (hφ p hp).1⟩, (hφ p hp).2⟩
    have hVp : ∀ᶠ w in 𝓝 (A p), χ.inv w ∈ V :=
      (χ.continuousOn_inv.continuousAt (χ.isOpen_image.mem_nhds hAp)).eventually_mem
        (hV.mem_nhds (hbV (hφ p hp).1))
    have hAc := (hA.contMDiffWithinAt hU hpU).continuousWithinAt
    filter_upwards [hAc.eventually (hVp.and (χ.isOpen_image.mem_nhds hAp)), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU.1)] with q ⟨hqV, hq⟩ hqF hqU
    refine ⟨(χ.continuousOn_inv.continuousAt (χ.isOpen_image.mem_nhds hq)).comp_continuousWithinAt
      (hA.contMDiffWithinAt hU ⟨hqU, hqF⟩).continuousWithinAt, ?_⟩
    obtain ⟨r, hr, h⟩ := hq
    rw [← h, χ.inv_apply r hr] at hqV ⊢
    exact ⟨⟨hqV, hr.2⟩, rfl⟩
  refine ⟨fun p => χ.inv (A p), fun p hp => (hφ p hp).1, ?_, fun p hp => ?_⟩
  · rw [eventually_nhdsSet_iff_forall]
    exact fun p hp => eventually_nhdsWithin_iff.1 ((hn p hp).mono fun q hq => ⟨hq.2.1.2, hq.2.2⟩)
  · have hpU : p ∈ U ∩ within F := ⟨hbU (hK hp), hbw (hK hp)⟩
    obtain ⟨L, hL, hd, hv⟩ := hA.exists_det_pos hU hB hV hpU (hK hp).2.1 (hn p hp)
    refine ⟨L, hL, hd, fun hz hz' hs => ?_⟩
    have hq : χ.inv (A p) ∈ V ∩ within F := ⟨hbV (hφ p hp).1, hbw (hφ p hp).1⟩
    rw [hA.speed_eq hU hpU hz, hB.speed_eq hV hq hz'] at hs
    have hi : Function.Injective (derivUpTo F B (χ.inv (A p))) := (hB.2.2 _ hq).1
    have hne : ((0, 0, 1) : ℝ × ℝ × ℝ) ≠ 0 := by simp
    obtain ⟨l, hl, h⟩ := hs.symm.exists_pos_left ((map_ne_zero_iff _ hi).2 hne)
      ((map_ne_zero_iff _ (hA.2.2 p hpU).1).2 hne)
    exact ⟨l, hl, hi (by rw [hv, ← h, ← map_smul]; simp)⟩

end FurtherTheorems.GraphHQFT

end
