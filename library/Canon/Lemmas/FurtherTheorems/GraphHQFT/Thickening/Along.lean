/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Germ

/-!
# Boxes along a box

A thick box can run along another one: it is narrower, and its heights are those of a part of the
other box.  Then it has smooth coordinates in the other box.

## Main definitions

* `FurtherTheorems.GraphHQFT.RunsAlong`: boxes along a box.

## Main results

* `FurtherTheorems.GraphHQFT.RunsAlong.exists_coord`: the coordinates.
-/

open Set Filter Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within couponOrientation)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {F F' : Set Bool} {f g k : ℝ × ℝ × ℝ → W.W} {p : ℝ × ℝ × ℝ}
  {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The composite of a regular map with a map of space that preserves the orientation near a
point. -/
theorem IsRegularAt.comp_of_mem_nhds (h : IsRegularAt f (A p)) {V : Set (ℝ × ℝ × ℝ)}
    (hV : V ∈ 𝓝 p) (hA : ContDiffOn ℝ ∞ A V) (hd : 0 < (fderiv ℝ A p).det) :
    IsRegularAt (f ∘ A) p := by
  have hs : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ A q :=
    mem_of_superset (interior_mem_nhds.2 hV) fun q hq =>
      (hA.contDiffAt (mem_interior_iff_mem_nhds.1 hq)).contMDiffAt
  have ho := Manifold.Orientation.preservesAt_ofModel_of_det_pos couponOrientation hd
  exact ⟨IsLocalDiffeomorphAt.comp (hf := ho.isLocalDiffeomorphAt
    BoundarylessManifold.isInteriorPoint hs) (hg := h.1),
    h.2.comp ho (h.1.contMDiffAt.mdifferentiableAt (by simp))
      (hs.self_of_nhds.mdifferentiableAt (by simp))⟩

/-- The change between two regular maps preserves the orientation. -/
theorem IsRegularAt.exists_change (hf : IsRegularAt f (A p)) (hg : IsRegularAt g p)
    (hA : ContinuousAt A p) (h : ∀ᶠ q in 𝓝 p, f (A q) = g q) :
    ∃ V ∈ 𝓝 p, ContDiffOn ℝ ∞ A V ∧ 0 < (fderiv ℝ A p).det := by
  obtain ⟨Φ, hΦ, hfΦ⟩ := hf.1
  obtain ⟨Ψ, hΨ, hgΨ⟩ := hg.1
  have hV : {q | A q ∈ Φ.source ∧ q ∈ Ψ.source ∧ f (A q) = g q} ∈ 𝓝 p :=
    (hA.eventually (Φ.open_source.mem_nhds hΦ)).and
      ((show ∀ᶠ q in 𝓝 p, q ∈ Ψ.source from Ψ.open_source.mem_nhds hΨ).and h)
  have hs : ContDiffOn ℝ ∞ A {q | A q ∈ Φ.source ∧ q ∈ Ψ.source ∧ f (A q) = g q} := by
    refine contMDiffOn_iff_contDiffOn.1 ((Φ.contMDiffOn_invFun.comp
      (Ψ.contMDiffOn_toFun.mono fun q hq => hq.2.1) fun q hq => ?_).congr fun q hq => ?_)
    · show Ψ q ∈ Φ.target
      rw [← hgΨ hq.2.1, ← hq.2.2, hfΦ hq.1]
      exact Φ.map_source hq.1
    · show A q = Φ.symm (Ψ q)
      rw [← hgΨ hq.2.1, ← hq.2.2, hfΦ hq.1]
      exact (Φ.left_inv hq.1).symm
  have hd : DifferentiableAt ℝ A p := (hs.contDiffAt hV).differentiableAt (by simp)
  refine ⟨_, hV, hs, ?_⟩
  obtain ⟨a, ha, hao⟩ := Manifold.Orientation.PreservesAt.of_comp_left hf.2
    (hg.2.congr_of_eventuallyEq (h.mono fun _ h => h.symm))
      (hf.1.contMDiffAt.mdifferentiableAt (by simp)) hd.mdifferentiableAt
  let a' : (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ := a
  have h₁ : (a' : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = fderiv ℝ A p := LinearMap.ext fun v => by
    rw [← mfderiv_eq_fderiv]
    exact ha v
  rw [ContinuousLinearMap.det, ← h₁]
  exact (Orientation.map_eq_iff_det_pos couponOrientation a' (Fintype.card_fin _)).1
    ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hao)

/-- **The box `g` runs along the box `f`**: a point of `g` at the height `t` is at the height `h t`
of `f`, where `g` may be narrower and has the depth `v t`. -/
structure RunsAlong (f g : ℝ × ℝ × ℝ → W.W) (h v : ℝ → ℝ) : Prop where
  strictMonoOn : StrictMonoOn h (Icc 0 1)
  mapsTo : MapsTo h (Icc 0 1) (Icc 0 1)
  exists_width : ∀ p ∈ box, ∃ w ∈ Ioc (0 : ℝ) 1,
    g p = f (1 / 2 + w * (p.1 - 1 / 2), h p.2.1, v p.2.1 * p.2.2)

/-- The determinant of the derivative of a change of coordinates in which the heights and the depth
depend on the height only. -/
theorem det_eq_of_box {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {h v : ℝ → ℝ} (hp : p ∈ box)
    (hA : HasFDerivAt A L p) (hh : DifferentiableAt ℝ h p.2.1) (hv : DifferentiableAt ℝ v p.2.1)
    (hb : ∀ q ∈ box, (A q).2 = (h q.2.1, v q.2.1 * q.2.2)) :
    L.det = (L (1, 0, 0)).1 * deriv h p.2.1 * v p.2.1 := by
  have hu : UniqueDiffWithinAt ℝ box p := (uniqueDiffOn_Icc zero_lt_one).prod
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) p hp
  have h₁ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1) ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h₂ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h₃ := (HasDerivAt.comp_hasFDerivAt (h₂ := h) p hh.hasDerivAt h₁).prodMk
    ((HasDerivAt.comp_hasFDerivAt (h₂ := v) p hv.hasDerivAt h₁).mul h₂)
  have e : ∀ u, (L u).2 = (deriv h p.2.1 * u.2.1,
      v p.2.1 * u.2.2 + p.2.2 * deriv v p.2.1 * u.2.1) := fun u =>
    (DFunLike.congr_fun (hu.eq hA.snd.hasFDerivWithinAt (h₃.hasFDerivWithinAt.congr hb (hb p hp)))
      u).trans (by simp [mul_assoc])
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord),
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceCoord, e]

namespace RunsAlong

variable {h v : ℝ → ℝ} (H : RunsAlong f g h v)

include H

theorem mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : h t ∈ Ioo (0 : ℝ) 1 := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have ht' := Ioo_subset_Icc_self ht
  exact ⟨(H.mapsTo h₀).1.trans_lt (H.strictMonoOn h₀ ht' ht.1),
    (H.strictMonoOn ht' h₁ ht.2).trans_le (H.mapsTo h₁).2⟩

/-- **The coordinates of a box** in a box along which it runs. -/
theorem exists_coord (hf : IsThick W F f) (hg : IsThick W F' g) (hv : ContDiff ℝ ∞ v)
    (hv' : ∀ t, v t ∈ Ioc (0 : ℝ) 1) :
    ∃ A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContinuousOn A box ∧ (∀ p ∈ box, f (A p) = g p ∧
      ∃ w ∈ Ioc (0 : ℝ) 1, A p = (1 / 2 + w * (p.1 - 1 / 2), h p.2.1, v p.2.1 * p.2.2)) ∧
      (∀ p ∈ box, p.2.1 ∈ Ioo (0 : ℝ) 1 → (∀ᶠ q in 𝓝 p, f (A q) = g q) ∧
        (∃ V ∈ 𝓝 p, ContDiffOn ℝ ∞ A V) ∧ 0 < (fderiv ℝ A p (1, 0, 0)).1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ h t ∧ 0 < deriv h t := by
  obtain ⟨χ⟩ := nonempty_thickChart hf
  obtain ⟨ηf, hηf, -, hfr⟩ := exists_isRegularAt hf
  obtain ⟨ηg, hηg, -, hgr⟩ := exists_isRegularAt hg
  set A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := χ.inv ∘ g
  have hA : ∀ p ∈ box, f (A p) = g p ∧ A p ∈ box ∧
      ∃ w ∈ Ioc (0 : ℝ) 1, A p = (1 / 2 + w * (p.1 - 1 / 2), h p.2.1, v p.2.1 * p.2.2) := by
    intro p hp
    obtain ⟨w, hw, hgp⟩ := H.exists_width p hp
    obtain ⟨hv₀, hv₁⟩ := hv' p.2.1
    have hq : ((1 / 2 + w * (p.1 - 1 / 2), h p.2.1, v p.2.1 * p.2.2) : ℝ × ℝ × ℝ) ∈ box := by
      obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hp
      exact ⟨⟨by nlinarith [hw.1, hw.2], by nlinarith [hw.1, hw.2]⟩, H.mapsTo h₃,
        by simp only; nlinarith, by simp only; nlinarith⟩
    have h₁ : A p = (1 / 2 + w * (p.1 - 1 / 2), h p.2.1, v p.2.1 * p.2.2) := by
      simp only [A, Function.comp_apply]
      rw [hgp, χ.inv_apply _ ⟨χ.box_subset hq, box_subset_within F hq⟩]
    exact ⟨by rw [h₁, hgp], by rwa [h₁], w, hw, h₁⟩
  have hm : ∀ p ∈ box, g p ∈ f '' (χ.dom ∩ within F) := fun p hp =>
    ⟨_, ⟨χ.box_subset (hA p hp).2.1, box_subset_within F (hA p hp).2.1⟩, (hA p hp).1⟩
  have hd : ∀ p ∈ box, p.2.1 ∈ Ioo (0 : ℝ) 1 → (∀ᶠ q in 𝓝 p, f (A q) = g q) ∧
      ∃ V ∈ 𝓝 p, ContDiffOn ℝ ∞ A V ∧ 0 < (fderiv ℝ A p).det := by
    intro p hp ht
    obtain ⟨h₁, h₂, w, hw, h₃⟩ := hA p hp
    have h₄ : (A p).2.1 ∈ Ioo (0 : ℝ) 1 := by
      rw [h₃]
      exact H.mem_Ioo ht
    have hgp : IsRegularAt g p := hgr p ⟨⟨hp.1, trivial, hp.2.2⟩, ⟨by linarith [ht.1],
      by linarith [ht.2]⟩, fun _ => ht.1, fun _ => ht.2⟩
    have hfp : IsRegularAt f (A p) := hfr _ ⟨⟨h₂.1, trivial, h₂.2.2⟩, ⟨by linarith [h₄.1],
      by linarith [h₄.2]⟩, fun _ => h₄.1, fun _ => h₄.2⟩
    have hgc : ContinuousAt g p := hgp.1.contMDiffAt.continuousAt
    have h₅ : ∀ᶠ q in 𝓝 p, f (A q) = g q := by
      filter_upwards [hgc.eventually (χ.isOpen_image.mem_nhds (hm p hp))] with q ⟨r, hr, hrq⟩
      simp only [A, Function.comp_apply]
      rw [← hrq, χ.inv_apply r hr]
    exact ⟨h₅, hfp.exists_change hgp ((χ.continuousOn_inv.continuousAt
      (χ.isOpen_image.mem_nhds (hm p hp))).comp hgc) h₅⟩
  have hdA : ∀ p ∈ box, p.2.1 ∈ Ioo (0 : ℝ) 1 → HasFDerivAt A (fderiv ℝ A p) p :=
    fun p hp ht => by
      obtain ⟨-, V, hV, hs, -⟩ := hd p hp ht
      exact ((hs.contDiffAt hV).differentiableAt (by simp)).hasFDerivAt
  -- the heights
  have hh : ∀ t ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ h t := fun t ht => by
    have hb : ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box :=
      ⟨by norm_num, Ioo_subset_Icc_self ht, by norm_num⟩
    obtain ⟨-, V, hV, hs, -⟩ := hd _ hb ht
    have hl : ContDiff ℝ ∞ fun t : ℝ => ((1 / 2, t, 0) : ℝ × ℝ × ℝ) :=
      contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
    refine ((contDiff_fst.comp contDiff_snd).contDiffAt.comp t
      ((hs.contDiffAt hV).comp t hl.contDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with t ht
    obtain ⟨-, -, w, -, h₁⟩ := hA (1 / 2, t, 0) ⟨by norm_num, Ioo_subset_Icc_self ht, by norm_num⟩
    exact (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h₁).symm
  have hk : ∀ p ∈ box, p.2.1 ∈ Ioo (0 : ℝ) 1 →
      0 < (fderiv ℝ A p (1, 0, 0)).1 ∧ 0 < deriv h p.2.1 := by
    intro p hp ht
    obtain ⟨-, V, hV, hs, hd⟩ := hd p hp ht
    rw [det_eq_of_box hp (hdA p hp ht) ((hh _ ht).differentiableAt (by simp))
      (hv.differentiable (by simp) _) fun q hq => by
        obtain ⟨-, -, w, -, h₁⟩ := hA q hq
        exact congrArg Prod.snd h₁] at hd
    have h₅ : 0 ≤ deriv h p.2.1 := by
      rw [← ((hh _ ht).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one _ hp.2.1)]
      exact H.strictMonoOn.monotoneOn.derivWithin_nonneg
    have h₆ : 0 < (fderiv ℝ A p (1, 0, 0)).1 * deriv h p.2.1 :=
      pos_of_mul_pos_left hd (hv' _).1.le
    have h₇ : 0 < deriv h p.2.1 := h₅.lt_of_ne' fun h => by simp [h] at h₆
    exact ⟨pos_of_mul_pos_left h₆ h₅, h₇⟩
  refine ⟨A, χ.continuousOn_inv.comp ?_ hm, fun p hp => ⟨(hA p hp).1, (hA p hp).2.2⟩,
    fun p hp ht => ⟨(hd p hp ht).1, ?_, (hk p hp ht).1⟩, fun t ht => ⟨hh t ht, ?_⟩⟩
  · obtain ⟨U, -, hU, hs, -⟩ := hg
    exact hs.continuousOn.mono fun p hp => ⟨hU hp, box_subset_within _ hp⟩
  · obtain ⟨-, V, hV, hs, -⟩ := hd p hp ht
    exact ⟨V, hV, hs⟩
  · exact (hk (1 / 2, t, 0) ⟨by norm_num, Ioo_subset_Icc_self ht, by norm_num⟩ ht).2

/-- The heights depend continuously on each other. -/
theorem continuousOn (hf : IsThick W F f) (hg : IsThick W F' g) (hv : ContDiff ℝ ∞ v)
    (hv' : ∀ t, v t ∈ Ioc (0 : ℝ) 1) : ContinuousOn h (Icc 0 1) := by
  obtain ⟨A, hAc, hA, -⟩ := H.exists_coord hf hg hv hv'
  refine (continuous_snd.fst.comp_continuousOn (hAc.comp (f := fun t : ℝ => (1 / 2, t, 0))
    (by fun_prop) fun t ht => ⟨by norm_num, ht, by norm_num⟩)).congr fun t ht => ?_
  obtain ⟨-, w, -, h₁⟩ := hA (1 / 2, t, 0) ⟨by norm_num, ht, by norm_num⟩
  exact (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h₁).symm

end RunsAlong

end FurtherTheorems.GraphHQFT

end
