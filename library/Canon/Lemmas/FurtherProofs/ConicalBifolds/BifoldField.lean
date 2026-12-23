/-
Radial data for a bifold in normal coordinates along its seams.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoldedBifold
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoldedForms
import Canon.Lemmas.FurtherProofs.ConicalBifolds.SeamFrames

/-!
# Radial data for a bifold

Along the seams of a foam a bifold in normal coordinates is a quotient by sign changes in the
standard coordinates of suitable radial data.  Such data are convex with coefficients that are
functions of the bifold, so they exist near compact sets.

## Main definition

* `FoamBifolds.IsFoldedData`: radial data in whose coordinates a bifold is a quotient.

## Main results

* `FoamBifolds.IsFoldedData.convex`: such data are convex.
* `FoamBifolds.exists_isRadialData_isFoldedAt`: they exist and may be prescribed near a closed set.
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb GaugeAnalysis.WebAtlas

set_option maxSynthPendingDepth 3

noncomputable section

namespace FoamBifolds

variable {S Z K C : Set SpaceTime} {A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S} {z : SpaceTime}
  {E E' : SpaceTime → SpaceTime} {G G' : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ}
  {ψ : SpaceTime → SpaceTime} {m : ℝ → Fin 3 → Space}

/-- A bifold is a quotient by sign changes also at the points of the seam near by. -/
theorem IsFoldedAt.translate (h : IsFoldedAt A ψ m) : ∀ᶠ s in 𝓝 (0 : ℝ),
    IsFoldedAt A (fun q => ψ (q + (s, 0))) fun t => m (t + s) := by
  obtain ⟨i, φ, hi, hφ, hc⟩ := h
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  have hq (s : ℝ) : Tendsto (fun q : SpaceTime => q + (s, 0)) (𝓝 0) (𝓝 (s, 0)) :=
    (continuous_id.add continuous_const).tendsto' _ _ (zero_add _)
  filter_upwards [hs.eventually (hφ.contMDiffAt.continuousAt.eventually
    ((A.isOpen_domain i).mem_nhds hi)), hs.eventually (isLocalDiffeomorphAt_eventually hφ),
    hs.eventually hc.eventually_nhds] with s h1 h2 h3
  refine ⟨i, fun q => φ (q + (s, 0)), (congrArg φ (zero_add _)).symm ▸ h1, ?_, ?_⟩
  · let τ : SpaceTime ≃ₘ^∞⟮𝓘(ℝ, SpaceTime), 𝓘(ℝ, SpaceTime)⟯ SpaceTime :=
      ⟨Equiv.addRight ((s, 0) : SpaceTime), (contDiff_id.add contDiff_const).contMDiff,
        (contDiff_id.add contDiff_const).contMDiff⟩
    refine (τ.isLocalDiffeomorph 0).comp (g := φ) _ _ ?_
    rwa [show τ 0 = (s, 0) from zero_add _]
  · filter_upwards [(hq s).eventually h3] with q h4
    refine h4.trans (congrArg ψ (Prod.ext rfl ?_))
    simp

/-- Coordinates of a seam are the standard coordinates of radial data. -/
theorem IsSeamFrame.exists_isNormalFrame (h : IsSeamFrame S Z ψ m) :
    ∃ E G, IsRadialData S Z E G (ψ 0) ∧ IsNormalFrame S Z E G ψ m := by
  obtain ⟨k, hk, hk0⟩ := exists_inverse_of_isLocalDiffeomorphAt h.isLocalDiffeomorphAt
  let B (p : SpaceTime) : SpaceTime →L[ℝ] Space := .snd ℝ ℝ Space ∘L fderiv ℝ k p
  let E (p : SpaceTime) : SpaceTime := fderiv ℝ ψ (k p) (0, (k p).2)
  let G (p : SpaceTime) : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ := (innerSL ℝ).bilinearComp (B p) (B p)
  have hm := h.isLocalDiffeomorphAt.map_nhds_eq'
  have hk1 : ∀ᶠ q in 𝓝 0, (ContDiffAt ℝ ∞ ψ q ∧ ContDiffAt ℝ ∞ k (ψ q) ∧ k (ψ q) = q ∧
      ∀ v, fderiv ℝ k (ψ q) (fderiv ℝ ψ q v) = v) ∧ ∀ v, fderiv ℝ ψ q (fderiv ℝ k (ψ q) v) = v := by
    filter_upwards [hk, h.isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually
      hk0.eventually_nhds] with q h1 h2
    refine ⟨h1, fun v => ?_⟩
    have h3 := fderiv_fderiv_of_eventually_eq (k := ψ) (h1.2.1.differentiableAt (by simp))
      (by rw [h1.2.2.1]; exact h1.1.differentiableAt (by simp)) h2 v
    rwa [h1.2.2.1] at h3
  refine ⟨E, G, ⟨?_, ?_, ?_, ?_⟩, h, ?_, ?_⟩
  · rw [← hm, eventually_map]
    filter_upwards [hk1] with q ⟨⟨h1, h2, h3, _⟩, _⟩
    have h4 : ContDiffAt ℝ ∞ ψ (k (ψ q)) := h3.symm ▸ h1
    exact ⟨((h4.fderiv_right (by simp)).comp _ h2).clm_apply (contDiffAt_const.prodMk h2.snd),
      contDiffAt_bilinearComp contDiffAt_const
        (contDiffAt_const.clm_comp (h2.fderiv_right (by simp)))⟩
  · rw [← hm, eventually_map]
    filter_upwards [hk1, h.mem_iff.eventually_nhds] with q ⟨⟨h1, h2, h3, _⟩, h4⟩ h5 h6
    have hq := h5.self_of_nhds.2.1 h6
    refine ⟨by simp [E, h3, hq, Prod.mk_zero_zero], fun v => ?_⟩
    have h7 := (h2.differentiableAt (by simp)).hasFDerivAt
    have h8 : ContDiffAt ℝ ∞ ψ (k (ψ q)) := h3.symm ▸ h1
    have h9 := (((h8.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.comp
      (ψ q) h7).clm_apply ((hasFDerivAt_const (0 : ℝ) (ψ q)).prodMk (hasFDerivAt_snd.comp (ψ q) h7))
    have h10 : fderiv ℝ E (ψ q) v - v =
        fderiv ℝ ψ q ((0, (fderiv ℝ k (ψ q) v).2) - fderiv ℝ k (ψ q) v) := by
      rw [map_sub, h4]
      refine congrArg (· - v) ((DFunLike.congr_fun h9.fderiv v).trans ?_)
      simp [h3, hq, Prod.mk_zero_zero]
    rw [h10]
    exact ((isTangentAt_line_iff hq).2 (sub_self _)).map h1 (h5.mono fun x hx => hx.2.2)
  · rw [← hm, eventually_map]
    filter_upwards [hk1, h.mem_iff.eventually_nhds] with q ⟨⟨h1, _, h3, _⟩, _⟩ h5 h6
    obtain ⟨i, t, ht, hi⟩ := h5.self_of_nhds.1.1 h6
    have h7 : HasDerivAt (fun u : ℝ => q + u • ((0 : ℝ), q.2)) (0, q.2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), q.2)).const_add q
    have h8 := IsTangentAt.of_hasDerivAt (S := {q | q.2 ∈ rays (m q.1)}) h7 (by
      filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by simp)] with u hu
      exact ⟨i, (1 + u) * t, mul_nonneg (by linarith) ht, by simp [hi, add_smul, mul_smul]⟩)
    simp only [zero_smul, add_zero] at h8
    have h9 := h8.map (S' := S) h1 (h5.mono fun x hx => hx.1.2)
    rwa [show fderiv ℝ ψ q (0, q.2) = E (ψ q) by simp only [E, h3]] at h9
  · rw [← hm, eventually_map]
    filter_upwards [hk1, h.mem_iff.eventually_nhds, hk1.eventually_nhds,
      isLocalDiffeomorphAt_eventually h.isLocalDiffeomorphAt]
      with q ⟨⟨h1, h2, h3, _⟩, h4⟩ h5 h6 h7 h8
    have hq := h5.self_of_nhds.2.1 h8
    refine ⟨fun v w => real_inner_comm (B (ψ q) w) (B (ψ q) v), fun v =>
      ⟨real_inner_self_nonneg (x := B (ψ q) v), (inner_self_eq_zero (𝕜 := ℝ)
        (x := B (ψ q) v)).trans ⟨fun h9 => ?_, fun h9 => ?_⟩⟩⟩
    · rw [← h4 v]
      exact ((isTangentAt_line_iff hq).2 h9).map h1 (h5.mono fun x hx => hx.2.2)
    · have h10 := h9.map (S' := {q : SpaceTime | q.2 = 0}) h2 (by
        rw [← h7.map_nhds_eq', eventually_map]
        filter_upwards [h5, h6] with x h11 h12 h13
        rw [h12.1.2.2.1]
        exact h11.2.1 h13)
      rw [h3] at h10
      exact (isTangentAt_line_iff hq).1 h10
  · filter_upwards [hk1] with q hq
    simp only [E, hq.1.2.2.1]
  · have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
      (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
    filter_upwards [hs.eventually hk1] with s hs v w
    have h1 (v : Space) : B (ψ (s, 0)) (fderiv ℝ ψ (s, 0) (0, v)) = v :=
      congrArg Prod.snd (hs.1.2.2.2 (0, v))
    exact congrArg₂ (fun v w : Space => ⟪v, w⟫) (h1 v) (h1 w)

/-- The radial data `E` and `G` are standard in some coordinates at `z` in which the bifold is a
quotient by sign changes. -/
def IsFoldedData (A : BifoldAtlas 4 𝓘(ℝ, SpaceTime) SpaceTime S) (Z : Set SpaceTime)
    (E : SpaceTime → SpaceTime) (G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ)
    (z : SpaceTime) : Prop :=
  IsRadialData S Z E G z ∧ ∃ ψ m, ψ 0 = z ∧ IsNormalFrame S Z E G ψ m ∧ IsFoldedAt A ψ m

namespace IsFoldedData

/-- Such data are such data at the points of the seam near by. -/
theorem eventually (h : IsFoldedData A Z E G z) : ∀ᶠ p in 𝓝 z, p ∈ Z → IsFoldedData A Z E G p := by
  obtain ⟨h1, ψ, m, rfl, hψ, hA⟩ := h
  obtain ⟨k, hk, hk0⟩ := exists_inverse_of_isLocalDiffeomorphAt hψ.isLocalDiffeomorphAt
  have hkt : Tendsto k (𝓝 (ψ 0)) (𝓝 0) := by
    have h2 := hk.self_of_nhds.2.1.continuousAt.tendsto
    rwa [hk.self_of_nhds.2.2.1] at h2
  filter_upwards [h1.eventually, ((continuous_fst.tendsto (0 : SpaceTime)).comp hkt).eventually
    (hψ.translate.and hA.translate), hk0, hkt.eventually hψ.mem_iff] with p h3 ⟨h4, h5⟩ h6 h7 hp
  refine ⟨h3, _, _, ?_, h4, h5⟩
  rw [h6] at h7
  refine Eq.trans (congrArg ψ ?_) h6
  exact (zero_add _).trans (Prod.ext rfl (h7.2.1 hp).symm)

/-- Such data are only seen near the point. -/
theorem congr (h : IsFoldedData A Z E G z) (hE : ∀ᶠ p in 𝓝 z, E' p = E p ∧ G' p = G p) :
    IsFoldedData A Z E' G' z := by
  obtain ⟨h1, ψ, m, rfl, hψ, hA⟩ := h
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  have h2 := hψ.isLocalDiffeomorphAt.contMDiffAt.continuousAt.eventually hE
  refine ⟨h1.congr hE, ψ, m, rfl, ⟨hψ.toIsSeamFrame, ?_, ?_⟩, hA⟩
  · filter_upwards [h2, hψ.radial] with q h3 h4 using h3.1.trans h4
  · filter_upwards [hs.eventually h2, hψ.inner] with s h3 h4
    rwa [h3.2]

/-- **Such data are convex**, also with coefficients which only depend on the first coordinate of
some coordinates in which the bifold is a quotient. -/
theorem convex (h : IsFoldedData A Z E G (ψ 0)) (h' : IsFoldedData A Z E' G' (ψ 0))
    (hψ : IsSeamFrame S Z ψ m) (hA : IsFoldedAt A ψ m) {β : SpaceTime → ℝ} {b : ℝ → ℝ}
    (hb : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ b s ∧ b s ∈ Icc (0 : ℝ) 1)
    (hβ : ∀ᶠ q in 𝓝 0, β (ψ q) = b q.1) : IsFoldedData A Z (fun p => E p + β p • (E' p - E p))
      (fun p => G p + β p • (G' p - G p)) (ψ 0) := by
  obtain ⟨h1, ψ₁, m₁, h0₁, hψ₁, hA₁⟩ := h
  obtain ⟨h2, ψ₂, m₂, h0₂, hψ₂, hA₂⟩ := h'
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  have ht : Tendsto (fun q : SpaceTime => q.1) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
  obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt hψ.isLocalDiffeomorphAt
  have h3 := h1.convex h2 (β := β) (by
    rw [← hψ.isLocalDiffeomorphAt.map_nhds_eq', eventually_map]
    filter_upwards [hk.eventually_nhds, hβ.eventually_nhds, ht.eventually hb,
      isLocalDiffeomorphAt_eventually hψ.isLocalDiffeomorphAt] with q h3 h4 h5 h6
    refine ⟨?_, h4.self_of_nhds ▸ h5.2⟩
    have h7 : ContDiffAt ℝ ∞ (fun p => b (k p).1) (ψ q) :=
      ContDiffAt.comp (f := fun p => (k p).1) (ψ q)
        (by rw [h3.self_of_nhds.2.2.1]; exact h5.1) h3.self_of_nhds.2.1.fst
    refine h7.congr_of_eventuallyEq ?_
    rw [EventuallyEq, ← h6.map_nhds_eq', eventually_map]
    filter_upwards [h3, h4] with x h8 h9
    rw [h8.2.2.1, h9])
  obtain ⟨i, φ, hi, hφ, hc⟩ := id hA
  obtain ⟨κ, hκ, -⟩ := exists_inverse_of_isLocalDiffeomorphAt hφ
  have hiz : A.chart i (φ 0) = ψ 0 := hc.self_of_nhds.trans seamChart_zero
  obtain ⟨F₁, hF₁⟩ := (h0₁ ▸ hψ₁.isLiftedAt hA₁).exists_field hi hiz
  obtain ⟨F₂, hF₂⟩ := (h0₂ ▸ hψ₂.isLiftedAt hA₂).exists_field hi hiz
  refine ⟨h3, hA.exists_isNormalFrame hψ h3 ⟨i, fun y => F₁ y + b (κ y).1 • (F₂ y - F₁ y), φ 0, hi,
    hiz, ?_⟩ ?_⟩
  · have h4 := hφ.contMDiffAt.continuousAt
    rw [← hφ.map_nhds_eq', eventually_map]
    filter_upwards [h4.eventually hF₁, h4.eventually hF₂, hκ, hc, ht.eventually hb,
      (tendsto_seamChart hψ.directions).eventually hβ] with q h5 h6 h7 h8 h9 h10
    have h11 : ContDiffAt ℝ ∞ (fun y => b (κ y).1) (φ q) :=
      ContDiffAt.comp (f := fun y => (κ y).1) (φ q) (by rw [h7.2.2.1]; exact h9.1) h7.2.1.fst
    refine ⟨h5.1.add (h11.smul (h6.1.sub h5.1)), fun h12 => ?_⟩
    have h13 : β (A.chart i (φ q)) = b q.1 := by rw [h8]; exact h10
    rw [map_add, map_smul, map_sub, h5.2 h12, h6.2 h12, h7.2.2.1, h13]
  · filter_upwards [hA.eventually_exists_inner hψ hA₁ hψ₁ h1 h0₁.symm,
      hA.eventually_exists_inner hψ hA₂ hψ₂ h2 h0₂.symm, hb, hs.eventually hβ]
      with s ⟨c₁, hc₁, h4⟩ ⟨c₂, hc₂, h5⟩ h6 h7
    refine ⟨c₁ + b s * (c₂ - c₁), ?_, fun v w => ?_⟩
    · nlinarith [h6.2.1, h6.2.2, mul_nonneg h6.2.1 hc₂.le, mul_nonneg (sub_nonneg.2 h6.2.2) hc₁.le]
    · simp [h4, h5, h7]
      ring

end IsFoldedData

/-- Functions which are one near a point of a seam and vanish away from it along the seam, and which
only depend on the first coordinate of coordinates in which the bifold is a quotient. -/
theorem exists_bump (hψ : IsSeamFrame S Z ψ m) (hA : IsFoldedAt A ψ m) {U : Set SpaceTime}
    (hU : U ∈ 𝓝 (ψ 0)) : ∃ β : SpaceTime → ℝ, (∀ᶠ p in 𝓝 (ψ 0), β p = 1) ∧
      ∀ p ∈ Z, (∀ᶠ x in 𝓝 p, β x = 0) ∨ p ∈ U ∧ ∃ (ψ' : SpaceTime → SpaceTime) (m' : _)
        (b : ℝ → ℝ), ψ' 0 = p ∧ IsSeamFrame S Z ψ' m' ∧ IsFoldedAt A ψ' m' ∧
          (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ b s ∧ b s ∈ Icc (0 : ℝ) 1) ∧
            ∀ᶠ q in 𝓝 0, β (ψ' q) = b q.1 := by
  classical
  obtain ⟨k, hk, -⟩ := exists_inverse_of_isLocalDiffeomorphAt hψ.isLocalDiffeomorphAt
  obtain ⟨E, G, -, hN⟩ := hψ.exists_isNormalFrame
  have hψc := hψ.isLocalDiffeomorphAt.contMDiffAt.continuousAt
  obtain ⟨δ, hδ, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hk.and (hψ.mem_iff.and
    ((hψc.eventually hU).and ((continuous_fst.tendsto (0 : SpaceTime)).eventually
      (hN.translate.and hA.translate)))))
  have hB' {q : SpaceTime} (hq : q ∈ Metric.ball 0 δ) := hB (Metric.ball_subset_closedBall hq)
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  let β (p : SpaceTime) : ℝ := if p ∈ ψ '' Metric.ball 0 δ then b (k p).1 else 0
  have hβ {q : SpaceTime} (hq : q ∈ Metric.ball 0 δ) : β (ψ q) = b q.1 := by
    simp only [β, if_pos (mem_image_of_mem ψ hq), (hB' hq).1.2.2.1]
  have hC : IsCompact (ψ '' (Metric.closedBall 0 δ ∩ {q | |q.1| ≤ δ / 2})) := by
    refine ((isCompact_closedBall (0 : SpaceTime) δ).inter_right (isClosed_le (by fun_prop)
      continuous_const)).image_of_continuousOn fun q hq => ?_
    exact (hB hq.1).1.1.continuousAt.continuousWithinAt
  refine ⟨β, ?_, fun p hp => ?_⟩
  · rw [← hψ.isLocalDiffeomorphAt.map_nhds_eq', eventually_map]
    have h1 : Continuous fun q : SpaceTime => |q.1| := by fun_prop
    filter_upwards [Metric.ball_mem_nhds (0 : SpaceTime) hδ,
      (h1.tendsto 0).eventually_le_const (u := δ / 4) (by simpa)] with q h2 h3
    rw [hβ h2, b.one_of_mem_closedBall (by simpa using h3)]
  by_cases h1 : p ∈ ψ '' Metric.ball 0 δ
  · obtain ⟨q, hq, rfl⟩ := h1
    obtain ⟨-, h2, h3, h4, h5⟩ := hB' hq
    have hq0 : (q.1, 0) = q := Prod.ext rfl (h2.2.1 hp).symm
    refine .inr ⟨h3, _, _, fun s => b (s + q.1), ?_, h4.toIsSeamFrame, h5,
      .of_forall fun s => ?_, ?_⟩
    · exact congrArg ψ ((zero_add _).trans hq0)
    · exact ⟨b.contDiffAt.comp s (by fun_prop), b.nonneg, b.le_one⟩
    · have h6 : Tendsto (fun x : SpaceTime => x + (q.1, 0)) (𝓝 0) (𝓝 q) :=
        (continuous_id.add continuous_const).tendsto' _ _ ((zero_add _).trans hq0)
      filter_upwards [h6.eventually (Metric.isOpen_ball.mem_nhds hq)] with x hx
      exact hβ hx
  · left
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds (by
      rintro ⟨q, ⟨h2, h3⟩, rfl⟩
      refine h1 ⟨q, ?_, rfl⟩
      rw [mem_ball_zero_iff, Prod.norm_def, (hB h2).2.1.2.1 hp]
      exact max_lt (lt_of_le_of_lt h3 (by linarith)) (by simpa))] with x hx
    by_cases h2 : x ∈ ψ '' Metric.ball 0 δ
    · obtain ⟨q, hq, rfl⟩ := h2
      rw [hβ hq]
      refine b.zero_of_le_dist (le_of_not_ge fun h3 => hx
        ⟨q, ⟨Metric.ball_subset_closedBall hq, ?_⟩, rfl⟩)
      simpa using h3
    · exact if_neg h2

/-- **Radial data for a bifold in normal coordinates along its seams**, near a compact set.  They
may be prescribed near a closed set. -/
theorem exists_isRadialData_isFoldedAt (hZ : IsClosed Z) (hK : IsCompact K) (hC : IsClosed C)
    (hs : ∀ z ∈ Z ∩ K, IsSeamAt S Z z)
    (hA : ∀ z ∈ Z ∩ K, ∀ᶠ p in 𝓝 z, p ∈ S → A.IsConicalAt p)
    (hAC : ∀ z ∈ Z ∩ K ∩ C, IsRadialData S Z E G z ∧
      ∃ ψ m, ψ 0 = z ∧ IsNormalFrame S Z E G ψ m ∧ IsFoldedAt A ψ m) :
    ∃ E' G', (∀ z ∈ Z ∩ K, IsRadialData S Z E' G' z ∧
        ∃ ψ m, ψ 0 = z ∧ IsNormalFrame S Z E' G' ψ m ∧ IsFoldedAt A ψ m) ∧
      ∀ z ∈ Z ∩ K ∩ C, ∀ᶠ p in 𝓝 z, E' p = E p ∧ G' p = G p := by
  let R (E₁ : SpaceTime → SpaceTime) (G₁ : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) :=
    (∀ z ∈ Z ∩ K, IsFoldedData A Z E G z → IsFoldedData A Z E₁ G₁ z) ∧
      ∀ z ∈ Z ∩ K ∩ C, ∀ᶠ p in 𝓝 z, E₁ p = E p ∧ G₁ p = G p
  have key : ∀ E₁ G₁, R E₁ G₁ → ∃ E₂ G₂, R E₂ G₂ ∧
      ∀ z ∈ Z ∩ K, z ∈ Z ∩ K ∨ IsFoldedData A Z E₁ G₁ z → IsFoldedData A Z E₂ G₂ z := by
    refine (hK.inter_left hZ).induction_on (p := fun T => ∀ E₁ G₁, R E₁ G₁ → ∃ E₂ G₂, R E₂ G₂ ∧
      ∀ z ∈ Z ∩ K, z ∈ T ∨ IsFoldedData A Z E₁ G₁ z → IsFoldedData A Z E₂ G₂ z) ?_ ?_ ?_ ?_
    · exact fun E₁ G₁ h1 => ⟨E₁, G₁, h1, fun z hz h2 => h2.resolve_left (notMem_empty z)⟩
    · intro T T' hT hT' E₁ G₁ h1
      obtain ⟨E₂, G₂, h2, h3⟩ := hT' E₁ G₁ h1
      exact ⟨E₂, G₂, h2, fun z hz h4 => h3 z hz (h4.imp_left fun h => hT h)⟩
    · intro T T' hT hT' E₁ G₁ h1
      obtain ⟨E₂, G₂, h2, h3⟩ := hT E₁ G₁ h1
      obtain ⟨E₃, G₃, h4, h5⟩ := hT' E₂ G₂ h2
      refine ⟨E₃, G₃, h4, fun z hz h6 => h5 z hz ?_⟩
      obtain (h6 | h6) | h6 := h6
      exacts [.inr (h3 z hz (.inl h6)), .inl h6, .inr (h3 z hz (.inr h6))]
    · intro z hz
      by_cases hzC : z ∈ C
      · have h1 : IsFoldedData A Z E G z := hAC z ⟨hz, hzC⟩
        refine ⟨_, nhdsWithin_le_nhds h1.eventually, fun E₁ G₁ h2 => ⟨E₁, G₁, h2, ?_⟩⟩
        exact fun p hp h3 => h3.elim (fun h4 => h2.1 p hp (h4 hp.1)) id
      obtain ⟨ψ, m, rfl, hψ, hAψ⟩ := exists_isFoldedAt (hs z hz)
        ((hA z hz).self_of_nhds (hs z hz).mem)
      obtain ⟨E', G', hE', hN⟩ := hψ.exists_isNormalFrame
      have h' : IsFoldedData A Z E' G' (ψ 0) := ⟨hE', ψ, m, rfl, hN, hAψ⟩
      obtain ⟨β, hβ1, hβ⟩ := exists_bump hψ hAψ
        (inter_mem h'.eventually (hC.isOpen_compl.mem_nhds hzC))
      refine ⟨_, nhdsWithin_le_nhds (inter_mem hβ1.eventually_nhds h'.eventually),
        fun E₁ G₁ h1 => ⟨fun p => E₁ p + β p • (E' p - E₁ p), fun p => G₁ p + β p • (G' p - G₁ p),
          ?_⟩⟩
      have h2 (p) (hp : p ∈ Z) (h : IsFoldedData A Z E₁ G₁ p) : IsFoldedData A Z
          (fun p => E₁ p + β p • (E' p - E₁ p)) (fun p => G₁ p + β p • (G' p - G₁ p)) p := by
        obtain h3 | ⟨h3, ψ', m', b, rfl, h4, h5, h6, h7⟩ := hβ p hp
        · exact h.congr (h3.mono fun x hx => by simp [hx])
        · exact h.convex (h3.1 hp) h4 h5 h6 h7
      refine ⟨⟨fun p hp h3 => h2 p hp.1 (h1.1 p hp h3), fun p hp => ?_⟩, fun p hp h3 => ?_⟩
      · filter_upwards [(hβ p hp.1.1).resolve_right fun h3 => h3.1.2 hp.2, h1.2 p hp] with x hx h3
        simpa [hx] using h3
      · refine h3.elim (fun h4 => ?_) (h2 p hp.1)
        exact (h4.2 hp.1).congr (h4.1.mono fun x hx => by simp [hx])
  obtain ⟨E₂, G₂, h1, h2⟩ := key E G ⟨fun z hz h => h, fun z hz => .of_forall fun p => ⟨rfl, rfl⟩⟩
  exact ⟨E₂, G₂, fun z hz => h2 z hz (.inl hz), h1.2⟩

end FoamBifolds
