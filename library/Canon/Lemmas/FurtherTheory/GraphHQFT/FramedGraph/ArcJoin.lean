/-
Joining boxes along an arc.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Along

/-!
# Joining boxes along an arc

Two boxes along the same curve, with the same framing on it, are joined to one box, which is the
first one before a given time and the second one after it.

## Main definitions

* `FurtherTheory.GraphHQFT.IsBoxAlong`: boxes along a curve.

## Main results

* `FurtherTheory.GraphHQFT.IsBoxAlong.exists_join`: joined boxes.
* `FurtherTheory.GraphHQFT.exists_join_ends`: a box with given ends.
-/

open Set Filter Topology RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.GraphHQFT

open FurtherTheorems.GraphHQFT (IsRegularAt)

variable {W : HQFT.Cobordism.{0} 2} {V : ∀ x : W.W, TangentSpace (𝓡∂ (2 + 1)) x} {γ : ℝ → W.W}
  {T T' : ℝ × ℝ × ℝ → W.W} {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {u : ℝ}

/-- Near the time `u` the middle line of the box `T` is the curve `γ`, and the derivative of the box
along its third coordinate is the field `V`. -/
structure IsBoxAlong (V : ∀ x : W.W, TangentSpace (𝓡∂ (2 + 1)) x) (γ : ℝ → W.W)
    (T : ℝ × ℝ × ℝ → W.W) (u : ℝ) : Prop where
  isRegularAt : IsRegularAt T (1 / 2, u, 0)
  apply_line : ∀ᶠ t in 𝓝 u, T (1 / 2, t, 0) = γ t
  framing : ∀ᶠ t in 𝓝 u, chartCoords (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (1 / 2, t, 0)
    (0, 0, 1)) = chartCoords (V (γ t))

theorem eventually_line {P : ℝ × ℝ × ℝ → Prop} (h : ∀ᶠ p in 𝓝 (1 / 2, u, 0), P p) :
    ∀ᶠ t in 𝓝 u, P (1 / 2, t, 0) :=
  ((by fun_prop : Continuous fun t : ℝ => ((1 / 2, t, 0) : ℝ × ℝ × ℝ)).tendsto u).eventually h

/-- Regularity is an open condition. -/
theorem eventually_isRegularAt {p : ℝ × ℝ × ℝ} (h : IsRegularAt T p) :
    ∀ᶠ q in 𝓝 p, IsRegularAt T q := by
  have ho := h.2.eventually (h.1.contMDiffAt.of_le (by simp))
  obtain ⟨Φ, hp, hΦ⟩ := h.1
  filter_upwards [Φ.open_source.mem_nhds hp, ho] with q hq hq' using ⟨⟨Φ, hq, hΦ⟩, hq'⟩

namespace IsBoxAlong

theorem eventually (h : IsBoxAlong V γ T u) : ∀ᶠ t in 𝓝 u, IsBoxAlong V γ T t := by
  filter_upwards [eventually_line (eventually_isRegularAt h.isRegularAt),
    h.apply_line.eventually_nhds, h.framing.eventually_nhds] with t h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

theorem congr (h : IsBoxAlong V γ T u) (e : T' =ᶠ[𝓝 (1 / 2, u, 0)] T) : IsBoxAlong V γ T' u := by
  refine ⟨h.isRegularAt.congr e, ?_, ?_⟩
  · filter_upwards [h.apply_line, eventually_line e] with t h₁ h₂ using h₂.trans h₁
  · filter_upwards [h.framing, eventually_line e.eventuallyEq_nhds] with t h₁ h₂
    rw [h₂.mfderiv_eq]
    exact h₁

/-- A change of coordinates that fixes the middle line and its framing. -/
theorem comp (h : IsBoxAlong V γ T u) {U : Set (ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 (1 / 2, u, 0))
    (hA : ContDiffOn ℝ ∞ A U) (hd : 0 < (fderiv ℝ A (1 / 2, u, 0)).det)
    (hl : ∀ᶠ t in 𝓝 u, A (1 / 2, t, 0) = (1 / 2, t, 0))
    (hf : ∀ᶠ t in 𝓝 u, fderiv ℝ A (1 / 2, t, 0) (0, 0, 1) = (0, 0, 1)) :
    IsBoxAlong V γ (T ∘ A) u := by
  have hu : A (1 / 2, u, 0) = (1 / 2, u, 0) := hl.self_of_nhds
  refine ⟨FurtherTheorems.GraphHQFT.IsRegularAt.comp_of_mem_nhds (by rw [hu]; exact h.isRegularAt)
    hU hA hd, ?_, ?_⟩
  · filter_upwards [h.apply_line, hl] with t h₁ h₂
    rw [Function.comp_apply, h₂, h₁]
  · filter_upwards [h.framing, hl, hf, eventually_line (eventually_isRegularAt h.isRegularAt),
      eventually_line (eventually_mem_nhds_iff.2 hU)] with t h₁ h₂ h₃ h₄ h₅
    have h₆ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (A (1 / 2, t, 0)) := by
      rw [h₂]
      exact h₄.1.contMDiffAt.mdifferentiableAt (by simp)
    have h₇ := mfderiv_comp (1 / 2, t, 0) h₆
      ((hA.contDiffAt h₅).differentiableAt (by simp)).mdifferentiableAt
    rw [h₇, mfderiv_eq_fderiv, ← h₁]
    change chartCoords (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T (A (1 / 2, t, 0))
      (fderiv ℝ A (1 / 2, t, 0) (0, 0, 1))) = _
    rw [h₃, h₂]

end IsBoxAlong

/-- A map of space that fixes the middle line and its framing. -/
theorem det_eq_of_line {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} (h₁ : L (0, 1, 0) = (0, 1, 0))
    (h₂ : L (0, 0, 1) = (0, 0, 1)) : L.det = (L (1, 0, 0)).1 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun spaceCoord),
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, spaceCoord, h₁, h₂]

theorem blend_apply {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} (c : ℝ) (h : L v = v) :
    (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) + c • (L - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))) v =
      v := by
  simp [h]

/-- The change between two boxes along the same curve fixes the middle line and its framing. -/
theorem IsBoxAlong.eventually_change {T₁ T₂ : ℝ × ℝ × ℝ → W.W} (h₁ : IsBoxAlong V γ T₁ u)
    (h₂ : IsBoxAlong V γ T₂ u) : ∃ A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ∀ᶠ t in 𝓝 u,
      (∀ᶠ q in 𝓝 (1 / 2, t, 0), T₁ (A q) = T₂ q) ∧ A (1 / 2, t, 0) = (1 / 2, t, 0) ∧
      (∃ U ∈ 𝓝 ((1 / 2, t, 0) : ℝ × ℝ × ℝ), ContDiffOn ℝ ∞ A U) ∧
      fderiv ℝ A (1 / 2, t, 0) (0, 1, 0) = (0, 1, 0) ∧
      fderiv ℝ A (1 / 2, t, 0) (0, 0, 1) = (0, 0, 1) ∧
      0 < (fderiv ℝ A (1 / 2, t, 0) (1, 0, 0)).1 := by
  obtain ⟨Φ, hp, hΦ⟩ := h₁.isRegularAt.1
  have hT : T₂ (1 / 2, u, 0) ∈ Φ.target := by
    rw [h₂.apply_line.self_of_nhds, ← h₁.apply_line.self_of_nhds, hΦ hp]
    exact Φ.map_source hp
  have hc : ∀ᶠ q in 𝓝 (1 / 2, u, 0), T₂ q ∈ Φ.target :=
    h₂.isRegularAt.1.contMDiffAt.continuousAt.eventually (Φ.open_target.mem_nhds hT)
  have hl : ∀ᶠ t in 𝓝 u, Φ.symm (T₂ (1 / 2, t, 0)) = (1 / 2, t, 0) := by
    filter_upwards [h₁.apply_line, h₂.apply_line, eventually_line (Φ.open_source.mem_nhds hp)]
      with t h h' hs
    rw [h', ← h, hΦ hs]
    exact Φ.left_inv hs
  refine ⟨fun q => Φ.symm (T₂ q), ?_⟩
  filter_upwards [eventually_line hc.eventually_nhds, hl.eventually_nhds, h₁.eventually,
    h₂.eventually] with t hct hlt h₁t h₂t
  have h₃ : ∀ᶠ q in 𝓝 (1 / 2, t, 0), T₁ (Φ.symm (T₂ q)) = T₂ q := by
    filter_upwards [hct] with q hq
    exact (hΦ (Φ.map_target hq)).trans (Φ.right_inv hq)
  have h₄ : Φ.symm (T₂ (1 / 2, t, 0)) = (1 / 2, t, 0) := hlt.self_of_nhds
  have h₅ : ContinuousAt (fun q => Φ.symm (T₂ q)) (1 / 2, t, 0) :=
    (Φ.contMDiffOn_invFun.continuousOn.continuousAt
      (Φ.open_target.mem_nhds hct.self_of_nhds)).comp h₂t.isRegularAt.1.contMDiffAt.continuousAt
  obtain ⟨U, hU, hs, hd⟩ := FurtherTheorems.GraphHQFT.IsRegularAt.exists_change
    (A := fun q => Φ.symm (T₂ q)) (by rw [h₄]; exact h₁t.isRegularAt) h₂t.isRegularAt h₅ h₃
  have h₆ : DifferentiableAt ℝ (fun q => Φ.symm (T₂ q)) (1 / 2, t, 0) :=
    (hs.contDiffAt hU).differentiableAt (by simp)
  -- the derivative along the middle line
  have h₇ : fderiv ℝ (fun q => Φ.symm (T₂ q)) (1 / 2, t, 0) (0, 1, 0) = (0, 1, 0) := by
    have hd : HasDerivAt (fun t : ℝ => ((1 / 2, t, 0) : ℝ × ℝ × ℝ)) (0, 1, 0) t :=
      (hasDerivAt_const t _).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))
    have hd' : HasDerivAt (fun t : ℝ => Φ.symm (T₂ (1 / 2, t, 0))) (0, 1, 0) t :=
      hd.congr_of_eventuallyEq hlt
    have h := HasFDerivAt.comp_hasDerivAt (l := fun q => Φ.symm (T₂ q)) t h₆.hasFDerivAt hd
    exact h.unique hd'
  -- the derivative along the framing
  have h₈ : fderiv ℝ (fun q => Φ.symm (T₂ q)) (1 / 2, t, 0) (0, 0, 1) = (0, 0, 1) := by
    have hi := (h₁t.isRegularAt.1.mfderivToContinuousLinearEquiv (by simp)).injective
    refine hi ?_
    have h₉ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T₁ (Φ.symm (T₂ (1 / 2, t, 0))) := by
      rw [h₄]
      exact h₁t.isRegularAt.1.contMDiffAt.mdifferentiableAt (by simp)
    have h₁₀ := (EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (I' := 𝓡∂ (2 + 1)) h₃).symm.trans
      (mfderiv_comp (1 / 2, t, 0) h₉ h₆.mdifferentiableAt)
    have h₁₁ := h₂t.framing.self_of_nhds
    rw [h₁₀, ← h₁t.framing.self_of_nhds, mfderiv_eq_fderiv] at h₁₁
    change chartCoords (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) T₁ (Φ.symm (T₂ (1 / 2, t, 0)))
      (fderiv ℝ (fun q => Φ.symm (T₂ q)) (1 / 2, t, 0) (0, 0, 1))) = _ at h₁₁
    rw [h₄] at h₁₁
    exact h₁₁
  refine ⟨h₃, h₄, ⟨U, hU, hs⟩, h₇, h₈, ?_⟩
  rwa [← det_eq_of_line h₇ h₈]

/-- **Joined boxes**: two boxes along the same curve, with the same framing, are joined to one. -/
theorem IsBoxAlong.exists_join {T₁ T₂ : ℝ × ℝ × ℝ → W.W} (h₁ : IsBoxAlong V γ T₁ u)
    (h₂ : IsBoxAlong V γ T₂ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Ioo 0 ε, ∃ T : ℝ × ℝ × ℝ → W.W, (∀ p, p.2.1 ≤ u - δ → T p = T₁ p) ∧
      (∀ p, u + δ ≤ p.2.1 → T p = T₂ p) ∧ ∀ t ∈ Icc (u - δ) (u + δ), IsBoxAlong V γ T t := by
  classical
  obtain ⟨A, hA⟩ := h₁.eventually_change h₂
  obtain ⟨r, hr, hA⟩ := Metric.eventually_nhds_iff.1 (h₁.eventually.and hA)
  obtain ⟨δ, hδ, hδr⟩ := exists_between (lt_min hε hr)
  obtain ⟨hδε, hδr⟩ := lt_min_iff.1 hδr
  have hud : u - δ < u + δ := by linarith
  set χ := MonotoneInterpolation.switch (u - δ) (u + δ)
  have hχ : ContDiff ℝ ∞ χ := MonotoneInterpolation.contDiff_switch _ _
  let B (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := q + χ q.2.1 • (A q - q)
  refine ⟨δ, ⟨hδ, hδε⟩, fun q => if u + δ ≤ q.2.1 then T₂ q else T₁ (B q), fun q hq => ?_,
    fun q hq => if_pos hq, fun t ht => ?_⟩
  · refine (if_neg (by linarith)).trans ?_
    simp [B, χ, MonotoneInterpolation.switch_of_le hud hq]
  have hnear : ∀ᶠ s in 𝓝 t, dist s u < r := by
    refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
    have h : |t - u| < r := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact h
  -- the blended change of coordinates
  have hB : ∀ s, dist s u < r → B (1 / 2, s, 0) = (1 / 2, s, 0) ∧
      HasFDerivAt B (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) +
        χ s • (fderiv ℝ A (1 / 2, s, 0) - ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)))
          (1 / 2, s, 0) := by
    intro s hs
    obtain ⟨-, -, hl, ⟨U, hU, hAU⟩, -⟩ := hA hs
    refine ⟨by simp only [B]; rw [hl, sub_self, smul_zero, add_zero], ?_⟩
    have h₃ : HasFDerivAt A (fderiv ℝ A (1 / 2, s, 0)) (1 / 2, s, 0) :=
      ((hAU.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
    have h₄ : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ => χ q.2.1) (1 / 2, s, 0) :=
      ((hχ.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1)).differentiable
        (by simp)).differentiableAt
    refine ((hasFDerivAt_id _).add (h₄.hasFDerivAt.smul
      (h₃.sub (hasFDerivAt_id _)))).congr_fderiv ?_
    have h₅ : (A - id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (1 / 2, s, 0) = 0 := by
      rw [Pi.sub_apply, hl, id, sub_self]
    rw [h₅]
    simp
  have htr : dist t u < r := hnear.self_of_nhds
  obtain ⟨h₃, h₄, -, ⟨U, hU, hAU⟩, h₅, h₆, h₇⟩ := hA htr
  have hBU : ContDiffOn ℝ ∞ B U := contDiffOn_id.add
    ((hχ.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1)).contDiffOn.smul
      (hAU.sub contDiffOn_id))
  refine (h₃.comp hU hBU ?_ (hnear.mono fun s hs => (hB s hs).1)
    (hnear.mono fun s hs => ?_)).congr ?_
  · have h₈ := (hB t htr).2.fderiv
    rw [h₈, det_eq_of_line (blend_apply _ h₅) (blend_apply _ h₆)]
    have h₀ : 0 ≤ χ t := MonotoneInterpolation.switch_nonneg (u - δ) (u + δ) t
    have h₁ : χ t ≤ 1 := MonotoneInterpolation.switch_le_one (u - δ) (u + δ) t
    change 0 < 1 + χ t * ((fderiv ℝ A (1 / 2, t, 0) (1, 0, 0)).1 - 1)
    rcases h₀.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_pos h h₇]
  · rw [(hB s hs).2.fderiv]
    exact blend_apply _ (hA hs).2.2.2.2.2.1
  · filter_upwards [h₄] with q hq
    split_ifs with h
    · rw [Function.comp_apply, ← hq]
      simp [B, χ, MonotoneInterpolation.switch_of_ge hud h]
    · rfl

/-- What holds near a level holds near every point at this level. -/
theorem eventually_of_height {P : ℝ × ℝ × ℝ → Prop} {p : ℝ × ℝ × ℝ}
    (h : ∀ᶠ t in 𝓝 p.2.1, ∀ q : ℝ × ℝ × ℝ, q.2.1 = t → P q) : ∀ᶠ q in 𝓝 p, P q :=
  ((by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => q.2.1).tendsto p |>.eventually h).mono
    fun q hq => hq q rfl

/-- Two boxes along parts of a curve that overlap are joined to one. -/
theorem exists_join_Ioo {T₁ T₂ : ℝ × ℝ × ℝ → W.W} {a b ε : ℝ} (hε : 0 < ε) (ha : a ≤ u - ε)
    (hb : u + ε ≤ b) (h₁ : ∀ t ∈ Ioo a (u + ε), IsBoxAlong V γ T₁ t)
    (h₂ : ∀ t ∈ Ioo (u - ε) b, IsBoxAlong V γ T₂ t) :
    ∃ T : ℝ × ℝ × ℝ → W.W, (∀ p, p.2.1 ≤ u - ε → T p = T₁ p) ∧ (∀ p, u + ε ≤ p.2.1 → T p = T₂ p) ∧
      ∀ t ∈ Ioo a b, IsBoxAlong V γ T t := by
  obtain ⟨δ, ⟨hδ, hδε⟩, T, hT₁, hT₂, hT⟩ := (h₁ u ⟨by linarith, by linarith⟩).exists_join
    (h₂ u ⟨by linarith, by linarith⟩) hε
  refine ⟨T, fun p hp => hT₁ p (by linarith), fun p hp => hT₂ p (by linarith), fun t ht => ?_⟩
  rcases lt_or_ge t (u - δ) with h | h
  · exact (h₁ t ⟨ht.1, by linarith⟩).congr (eventually_of_height
      ((gt_mem_nhds h).mono fun s hs q hq => hT₁ q (hq.trans_le hs.le)))
  rcases lt_or_ge (u + δ) t with h' | h'
  · exact (h₂ t ⟨by linarith, ht.2⟩).congr (eventually_of_height
      ((lt_mem_nhds h').mono fun s hs q hq => hT₂ q (hs.le.trans_eq hq.symm)))
  · exact hT t ⟨h, h'⟩

/-- **A box with given ends** along a curve. -/
theorem exists_join_ends {E : Bool → ℝ × ℝ × ℝ → W.W} (hT : ∀ t ∈ Ioo (0 : ℝ) 1, IsBoxAlong V γ T t)
    (hE : ∀ e, ∀ᶠ t in 𝓝[Ioo 0 1] level e, IsBoxAlong V γ (E e) t) :
    ∃ T' : ℝ × ℝ × ℝ → W.W, (∃ δ > 0, ∀ e, ∀ p : ℝ × ℝ × ℝ, |p.2.1 - level e| < δ → T' p = E e p) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, IsBoxAlong V γ T' t := by
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, |t - level e| < 3 * δ →
      IsBoxAlong V γ (E e) t := by
    refine eventually_all.2 fun e => ?_
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hE e))
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r / 3)] with δ hδ t ht htδ
    exact h (htδ.trans (by linarith [hδ.2])) ht
  obtain ⟨δ, h, hδ, hδ'⟩ := (h.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  have h₀ := h false
  have h₁ := h true
  simp only [level, Bool.false_eq_true, if_false, if_true] at h₀ h₁
  obtain ⟨T₁, hT₁, hT₁', hT₁b⟩ := exists_join_Ioo (u := 2 * δ) (a := 0) (b := 1) hδ (by linarith)
    (by linarith) (fun t ht => h₀ t ⟨ht.1, by linarith [ht.2]⟩
      (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    fun t ht => hT t ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨T₂, hT₂, hT₂', hT₂b⟩ := exists_join_Ioo (u := 1 - 2 * δ) (a := 0) (b := 1) hδ
    (by linarith) (by linarith) (fun t ht => hT₁b t ⟨ht.1, by linarith [ht.2]⟩)
    fun t ht => h₁ t ⟨by linarith [ht.1], ht.2⟩
      (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine ⟨T₂, ⟨δ, hδ, fun e p hp => ?_⟩, hT₂b⟩
  obtain ⟨hp, hp'⟩ := abs_lt.1 hp
  cases e <;> simp only [level, Bool.false_eq_true, if_false, if_true] at hp hp'
  · exact (hT₂ p (by linarith)).trans (hT₁ p (by linarith))
  · exact hT₂' p (by linarith)

end FurtherTheory.GraphHQFT
