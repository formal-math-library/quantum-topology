/-
An isotopy of the plane keeps the orientation of two crossing lines.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.Topology.LocalDegreeTransport
import Mathlib.LinearAlgebra.Basis.Prod

/-!
# Crossing lines under isotopies of the plane

If the end of an isotopy of the plane carries, near a point, two crossing lines increasingly onto
two crossing lines, then the directions of the lines after it are a positive basis exactly when
those before it are.

## Main results

* `FoamCat.DrawingCode.det2_pos_iff_of_isotopy`: the statement.
-/

open GlFoam Filter Topology Set

noncomputable section

namespace FoamCat.DrawingCode

/-- The map carrying the standard basis to two vectors. -/
def frameMap (U V : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
  (LinearMap.fst ℝ ℝ ℝ).smulRight U + (LinearMap.snd ℝ ℝ ℝ).smulRight V

@[simp]
theorem frameMap_apply (U V : ℝ × ℝ) (x : ℝ × ℝ) : frameMap U V x = x.1 • U + x.2 • V := rfl

/-- Its determinant is that of the two vectors. -/
theorem det_frameMap (U V : ℝ × ℝ) : LinearMap.det (frameMap U V) = det2 U V := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, det2]
  ring

/-- Two independent vectors as a frame of the plane. -/
def frameEquiv {U V : ℝ × ℝ} (h : det2 U V ≠ 0) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  ((frameMap U V).equivOfDetNeZero (by rwa [det_frameMap])).toContinuousLinearEquiv

@[simp]
theorem frameEquiv_apply {U V : ℝ × ℝ} (h : det2 U V ≠ 0) (x : ℝ × ℝ) :
    frameEquiv h x = x.1 • U + x.2 • V := rfl

/-- The end of an isotopy of the plane has local degree one everywhere. -/
theorem isOrientationPreservingAt_of_isotopy {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (ψ : PlaneIsotopy)
    (hg : ∀ x, ψ.toFun 1 x = g x) (p : ℝ × ℝ) : IsOrientationPreservingAt g p := by
  refine isOrientationPreservingAt_of_homotopy g.continuous.continuousAt one_pos
    (fun t y => ψ.toFun (1 - t) y - ψ.toFun (1 - t) p) ?_ ?_ ?_ ?_
  · exact (((ψ.2.1).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)).sub
      ((ψ.2.1).comp ((continuous_const.sub continuous_fst).prodMk continuous_const))).continuousOn
  · intro y _
    simp [hg]
  · intro y _
    show ψ.1 (1 - 1) y - ψ.1 (1 - 1) p = y - p
    rw [sub_self, ψ.2.2, ψ.2.2]
  · exact fun t _ y hy => sub_ne_zero.2 fun h => hy.2 ((ψ.toFun (1 - t)).injective h)

/-- A map that keeps both axes near the origin, increasingly, and takes no other point onto them,
has local degree one there. -/
theorem isOrientationPreservingAt_of_axes {G : ℝ × ℝ → ℝ × ℝ} (hG : Continuous G)
    (hG0 : G 0 = 0) {ε : ℝ} (hε : 0 < ε)
    (h₁ : ∀ v ∈ Metric.ball (0 : ℝ × ℝ) ε, (G v).1 = 0 → v.1 = 0)
    (h₂ : ∀ v ∈ Metric.ball (0 : ℝ × ℝ) ε, (G v).2 = 0 → v.2 = 0)
    (hf : ∀ a, |a| < ε → 0 ≤ (G (a, 0)).1 * a) (hk : ∀ b, |b| < ε → 0 ≤ (G (0, b)).2 * b) :
    IsOrientationPreservingAt G 0 := by
  have hmem : ∀ {a}, |a| < ε → (a, (0 : ℝ)) ∈ Metric.ball (0 : ℝ × ℝ) ε ∧
      ((0 : ℝ), a) ∈ Metric.ball (0 : ℝ × ℝ) ε := fun {a} ha => by
    simp [Metric.mem_ball, ha]
  -- a coordinate has the sign it has at one point of a convex set on which it does not vanish
  have key : ∀ (S : Set (ℝ × ℝ)) (F : ℝ × ℝ → ℝ), Convex ℝ S → Continuous F →
      (∀ v ∈ S, F v ≠ 0) → ∀ v ∈ S, ∀ w ∈ S, 0 < F w → 0 < F v := by
    intro S F hS hF hne v hv w hw hw'
    by_contra h
    obtain ⟨z, hz, hz0⟩ := hS.isPreconnected.intermediate_value hv hw hF.continuousOn
      ⟨not_lt.1 h, hw'.le⟩
    exact hne z hz hz0
  have hball : Convex ℝ (Metric.ball (0 : ℝ × ℝ) ε) := convex_ball _ _
  have hε' : |ε / 2| < ε := by rw [abs_of_pos (by linarith)]; linarith
  have hε'' : |-(ε / 2)| < ε := by rwa [abs_neg]
  have pos₁ : ∀ v ∈ Metric.ball (0 : ℝ × ℝ) ε,
      (0 < v.1 → 0 < (G v).1) ∧ (v.1 < 0 → (G v).1 < 0) := by
    intro v hv
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · refine key (Metric.ball 0 ε ∩ {v | 0 < v.1}) (fun v => (G v).1)
        (hball.inter (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0))
        (continuous_fst.comp hG) (fun w hw h => hw.2.ne' (h₁ w hw.1 h)) v ⟨hv, hp⟩ (ε / 2, 0)
        ⟨(hmem hε').1, show 0 < ε / 2 by linarith⟩ ?_
      refine lt_of_le_of_ne ?_ fun h => ?_
      · nlinarith [hf _ hε']
      · linarith [show ε / 2 = 0 from h₁ _ (hmem hε').1 h.symm]
    · have := key (Metric.ball 0 ε ∩ {v | v.1 < 0}) (fun v => -(G v).1)
        (hball.inter (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0))
        (continuous_fst.comp hG).neg (fun w hw h => hw.2.ne (h₁ w hw.1 (neg_eq_zero.1 h))) v
        ⟨hv, hp⟩ (-(ε / 2), 0) ⟨(hmem hε'').1, show -(ε / 2) < 0 by linarith⟩ (neg_pos.2 (by
          refine lt_of_le_of_ne ?_ fun h => ?_
          · nlinarith [hf _ hε'']
          · linarith [show -(ε / 2) = 0 from h₁ _ (hmem hε'').1 h]))
      simpa using this
  have pos₂ : ∀ v ∈ Metric.ball (0 : ℝ × ℝ) ε,
      (0 < v.2 → 0 < (G v).2) ∧ (v.2 < 0 → (G v).2 < 0) := by
    intro v hv
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · refine key (Metric.ball 0 ε ∩ {v | 0 < v.2}) (fun v => (G v).2)
        (hball.inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0))
        (continuous_snd.comp hG) (fun w hw h => hw.2.ne' (h₂ w hw.1 h)) v ⟨hv, hp⟩ (0, ε / 2)
        ⟨(hmem hε').2, show 0 < ε / 2 by linarith⟩ ?_
      refine lt_of_le_of_ne ?_ fun h => ?_
      · nlinarith [hk _ hε']
      · linarith [show ε / 2 = 0 from h₂ _ (hmem hε').2 h.symm]
    · have := key (Metric.ball 0 ε ∩ {v | v.2 < 0}) (fun v => -(G v).2)
        (hball.inter (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0))
        (continuous_snd.comp hG).neg (fun w hw h => hw.2.ne (h₂ w hw.1 (neg_eq_zero.1 h))) v
        ⟨hv, hp⟩ (0, -(ε / 2)) ⟨(hmem hε'').2, show -(ε / 2) < 0 by linarith⟩ (neg_pos.2 (by
          refine lt_of_le_of_ne ?_ fun h => ?_
          · nlinarith [hk _ hε'']
          · linarith [show -(ε / 2) = 0 from h₂ _ (hmem hε'').2 h]))
      simpa using this
  refine isOrientationPreservingAt_of_segment hε hG.continuousOn fun t ht v hv => ?_
  rw [hG0, sub_zero, sub_zero]
  -- both coordinates keep their signs, so no segment meets the origin
  have mix : ∀ x y : ℝ, (0 < y → 0 < x) → (y < 0 → x < 0) → y ≠ 0 →
      (1 - t) * x + t * y ≠ 0 := fun x y hp hn hy h => by
    rcases hy.lt_or_gt with hy | hy
    · rcases ht.1.lt_or_eq with h0 | h0
      · nlinarith [hn hy, mul_neg_of_pos_of_neg h0 hy,
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.2) (hn hy).le]
      · rw [← h0] at h; linarith [hn hy]
    · rcases ht.1.lt_or_eq with h0 | h0
      · nlinarith [hp hy, mul_pos h0 hy, mul_nonneg (sub_nonneg.2 ht.2) (hp hy).le]
      · rw [← h0] at h; linarith [hp hy]
  intro h0
  rcases eq_or_ne v.1 0 with h1 | h1
  · have h2 : v.2 ≠ 0 := fun h2 => hv.2 (Prod.ext h1 h2)
    exact mix _ _ (pos₂ v hv.1).1 (pos₂ v hv.1).2 h2
      (by simpa [smul_eq_mul] using congrArg Prod.snd h0)
  · exact mix _ _ (pos₁ v hv.1).1 (pos₁ v hv.1).2 h1
      (by simpa [smul_eq_mul] using congrArg Prod.fst h0)

/-- Near the point, `g` carries the line through `p` along `U` onto the line through `g p` along
`U'`, increasingly. -/
def CarriesLine (g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (p U U' : ℝ × ℝ) : Prop :=
  (∀ᶠ a in 𝓝 (0 : ℝ), ∃ c : ℝ, g (p + a • U) = g p + c • U' ∧ 0 ≤ c * a) ∧
    ∀ᶠ c in 𝓝 (0 : ℝ), ∃ a : ℝ, g.symm (g p + c • U') = p + a • U

/-- **An isotopy of the plane keeps the orientation of crossing lines.** -/
theorem det2_pos_iff_of_isotopy {g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (ψ : PlaneIsotopy)
    (hg : ∀ x, ψ.toFun 1 x = g x) {p U V U' V' : ℝ × ℝ} (hd : det2 U V ≠ 0)
    (hd' : det2 U' V' ≠ 0) (hU : CarriesLine g p U U') (hV : CarriesLine g p V V') :
    0 < det2 U V ↔ 0 < det2 U' V' := by
  set A := frameEquiv hd
  set A' := frameEquiv hd'
  -- the map in the coordinates of the two frames
  let g₀ : ℝ × ℝ → ℝ × ℝ := fun v => g (p + v) - g p
  let G : ℝ × ℝ → ℝ × ℝ := fun v => A'.symm (g₀ (A v))
  have hG : Continuous G := A'.symm.continuous.comp
    ((g.continuous.comp (continuous_const.add A.continuous)).sub continuous_const)
  have hG0 : G 0 = 0 := by simp [G, g₀]
  have hax : ∀ a : ℝ, A (a, 0) = a • U ∧ A (0, a) = a • V := fun a => by simp [A]
  have hsym : ∀ {v : ℝ × ℝ} {c d : ℝ}, g₀ (A v) = c • U' + d • V' → G v = (c, d) := fun {v c d} h =>
    A'.symm_apply_eq.2 (by rw [h]; simp [A'])
  obtain ⟨ε₁, hε₁, hU₁⟩ := Metric.eventually_nhds_iff.1 hU.1
  obtain ⟨ε₂, hε₂, hU₂⟩ := Metric.eventually_nhds_iff.1 hU.2
  obtain ⟨ε₃, hε₃, hV₁⟩ := Metric.eventually_nhds_iff.1 hV.1
  obtain ⟨ε₄, hε₄, hV₂⟩ := Metric.eventually_nhds_iff.1 hV.2
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.1 (hG.continuousAt (x := 0)) (min ε₂ ε₄)
    (lt_min hε₂ hε₄)
  have hback : ∀ {v w : ℝ × ℝ}, g₀ (A v) = w → g.symm (g p + w) = p + A v := fun {v w} h => by
    rw [← h]; simp [g₀]
  have hG1 : IsOrientationPreservingAt G 0 := by
    refine isOrientationPreservingAt_of_axes hG hG0 (ε := min δ (min ε₁ ε₃))
      (lt_min hδ (lt_min hε₁ hε₃)) (fun v hv h => ?_) (fun v hv h => ?_) (fun a ha => ?_)
      fun b hb => ?_
    all_goals simp only [lt_min_iff, Metric.mem_ball] at *
    · have hs := hsmall hv.1
      rw [hG0, dist_zero_right] at hs
      obtain ⟨a, ha⟩ := hV₂ (y := (G v).2) (by
        simpa [Real.dist_eq] using (norm_snd_le (G v)).trans_lt hs.2)
      have e : g₀ (A v) = (G v).2 • V' := by
        have := A'.apply_symm_apply (g₀ (A v))
        rw [show A'.symm (g₀ (A v)) = G v from rfl] at this
        rw [← this]; simp [A', h]
      have e' : A v = A (0, a) := add_left_cancel ((hback e).symm.trans (ha.trans (by rw [(hax a).2])))
      rw [A.injective e']
    · have hs := hsmall hv.1
      rw [hG0, dist_zero_right] at hs
      obtain ⟨a, ha⟩ := hU₂ (y := (G v).1) (by
        simpa [Real.dist_eq] using (norm_fst_le (G v)).trans_lt hs.1)
      have e : g₀ (A v) = (G v).1 • U' := by
        have := A'.apply_symm_apply (g₀ (A v))
        rw [show A'.symm (g₀ (A v)) = G v from rfl] at this
        rw [← this]; simp [A', h]
      have e' : A v = A (a, 0) := add_left_cancel ((hback e).symm.trans (ha.trans (by rw [(hax a).1])))
      rw [A.injective e']
    · obtain ⟨c, hc, hca⟩ := hU₁ (y := a) (by simpa [Real.dist_eq] using ha.2.1)
      rw [hsym (c := c) (d := 0) (by simp [g₀, (hax a).1, hc])]
      exact hca
    · obtain ⟨c, hc, hca⟩ := hV₁ (y := b) (by simpa [Real.dist_eq] using hb.2.2)
      rw [hsym (c := 0) (d := c) (by simp [g₀, (hax b).2, hc])]
      exact hca
  -- the map itself, in the coordinates of the first frame alone
  let g₁ : ℝ × ℝ → ℝ × ℝ := A.symm ∘ g₀ ∘ A
  have hg1 : IsOrientationPreservingAt g₁ 0 := by
    have h := (isOrientationPreservingAt_iff_zero.1
      (isOrientationPreservingAt_of_isotopy ψ hg p)).conj A.symm
    rwa [A.symm_apply_eq.2 (map_zero A).symm] at h
  have hinj : Function.Injective g₁ := A.symm.injective.comp
    ((show Function.Injective g₀ from fun v w h =>
      add_left_cancel (g.injective (sub_left_inj.1 h))).comp A.injective)
  have hc1 : Continuous g₁ := A.symm.continuous.comp
    ((g.continuous.comp (continuous_const.add A.continuous)).sub continuous_const)
  have hGg : (A.trans A'.symm : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) ∘ g₁ = G := funext fun v => by
    simp [g₁, G]
  have hdet : 0 < LinearMap.det ((A.trans A'.symm).toLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) ↔
      0 < det2 U V / det2 U' V' := by
    have hm : LinearMap.det ((A.trans A'.symm).toLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) *
        det2 U' V' = det2 U V := by
      rw [← det_frameMap, ← det_frameMap, mul_comm, ← LinearMap.det_comp]
      exact congrArg _ (LinearMap.ext fun v => A'.apply_symm_apply (A v))
    rw [← hm, mul_div_cancel_right₀ _ hd']
  have hne : LinearMap.det ((A.trans A'.symm).toLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ) ≠ 0 :=
    (A.trans A'.symm).toLinearEquiv.isUnit_det'.ne_zero
  have hpos : 0 < det2 U V / det2 U' V' := by
    rw [← hdet]
    refine lt_of_le_of_ne (le_of_not_gt fun hneg => ?_) hne.symm
    exact LocalDegree.not_isOrientationPreservingAt_comp_of_det_neg isOpen_univ hc1.continuousOn
      hinj.injOn (mem_univ 0) _ hneg hg1 (by rw [hGg]; exact hG1)
  rcases div_pos_iff.1 hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact iff_of_true h1 h2
  · exact iff_of_false h1.le.not_gt h2.le.not_gt

end FoamCat.DrawingCode
