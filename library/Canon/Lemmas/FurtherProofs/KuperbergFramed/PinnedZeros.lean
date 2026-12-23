/-
The points of a Heegaard surface at which loosely presented framings are normal to it.
-/
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedPath

/-!
# Common zeros of the combings

The first vectors of two framings which have the form of a presented framing on one side of a
Heegaard surface are normal to the surface and point to this side at the same points: the base
points of the circles, and the points of the chart where the model field is vertical.

## Main results

* `FurtherProofs.KuperbergFramed.unitNormal_eq_iff`: the unit normal at such a point.
* `FurtherProofs.KuperbergFramed.IsSidePinned.unitNormal_eq`: the points are the same.
* `FurtherProofs.KuperbergFramed.IsLooselyPresented.unitNormal_eq_iff`: the points for two
  framings which are loosely presented by one diagram.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open IsPresentedFraming (modelCombing)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ δ δ' : ℝ} {g : ℕ}
  {α β γ : Fin g → Circle → M} {χ : VecThree → M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {p : M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The first vector of the frame is normal to the surface** and points to the side `σ` when the
unit normal has this first coordinate. -/
theorem unitNormal_eq_iff (hσ : σ = 1 ∨ σ = -1) :
    unitNormal F h p 0 = σ ↔ IsCombingZero F h p ∧ 0 < σ * frameGradient F h p 0 := by
  by_cases hN : gradVec F h p = 0
  · have h1 : frameGradient F h p 0 = 0 := by rw [← gradVec_apply, hN, PiLp.zero_apply]
    rw [unitNormal, hN, smul_zero, PiLp.zero_apply, h1, mul_zero]
    rcases hσ with rfl | rfl <;> simp
  have h0 := norm_sq_three (unitNormal F h p)
  rw [norm_unitNormal hN] at h0
  have hpos : 0 < ‖gradVec F h p‖ := norm_pos_iff.2 hN
  have hi : ∀ i, frameGradient F h p i = ‖gradVec F h p‖ * unitNormal F h p i := fun i => by
    rw [← gradVec_apply]
    conv_lhs => rw [← norm_smul_unitNormal hN]
    rfl
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [IsCombingZero, hi, hi, hi]
  constructor
  · intro h1
    rw [h1] at h0
    have h2 : unitNormal F h p 1 = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (unitNormal F h p 2)])
    have h3 : unitNormal F h p 2 = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (unitNormal F h p 1)])
    refine ⟨by simp [h2, h3], ?_⟩
    rw [h1, mul_left_comm, hσ2, mul_one]
    exact hpos
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [(mul_eq_zero.1 h1).resolve_left hpos.ne', (mul_eq_zero.1 h2).resolve_left hpos.ne'] at h0
    have h4 : 0 < σ * unitNormal F h p 0 := by
      rw [mul_left_comm] at h3
      exact pos_of_mul_pos_right h3 hpos.le
    have h5 : (unitNormal F h p 0 - σ) * (unitNormal F h p 0 + σ) = 0 := by linarith
    rcases mul_eq_zero.1 h5 with h6 | h6
    · linarith
    · rw [eq_neg_of_add_eq_zero_left h6, mul_neg, hσ2] at h4
      linarith

omit [IsManifold (𝓡 3) ∞ M] in
/-- The first unit vector is the image of the model field, in the frame. -/
theorem single_eq_sum_frameColumn {v m : VecThree} {a : ℝ} (hF : F (χ v)
      (EuclideanSpace.single 0 1) = a • mfderiv (𝓡 3) (𝓡 3) χ v m) (i : Fin 3) :
    (EuclideanSpace.single 0 1 : VecThree) i = a * ∑ k, m k * frameColumn F χ k v i := by
  let L : VecThree →ₗ[ℝ] VecThree :=
    (F (χ v)).symm.toLinearMap ∘ₗ (mfderiv (𝓡 3) (𝓡 3) χ v).toLinearMap
  have h1 : (EuclideanSpace.single 0 1 : VecThree) = a • L m := by
    refine (F (χ v)).injective ?_
    rw [hF, map_smul]
    exact congrArg (a • ·) ((F (χ v)).apply_symm_apply _).symm
  have h2 : m = ∑ k, m k • EuclideanSpace.single k 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h3 : L m = ∑ k, m k • frameColumn F χ k v := by
    conv_lhs => rw [h2, map_sum]
    simp only [map_smul]
    rfl
  rw [h1, h3]
  simp

/-- Where a framing of this form is normal to the surface, in the ball in which the fan starts, the
model field is vertical. -/
theorem IsSidePinned.modelCombing_eq_zero (hF : IsSidePinned h σ γ χ δ F) (hFo : IsFraming o F)
    (hχ : IsSurfaceChart o h χ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {v : VecThree}
    (hv : v ∈ startBall σ) (hv2 : v 2 = 0) (hz : IsCombingZero F h (χ v))
    (h0 : frameGradient F h (χ v) 0 ≠ 0) : modelCombing v 0 = 0 ∧ modelCombing v 1 = 0 := by
  obtain ⟨c, hc, hFc⟩ := hF.model v hv
  have hF0 : ∀ k ≠ 2, frameColumn F χ k v 0 = 0 := fun k hk => by
    have e := sum_frameColumn_mul_frameGradient (F := F) hh hχ hv2 hk
    rw [Fin.sum_univ_three, hz.1, hz.2, mul_zero, mul_zero, add_zero, add_zero] at e
    exact (mul_eq_zero.1 e).resolve_right h0
  have hvF : ∀ k ≠ 2, frameColumn F χ k v 1 * frameColumn F χ 2 v 1 +
      frameColumn F χ k v 2 * frameColumn F χ 2 v 2 = 0 := fun k hk => by
    have e : inner ℝ (frameColumn F χ 2 v) (frameColumn F χ k v) = 0 := hF.vertical v hv hv2 k hk
    rw [PiLp.inner_apply, Fin.sum_univ_three] at e
    simpa [hF0 k hk] using e
  have hd := det_frameColumn_pos hFo hχ v
  rw [hF0 0 (by decide), hF0 1 (by decide), zero_mul, zero_mul, sub_zero, zero_add] at hd
  have hD : frameColumn F χ 0 v 1 * frameColumn F χ 1 v 2 -
      frameColumn F χ 0 v 2 * frameColumn F χ 1 v 1 ≠ 0 := right_ne_zero_of_mul hd.ne'
  have e0 := hvF 0 (by decide)
  have e1 := hvF 1 (by decide)
  have h21 : frameColumn F χ 2 v 1 = 0 := (mul_eq_zero.1 (by
    linear_combination frameColumn F χ 1 v 2 * e0 - frameColumn F χ 0 v 2 * e1)).resolve_left hD
  have h22 : frameColumn F χ 2 v 2 = 0 := (mul_eq_zero.1 (by
    linear_combination frameColumn F χ 0 v 1 * e1 - frameColumn F χ 1 v 1 * e0)).resolve_left hD
  have m1 := single_eq_sum_frameColumn hFc 1
  have m2 := single_eq_sum_frameColumn hFc 2
  simp only [Fin.sum_univ_three, h21, h22, mul_zero, add_zero] at m1 m2
  have m1' := (mul_eq_zero.1 (m1.symm.trans (by simp))).resolve_left hc.ne'
  have m2' := (mul_eq_zero.1 (m2.symm.trans (by simp))).resolve_left hc.ne'
  constructor
  · refine (mul_eq_zero.1 ?_).resolve_left hD
    linear_combination frameColumn F χ 1 v 2 * m1' - frameColumn F χ 1 v 1 * m2'
  · refine (mul_eq_zero.1 ?_).resolve_left hD
    linear_combination frameColumn F χ 0 v 1 * m2' - frameColumn F χ 0 v 2 * m1'

/-- **Two framings of this form are normal to the surface at the same points.** -/
theorem IsSidePinned.unitNormal_eq (hF : IsSidePinned h σ γ χ δ F) (hG : IsSidePinned h σ γ χ δ' G)
    (hFo : IsFraming o F) (hGo : IsFraming o G) (hσ : σ = 1 ∨ σ = -1) (hχ : IsSurfaceChart o h χ)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hp : h p = 0) (h1 : unitNormal F h p 0 = σ) :
    unitNormal G h p 0 = σ := by
  rw [unitNormal_eq_iff hσ] at h1 ⊢
  rcases hF.mem p hp h1.1 h1.2 with ⟨j, rfl⟩ | ⟨v, hv, rfl⟩
  · exact hG.zero j
  have hv2 : v 2 = 0 := by
    rw [← sign_eq_zero_iff, ← hχ.2.2.2, hp, sign_zero]
  obtain ⟨c, hc, hFc⟩ := hF.model v hv
  obtain ⟨c', hc', hGc⟩ := hG.model v hv
  obtain ⟨hm0, hm1⟩ := hF.modelCombing_eq_zero hFo hχ hh hv hv2 h1.1 (right_ne_zero_of_mul h1.2.ne')
  have n0 := single_eq_sum_frameColumn hGc 0
  have n1 := single_eq_sum_frameColumn hGc 1
  have n2 := single_eq_sum_frameColumn hGc 2
  simp only [Fin.sum_univ_three, hm0, hm1, zero_mul, zero_add] at n0 n1 n2
  have hcm : c' * modelCombing v 2 ≠ 0 := fun e => by
    rw [← mul_assoc, e, zero_mul] at n0
    simp at n0
  have hG1 : frameColumn G χ 2 v 1 = 0 := by
    rw [← mul_assoc] at n1
    exact (mul_eq_zero.1 (n1.symm.trans (by simp))).resolve_left hcm
  have hG2 : frameColumn G χ 2 v 2 = 0 := by
    rw [← mul_assoc] at n2
    exact (mul_eq_zero.1 (n2.symm.trans (by simp))).resolve_left hcm
  have hG0 : frameColumn G χ 2 v 0 ≠ 0 := fun e => by
    rw [e, mul_zero, mul_zero] at n0
    simp at n0
  have hk : ∀ k ≠ 2, frameColumn G χ k v 0 = 0 := fun k hk => by
    have e : inner ℝ (frameColumn G χ 2 v) (frameColumn G χ k v) = 0 := hG.vertical v hv hv2 k hk
    rw [PiLp.inner_apply, Fin.sum_univ_three, hG1, hG2] at e
    simpa [hG0] using e
  refine ⟨isCombingZero_of_frameColumn_eq_zero hGo hh hχ hv2 (hk 0 (by decide))
    (hk 1 (by decide)), ?_⟩
  let X : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (χ v) (mfderiv (𝓡 3) (𝓡 3) χ v (modelCombing v))
  have e2 : ∀ {K : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {a : ℝ}, K (χ v)
      (EuclideanSpace.single 0 1) = a • mfderiv (𝓡 3) (𝓡 3) χ v (modelCombing v) →
      frameGradient K h (χ v) 0 = a * X := fun {K a} hK =>
    (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (χ v)) hK).trans (map_smul _ a _)
  have hF2 := h1.2
  rw [e2 hFc, mul_left_comm] at hF2
  rw [e2 hGc, mul_left_comm]
  exact mul_pos hc' (pos_of_mul_pos_right hF2 hc.le)

/-- In the ball in which the fan starts the model field is vertical at the centre only. -/
theorem eq_center_of_modelCombing (hσ : σ = 1 ∨ σ = -1) {v : VecThree} (hv : v ∈ startBall σ)
    (hv2 : v 2 = 0) (h0 : modelCombing v 0 = 0) (h1 : modelCombing v 1 = 0) :
    v = !₂[0, σ / 2, 0] := by
  have hn : dist v !₂[0, σ / 2, 0] ≤ 1 / 2 := hv
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.sqrt_le_left (by norm_num)] at hn
  simp only [modelCombing, hv2, Real.dist_eq, sq_abs, PiLp.toLp_apply, Matrix.cons_val] at h0 h1 hn
  have h2 : v 0 = 0 := by
    rcases mul_eq_zero.1 (show v 0 * v 1 = 0 by linarith) with h2 | h2
    · exact h2
    · rw [h2] at h0
      nlinarith [sq_nonneg (v 0)]
  rw [h2] at h0 hn
  have h3 : v 1 = σ / 2 := by
    rcases mul_eq_zero.1 (show (v 1 - 1 / 2) * (v 1 + 1 / 2) = 0 by linarith) with h3 | h3 <;>
      rcases hσ with rfl | rfl <;> nlinarith
  ext i
  fin_cases i
  exacts [h2, h3, hv2]

/-- A framing of this form is normal to the surface at the base points of the circles, and inside of
the balls in which the fans start. -/
theorem IsSidePinned.mem_or_mem_nhds (hF : IsSidePinned h σ γ χ δ F) (hFo : IsFraming o F)
    (hσ : σ = 1 ∨ σ = -1) (hχ : IsSurfaceChart o h χ) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hp : h p = 0) (h1 : unitNormal F h p 0 = σ) :
    p ∈ range (fun j => γ j 1) ∨ startSet χ ∈ 𝓝 p := by
  rw [unitNormal_eq_iff hσ] at h1
  refine (hF.mem p hp h1.1 h1.2).imp_right ?_
  rintro ⟨v, hv, rfl⟩
  have hv2 : v 2 = 0 := by
    rw [← sign_eq_zero_iff, ← hχ.2.2.2, hp, sign_zero]
  obtain ⟨h2, h3⟩ := hF.modelCombing_eq_zero hFo hχ hh hv hv2 h1.1 (right_ne_zero_of_mul h1.2.ne')
  refine (hχ.2.2.1.isLocalDiffeomorph hχ.1).isOpenMap.image_mem_nhds ?_
  rw [eq_center_of_modelCombing hσ hv hv2 h2 h3]
  refine mem_of_superset (Metric.closedBall_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2)) ?_
  rcases hσ with rfl | rfl
  exacts [subset_union_left, subset_union_right]

/-- A framing with a fan up to homotopy has the form of a presented framing on its side. -/
theorem HasLooseFan.exists_isSidePinned (hF : HasLooseFan o h σ γ χ F) :
    IsFraming o F ∧ ∃ δ > 0, IsSidePinned h σ γ χ δ F := by
  obtain ⟨_, _, ⟨δ, hδ, K, _, rfl, _, hp⟩, _⟩ := hF
  exact ⟨(hp 0).1, δ, hδ, (hp 0).2⟩

/-- **Two framings which are loosely presented by one diagram are normal to the surface at the same
points.** -/
theorem IsLooselyPresented.unitNormal_eq_iff (hF : IsLooselyPresented o F h α β χ)
    (hG : IsLooselyPresented o G h α β χ) (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hp : h p = 0) :
    unitNormal F h p 0 = σ ↔ unitNormal G h p 0 = σ := by
  have key : ∀ {γ : Fin g → Circle → M}, HasLooseFan o h σ γ χ F → HasLooseFan o h σ γ χ G →
      (unitNormal F h p 0 = σ ↔ unitNormal G h p 0 = σ) := fun h1 h2 => by
    obtain ⟨hFo, _, _, hFp⟩ := h1.exists_isSidePinned
    obtain ⟨hGo, _, _, hGp⟩ := h2.exists_isSidePinned
    exact ⟨hFp.unitNormal_eq hGp hFo hGo hσ hF.chart hh hp,
      hGp.unitNormal_eq hFp hGo hFo hσ hF.chart hh hp⟩
  rcases hσ with rfl | rfl
  exacts [key hF.upper hG.upper, key hF.lower hG.lower]

end FurtherProofs.KuperbergFramed
