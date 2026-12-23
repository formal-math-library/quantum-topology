/-
Flat connections on the neck of genus two which vanish on a slice of the upper sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.FlatFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SurfaceFrame

/-!
# Flat connections which vanish on a slice

A flat connection on the product of a circle and a surface of genus two which vanishes at one point
of the circle, over the upper torus, has no signs in the two directions of this torus.

## Main result

* `FurtherProofs.PropertyP.IsGenusTwoNeck.exists_isNeckFrame_of_eq_zero`
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]} {A : ι → N → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- A parallel frame is constant along lines on which the connection vanishes. -/
private theorem IsGlobalFrame.apply_add_eq {p : Fin 3 → ℍ[ℝ]} {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]}
    {h : Fin 3 → ℍ[ℝ]} {g : ℝ × ℂ → ℍ[ℝ]} (hg : IsGlobalFrame p α h g) {x v : ℝ × ℂ}
    (hx : ∀ r : ℝ, x + r • v ∈ sheet ∧ α (x + r • v) v = 0) : g (x + v) = g x := by
  have h1 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => g (x + r • v)) 0 r := fun r => by
    have h2 : HasDerivAt (fun r : ℝ => x + r • v) v r := by
      simpa using ((hasDerivAt_id r).smul_const v).const_add x
    have h3 := ((hg.isFrameAlong.contDiffOn.contDiffAt (isOpen_sheet.mem_nhds
      (hx r).1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r h2
    refine h3.congr_deriv ?_
    have h4 := hg.isFrameAlong.fderiv_eq _ v (hx r).1
    rw [ContinuousLinearMap.id_apply, (hx r).2, zero_mul, neg_zero] at h4
    exact h4
  have h2 := is_const_of_deriv_eq_zero (fun r => (h1 r).differentiableAt) (fun r => (h1 r).deriv)
    1 0
  simpa using h2

/-- **Flat connections which vanish on a slice** of the upper sheet have no signs there. -/
theorem IsGenusTwoNeck.exists_isNeckFrame_of_eq_zero (hN : IsGenusTwoNeck I d d' up low)
    (ht : IsTwist e q) (hq : IsNeckTwist q d d') (hA : IsConnection I q A)
    (hflat : ∀ i j x, curvature he A i j x = 0) {t : ℝ}
    (h0 : ∀ z ∈ widePlane, ∀ i, A i (up (t, z)) = 0) :
    ∃ s g g', IsNeckFrame he q d d' up low A ![1, 1, s] g g' := by
  obtain ⟨s, U, V, g, g', -, -, h⟩ := hN.exists_isFlatFrame ht hq hA hflat
  have h1 : ∀ {r : ℝ × ℂ}, r.2 ∈ widePlane → r.1 = t → ∀ v, formPullback he up A r v = 0 :=
    fun {r} hr hrt v => by
      rw [formPullback_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h2 := h0 r.2 hr i
      rw [← hrt] at h2
      rw [h2, smul_zero]
  have key : ∀ {p W c : ℍ[ℝ]}, c ≠ 0 → (p = 1 ∨ p = -1) → p * c * W = c → W = p⁻¹ := by
    rintro p W c hc (rfl | rfl) h
    · exact mul_left_cancel₀ hc (by simpa using h)
    · exact mul_left_cancel₀ hc (by simpa [neg_eq_iff_eq_neg] using h)
  have h2 : ∀ n : ℤ, 1 / 5 < |(1 / 2 : ℝ) - n| :=
    lt_abs_sub_intCast_of_lt (by norm_num) (by norm_num)
  set x : ℝ × ℂ := (t, ⟨1 / 2, 1 / 2⟩)
  have h3 : ∀ r : ℝ, (x + r • ((0 : ℝ), (1 : ℂ))).2 ∈ widePlane ∧
      (x + r • ((0 : ℝ), Complex.I)).2 ∈ widePlane := fun r =>
    ⟨fun _ n => .inr (by simpa [x] using h2 n), fun m _ => .inl (by simpa [x] using h2 m)⟩
  have hx : x ∈ sheet := widePlane_subset (by simpa using (h3 0).1)
  have hg : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [h.up.isFrameAlong.norm_eq_one x hx])
  have hU := key hg hq.up_one ((h.up.add_one x hx).symm.trans (h.up.apply_add_eq fun r =>
    ⟨widePlane_subset (h3 r).1, h1 (h3 r).1 (by simp [x]) _⟩))
  have hV := key hg hq.up_I ((h.up.add_I x hx).symm.trans (h.up.apply_add_eq fun r =>
    ⟨widePlane_subset (h3 r).2, h1 (h3 r).2 (by simp [x]) _⟩))
  refine ⟨s, g, g', ?_, h.low, h.ring⟩
  have h4 := h.up
  rw [show U = _ from hU, show V = _ from hV] at h4
  simpa using h4

end FurtherProofs.PropertyP
