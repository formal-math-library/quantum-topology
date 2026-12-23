/-
The radial field of a seam in coordinates.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Linearisation
import Canon.Lemmas.FurtherProofs.ConicalBifolds.RadialData

/-!
# Radial data in coordinates

In coordinates in which the seam is the line zero, the vector field of radial data vanishes on the
line and is there the radial field to first order.  So it can be linearised.

## Main result

* `FoamBifolds.IsRadialData.isRadialAt`
-/

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- Local diffeomorphisms of vector spaces have smooth inverses. -/
theorem exists_inverse_of_isLocalDiffeomorphAt {f : V → W} {x : V}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ f x) : ∃ k : W → V,
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ ContDiffAt ℝ ∞ k (f y) ∧ k (f y) = y ∧
        ∀ v, fderiv ℝ k (f y) (fderiv ℝ f y v) = v) ∧
      ∀ᶠ z in 𝓝 (f x), f (k z) = z := by
  obtain ⟨Φ, hx, hΦ⟩ := id hf
  have h1 := hf.localInverse_eventuallyEq_left
  have h2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y ∧ ContDiffAt ℝ ∞ hf.localInverse (f y) := by
    have h3 := hf.contMDiffAt.continuousAt.eventually
      (hf.localInverse_open_source.mem_nhds hf.localInverse_mem_source)
    filter_upwards [Φ.open_source.mem_nhds hx, h3] with y hy h4
    exact ⟨(show IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, W) ∞ f y from
      ⟨Φ, hy, hΦ⟩).contMDiffAt.contDiffAt, (hf.localInverse_contMDiffOn.contMDiffAt
        (hf.localInverse_open_source.mem_nhds h4)).contDiffAt⟩
  refine ⟨hf.localInverse, ?_, hf.localInverse_eventuallyEq_right⟩
  filter_upwards [h2, h1.eventually_nhds] with y h3 h4
  refine ⟨h3.1, h3.2, h4.self_of_nhds, fun v => ?_⟩
  have h5 := (h3.2.differentiableAt (by simp)).hasFDerivAt.comp y
    (h3.1.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (h5.unique ((hasFDerivAt_id y).congr_of_eventuallyEq h4)) v

variable {S Z : Set SpaceTime} {E : SpaceTime → SpaceTime}
  {G : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ} {ψ k : SpaceTime → SpaceTime}

/-- The field of radial data is radial in coordinates. -/
theorem IsRadialData.isRadialAt (h : IsRadialData S Z E G (ψ 0))
    (hψ : ∀ᶠ q in 𝓝 0, ContDiffAt ℝ ∞ ψ q ∧ ContDiffAt ℝ ∞ k (ψ q) ∧ k (ψ q) = q ∧
      ∀ v, fderiv ℝ k (ψ q) (fderiv ℝ ψ q v) = v)
    (hk : ∀ᶠ x in 𝓝 (ψ 0), ψ (k x) = x) (hZ : ∀ᶠ q in 𝓝 0, ψ q ∈ Z ↔ q.2 = 0) :
    IsRadialAt (fun q => fderiv ℝ k (ψ q) (E (ψ q))) (0 : ℝ) := by
  have hc := hψ.self_of_nhds.1.continuousAt.tendsto
  have hs : Tendsto (fun s : ℝ => (s, (0 : Space))) (𝓝 0) (𝓝 0) :=
    (Continuous.prodMk_left (0 : Space)).tendsto' _ _ rfl
  refine ⟨?_, ?_⟩
  · filter_upwards [hψ, hc.eventually h.smooth] with q h1 h2
    exact ((h1.2.1.fderiv_right (by simp)).comp q h1.1).clm_apply (h2.1.comp q h1.1)
  · filter_upwards [hs.eventually hψ, hs.eventually hZ.eventually_nhds,
      hs.eventually (hc.eventually h.smooth), hs.eventually (hc.eventually h.eq_zero),
      hs.eventually (hc.eventually hk.eventually_nhds)] with s ⟨h1, h2, h3, h4⟩ h5 h6 h7 h8
    obtain ⟨h9, h10⟩ := h7 (h5.self_of_nhds.2 rfl)
    refine ⟨by rw [h9, map_zero], fun y => ?_⟩
    have h11 := ((h2.fderiv_right (m := ∞) (by simp)).comp (s, (0 : Space)) h1).differentiableAt
      (by simp) |>.hasFDerivAt.clm_apply
        ((h6.1.comp (s, (0 : Space)) h1).differentiableAt (by simp)).hasFDerivAt
    have h12 : Tendsto k (𝓝 (ψ (s, 0))) (𝓝 (s, 0)) := by
      have h13 := h2.continuousAt.tendsto
      rwa [h3] at h13
    have h13 := (h10 (fderiv ℝ ψ (s, 0) (0, y))).map (S' := {q | q.2 = 0}) h2 (by
      filter_upwards [h8, h12.eventually h5] with x h13 h14 h15
      exact h14.1 (h13.symm ▸ h15))
    rw [h3, isTangentAt_line_iff rfl, map_sub, h4] at h13
    have h14 : fderiv ℝ (fun q => fderiv ℝ k (ψ q) (E (ψ q))) (s, 0) (0, y) =
        fderiv ℝ k (ψ (s, 0)) (fderiv ℝ E (ψ (s, 0)) (fderiv ℝ ψ (s, 0) (0, y))) := by
      refine (DFunLike.congr_fun h11.fderiv _).trans ?_
      simp [h9, fderiv_comp _ (h6.1.differentiableAt (by simp)) (h1.differentiableAt (by simp))]
    rw [h14]
    exact sub_eq_zero.1 h13

end FoamBifolds
