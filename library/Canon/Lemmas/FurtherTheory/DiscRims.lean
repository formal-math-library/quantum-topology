/-
Lemmas only: an embedded disc is reparametrised to agree with a given circle on its rim.
-/
import Mathlib

/-!
# Discs with a given rim

A homeomorphism of the circle extends to the plane along the rays from the origin, so an embedded
disc whose rim is a given embedded circle is reparametrised to agree with it there.

## Main results

* `FurtherTheory.exists_embedding_eqOn_circle`.
-/

open Set Function Metric Topology

noncomputable section

namespace FurtherTheory

/-- The extension of a self-map of the circle to the plane along the rays from the origin. -/
theorem exists_radialExtension (h : Circle ≃ₜ Circle) :
    ∃ G : ℂ → ℂ, Continuous G ∧ Injective G ∧ (∀ z, ‖G z‖ = ‖z‖) ∧ Surjective G ∧
      ∀ u : Circle, G u = h u := by
  classical
  have key : ∀ k : Circle ≃ₜ Circle, ∃ G : ℂ → ℂ, Continuous G ∧ (∀ z, ‖G z‖ = ‖z‖) ∧
      ∀ (r : ℝ) (u : Circle), 0 ≤ r → G (r • (u : ℂ)) = r • (k u : ℂ) := fun k => by
    refine ⟨fun z => ‖z‖ • (k (Circle.exp (Complex.arg z)) : ℂ), ?_, fun z => by
      rw [norm_smul, norm_norm, Circle.norm_coe, mul_one], fun r u hr => ?_⟩
    · refine continuous_iff_continuousAt.2 fun z => ?_
      rcases eq_or_ne z 0 with rfl | hz
      · rw [ContinuousAt, norm_zero, zero_smul]
        exact squeeze_zero_norm (fun w =>
          (by rw [norm_smul, norm_norm, Circle.norm_coe, mul_one] : _ ≤ ‖w‖)) tendsto_norm_zero
      · have he : ∀ w : ℂ, w ≠ 0 → (Circle.exp (Complex.arg w) : ℂ) = (‖w‖ : ℂ)⁻¹ * w :=
          fun w hw => by
            rw [Circle.coe_exp, eq_inv_mul_iff_mul_eq₀ (by simpa using hw),
              Complex.norm_mul_exp_arg_mul_I]
        have hc : ContinuousAt (fun w : ℂ => Circle.exp (Complex.arg w)) z :=
          IsEmbedding.subtypeVal.continuousAt_iff.2 <|
            (((Complex.continuous_ofReal.comp continuous_norm).continuousAt.inv₀
              (by simpa using hz)).mul continuousAt_id).congr
              ((isOpen_ne.eventually_mem hz).mono fun w hw => (he w hw).symm)
        exact continuous_norm.continuousAt.smul
          ((continuous_subtype_val.comp k.continuous).continuousAt.comp hc)
    · rcases hr.eq_or_lt with rfl | hr
      · simp
      · have hn : ‖r • (u : ℂ)‖ = r := by
          rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
        show ‖r • (u : ℂ)‖ • (k (Circle.exp (Complex.arg (r • (u : ℂ)))) : ℂ) = _
        rw [hn, show Complex.arg (r • (u : ℂ)) = Complex.arg (u : ℂ) by
          rw [Complex.real_smul]; exact Complex.arg_real_mul _ hr, Circle.exp_arg]
  obtain ⟨G, hG, hGn, hGe⟩ := key h
  obtain ⟨K, -, -, hKe⟩ := key h.symm
  have hdec : ∀ z : ℂ, z = ‖z‖ • (Circle.exp (Complex.arg z) : ℂ) := fun z => by
    rw [Circle.coe_exp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  refine ⟨G, hG, LeftInverse.injective (g := K) fun z => ?_, hGn, fun z => ⟨K z, ?_⟩,
    fun u => by simpa using hGe 1 u zero_le_one⟩
  · conv_lhs => rw [hdec z, hGe _ _ (norm_nonneg z), hKe _ _ (norm_nonneg z), h.symm_apply_apply]
    exact (hdec z).symm
  · conv_lhs => rw [hdec z, hKe _ _ (norm_nonneg z), hGe _ _ (norm_nonneg z), h.apply_symm_apply]
    exact (hdec z).symm

/-- An embedded disc with the same rim as a given embedded circle is one which agrees with it
there. -/
theorem exists_embedding_eqOn_circle {X : Type*} [TopologicalSpace X] [T2Space X] {d : ℂ → X}
    {a : Circle → X} (hd : ContinuousOn d (closedBall 0 1)) (hdi : InjOn d (closedBall 0 1))
    (ha : Continuous a) (hai : Injective a) (him : range a = d '' sphere 0 1) :
    ∃ F : closedBall (0 : ℂ) 1 → X, IsEmbedding F ∧ range F = d '' closedBall 0 1 ∧
      (∀ z, F z ∈ range a ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = a u := by
  have hmem : ∀ u : Circle, (u : ℂ) ∈ sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 u.norm_coe
  have hb : Continuous fun u : Circle => d u :=
    hd.comp_continuous continuous_subtype_val fun u => sphere_subset_closedBall (hmem u)
  have hbi : Injective fun u : Circle => d u := fun u v e =>
    Subtype.ext (hdi (sphere_subset_closedBall (hmem u)) (sphere_subset_closedBall (hmem v)) e)
  have hex : ∀ u, ∃ w : Circle, d w = a u := fun u => by
    obtain ⟨w, hw, e⟩ := him.le (mem_range_self u)
    exact ⟨⟨w, hw⟩, e⟩
  choose w hw using hex
  have hwc : Continuous w := (hb.isClosedEmbedding hbi).isEmbedding.continuous_iff.2
    (ha.congr fun u => (hw u).symm)
  have hwb : Bijective w := ⟨fun u v e => hai ((hw u).symm.trans (e ▸ hw v)), fun v => by
    obtain ⟨u, e⟩ := him.ge (mem_image_of_mem d (hmem v))
    exact ⟨u, hbi ((hw u).trans e)⟩⟩
  obtain ⟨G, hG, hGi, hGn, hGs, hGe⟩ :=
    exists_radialExtension
      ((hwc.isClosedEmbedding hwb.1).isEmbedding.toHomeomorphOfSurjective hwb.2)
  have hGm : MapsTo G (closedBall 0 1) (closedBall 0 1) := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rwa [hGn]
  have hFc : Continuous fun z : closedBall (0 : ℂ) 1 => d (G z) :=
    hd.comp_continuous (hG.comp continuous_subtype_val) fun z => hGm z.2
  refine ⟨fun z => d (G z), (hFc.isClosedEmbedding fun y z e =>
    Subtype.ext (hGi (hdi (hGm y.2) (hGm z.2) e))).isEmbedding, ?_, fun z => ?_, fun z u e => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun z => mem_image_of_mem d (hGm z.2)) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := hGs y
    exact ⟨⟨z, by rwa [mem_closedBall_zero_iff, ← hGn, ← mem_closedBall_zero_iff]⟩, rfl⟩
  · rw [him, hdi.mem_image_iff sphere_subset_closedBall (hGm z.2), mem_sphere_zero_iff_norm, hGn]
  · show d (G z) = a u
    rw [e, hGe]
    exact hw u

end FurtherTheory

end
