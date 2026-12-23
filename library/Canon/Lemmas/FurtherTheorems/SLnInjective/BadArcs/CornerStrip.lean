/-
A boundary puncture of a surface has a neighbourhood with the coordinates of a strip.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.Strip
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Skein.BigonPunctured
import Canon.Skein.ReducedStated

/-!
# The strip at a boundary puncture

The half-plane without the origin has the coordinates of the strip `[0, 1] × ℝ`.  It is shrunk to
its points at distance less than `3` from the origin, so every chart at a boundary puncture embeds
it in the surface.

## Main definitions

* `FurtherTheorems.SLnInjective.shrink`: the half-plane without the origin is shrunk.

## Main results

* `FurtherTheorems.SLnInjective.isStrip_puncturedHalfPlane`: the coordinates of the strip.
* `FurtherTheorems.SLnInjective.isLocalDiffeomorph_comp_shrink`: the embedding in the surface.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein FurtherTheory.CornerGeneration

/-- The half-plane without the origin has the coordinates of the strip. -/
theorem isStrip_puncturedHalfPlane :
    IsStrip ∅ (fun z : puncturedHalfPlane => ((Skein.Bigon.ofPunctured z).1 : ℝ))
      (fun z => (Skein.Bigon.ofPunctured z).2)
      fun q => Skein.Bigon.toPunctured (projIcc 0 1 zero_le_one q.1, q.2) where
  contMDiff_fst := contMDiff_subtypeVal_Icc.comp
    (contMDiff_fst.comp Skein.Bigon.contMDiff_ofPunctured)
  contMDiff_snd := contMDiff_snd.comp Skein.Bigon.contMDiff_ofPunctured
  contMDiffOn_point := by
    refine Skein.Bigon.contMDiff_toPunctured.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
    · exact contMDiffOn_projIcc.comp contDiff_fst.contMDiff.contMDiffOn fun q hq => hq.1
    · exact contDiff_snd.contMDiff.contMDiffOn
  mem_region z := ⟨(Skein.Bigon.ofPunctured z).1.2, fun _ => notMem_empty _⟩
  point_coord z := by
    rw [projIcc_val]
    exact Skein.Bigon.toPunctured_ofPunctured z
  fst_point q hq := by
    rw [Skein.Bigon.ofPunctured_toPunctured, projIcc_of_mem _ hq.1]
  snd_point q hq := by
    rw [Skein.Bigon.ofPunctured_toPunctured]
  boundary_iff z := by
    rw [← mem_boundary_strip_iff,
      ← Skein.Bigon.puncturedDiffeomorph.image_boundary (by simp)]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rwa [Skein.Bigon.puncturedDiffeomorph_apply, Skein.Bigon.ofPunctured_toPunctured]
    · exact fun h => ⟨_, h, Skein.Bigon.toPunctured_ofPunctured z⟩

/-- The left edge of the strip is the upper boundary ray, the right edge the lower one. -/
theorem ofPunctured_fst_eq_iff (z : puncturedHalfPlane) :
    (((Skein.Bigon.ofPunctured z).1 : ℝ) = 0 ↔ z.1.1 0 = 0 ∧ 0 < z.1.1 1) ∧
      (((Skein.Bigon.ofPunctured z).1 : ℝ) = 1 ↔ z.1.1 0 = 0 ∧ z.1.1 1 < 0) := by
  obtain ⟨p, rfl⟩ : ∃ p, Skein.Bigon.toPunctured p = z := ⟨_, Skein.Bigon.toPunctured_ofPunctured z⟩
  rw [Skein.Bigon.ofPunctured_toPunctured]
  obtain ⟨h0, h1⟩ := Skein.Bigon.toPunctured_val p
  have hp := Real.exp_pos p.2
  have hpi := Real.pi_pos
  have hx := p.1.2
  rw [h0, h1, mul_eq_zero, or_iff_right hp.ne', mul_pos_iff_of_pos_left hp, ← neg_pos, ← mul_neg,
    mul_pos_iff_of_pos_left hp, neg_pos]
  have hs : Real.sin (Real.pi * p.1) = 0 → (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 := fun h => by
    by_contra hne
    push Not at hne
    have h2 := lt_of_le_of_ne hx.1 hne.1.symm
    have h3 := lt_of_le_of_ne hx.2 hne.2
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).ne' h
  refine ⟨⟨fun h => by simp [h], fun ⟨h, h'⟩ => (hs h).resolve_right fun e => ?_⟩,
    ⟨fun h => by simp [h], fun ⟨h, h'⟩ => (hs h).resolve_left fun e => ?_⟩⟩
  · rw [e, mul_one, Real.cos_pi] at h'
    linarith
  · rw [e, mul_zero, Real.cos_zero] at h'
    linarith

/-- The half-plane without the origin, shrunk to its points at distance less than `3` from the
origin. -/
def shrink (z : puncturedHalfPlane) : EuclideanHalfSpace 2 :=
  ⟨(3 : ℝ) • OpenPartialHomeomorph.univUnitBall z.1.1,
    mul_nonneg (by norm_num) (mul_nonneg (by positivity) z.1.2)⟩

/-- The inverse of the shrinking. -/
def unshrink (x : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨OpenPartialHomeomorph.univUnitBall.symm ((3 : ℝ)⁻¹ • x.1),
    mul_nonneg (by positivity) (mul_nonneg (by norm_num) x.2)⟩

/-- Unshrinking is the inverse on the left. -/
theorem unshrink_shrink (z : puncturedHalfPlane) : unshrink (shrink z) = z := by
  refine Subtype.ext ?_
  simp only [unshrink, shrink]
  rw [inv_smul_smul₀ (by norm_num : (3 : ℝ) ≠ 0)]
  exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _)

/-- The shrinking is injective. -/
theorem shrink_injective : Injective shrink := fun z z' h =>
  Subtype.ext (by rw [← unshrink_shrink z, h, unshrink_shrink])

/-- The coordinates are multiplied by a positive number. -/
theorem exists_shrink_apply (z : puncturedHalfPlane) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, (shrink z).1 i = r * z.1.1 i :=
  ⟨3 * (√(1 + ‖z.1.1‖ ^ 2))⁻¹, by positivity, fun i => (mul_assoc _ _ _).symm⟩

/-- The shrinking avoids the origin. -/
theorem shrink_ne_zero (z : puncturedHalfPlane) : shrink z ≠ 0 := by
  obtain ⟨r, hr, h⟩ := exists_shrink_apply z
  refine PuncturedHalfPlane.ne_zero_of_val ?_
  rw [show (shrink z).val 0 = _ from h 0, show (shrink z).val 1 = _ from h 1]
  exact (PuncturedHalfPlane.val_ne_zero_of_ne z.2).imp (mul_ne_zero hr.ne') (mul_ne_zero hr.ne')

/-- Every point at distance less than `3` from the origin is reached. -/
theorem exists_shrink_eq {x : EuclideanHalfSpace 2} (h0 : x ≠ 0) (h : ‖x.1‖ < 3) :
    ∃ z, shrink z = x := by
  have hb : (3 : ℝ)⁻¹ • x.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_ball_zero_iff, norm_smul]
    norm_num
    linarith
  have key : (3 : ℝ) • OpenPartialHomeomorph.univUnitBall (unshrink x).1 = x.1 := by
    simp only [unshrink]
    rw [OpenPartialHomeomorph.univUnitBall.right_inv hb, smul_inv_smul₀ (by norm_num)]
  refine ⟨⟨unshrink x, fun h1 => h0 (Subtype.ext ?_)⟩, Subtype.ext key⟩
  have h2 : (unshrink x).1 = 0 := congrArg Subtype.val h1
  rw [← key, h2, OpenPartialHomeomorph.univUnitBall_apply_zero, smul_zero]
  rfl

/-- The shrinking is smooth. -/
theorem contMDiff_shrink : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ shrink := by
  refine contMDiff_halfPlane_of_val ?_
  exact (OpenPartialHomeomorph.contDiff_univUnitBall.const_smul _).contMDiff.comp
    ((ModelWithCorners.contMDiff (𝓡∂ 2)).comp contMDiff_subtype_val)

/-- The shrinking is regular. -/
theorem bijective_mfderiv_shrink (z : puncturedHalfPlane) :
    Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) shrink z) := by
  have hz : unshrink (shrink z) ≠ 0 := by
    rw [unshrink_shrink]
    exact z.2
  refine Manifold.bijective_mfderiv_of_leftInverse (g := PuncturedHalfPlane.incl ∘ unshrink)
    (contMDiff_shrink.mdifferentiableAt (by simp)) ?_ (.of_forall fun y => ?_) rfl
  · refine MDifferentiableAt.comp _ (((PuncturedHalfPlane.contMDiffOn_incl _ hz).contMDiffAt
      (isOpen_compl_zero.mem_nhds hz)).mdifferentiableAt (by simp)) ?_
    have hb : (3 : ℝ)⁻¹ • (shrink z).1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simp only [shrink]
      rw [inv_smul_smul₀ (by norm_num : (3 : ℝ) ≠ 0)]
      exact OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)
    have h1 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) =>
        OpenPartialHomeomorph.univUnitBall.symm ((3 : ℝ)⁻¹ • x)) (shrink z).1 :=
      ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm _ hb).contDiffAt
        (Metric.isOpen_ball.mem_nhds hb)).comp _ (contDiffAt_id.const_smul _)
    have h2 := h1.contMDiffAt.comp (shrink z)
      (ModelWithCorners.contMDiff (I := 𝓡∂ 2) (n := (∞ : ℕ∞ω))).contMDiffAt
    refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
    rw [contMDiffAt_iff_target]
    exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 h2.continuousAt, h2⟩
  · rw [comp_apply, unshrink_shrink, PuncturedHalfPlane.incl_coe]

section Chart

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {ψ : EuclideanHalfSpace 2 → S}
  (hψ : IsOrientedCorner o ψ)
include hψ

/-- The strip is mapped smoothly to the surface. -/
theorem contMDiff_comp_shrink : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (ψ ∘ shrink) :=
  hψ.1.comp_contMDiff contMDiff_shrink shrink_ne_zero

/-- The edges of the strip are the points over the boundary. -/
theorem mem_boundary_comp_shrink_iff (z : puncturedHalfPlane) :
    ψ (shrink z) ∈ (𝓡∂ 2).boundary S ↔ z ∈ (𝓡∂ 2).boundary puncturedHalfPlane := by
  obtain ⟨r, hr, h⟩ := exists_shrink_apply z
  rw [hψ.2.2.2.1 _ (shrink_ne_zero z), PuncturedHalfPlane.mem_boundary_iff, h, mul_eq_zero,
    or_iff_right hr.ne']

/-- The map is regular. -/
theorem bijective_mfderiv_comp_shrink (z : puncturedHalfPlane) :
    Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (ψ ∘ shrink) z) := by
  rw [mfderiv_comp z (((hψ.1 _ (shrink_ne_zero z)).contMDiffAt
    (isOpen_compl_zero.mem_nhds (shrink_ne_zero z))).mdifferentiableAt (by simp))
    (contMDiff_shrink.mdifferentiableAt (by simp))]
  obtain ⟨A, hA, -⟩ := hψ.2.1 _ (shrink_ne_zero z)
  have h1 : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (shrink z)) := by
    rw [show ⇑(mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ (shrink z)) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective
  exact h1.comp (bijective_mfderiv_shrink z)

/-- **The strip at a boundary puncture.** -/
theorem isLocalDiffeomorph_comp_shrink : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (ψ ∘ shrink) :=
  fun z => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary
    (contMDiff_comp_shrink hψ) (bijective_mfderiv_comp_shrink hψ z)
    (.of_forall fun y hy => (mem_boundary_comp_shrink_iff hψ y).2 hy)

/-- The strip is embedded. -/
theorem isOpenEmbedding_comp_shrink : Topology.IsOpenEmbedding (ψ ∘ shrink) := by
  refine (isLocalDiffeomorph_comp_shrink hψ).isLocalHomeomorph.isOpenEmbedding_of_injective
    fun z z' h => shrink_injective ?_
  have hmem : ∀ z, shrink z ∈ standardHalfDisc \ {0} := fun z => ⟨fun k => ?_, shrink_ne_zero z⟩
  · exact congrArg Subtype.val (hψ.2.2.1.injective (a₁ := ⟨_, hmem z⟩) (a₂ := ⟨_, hmem z'⟩) h)
  · have h1 : ‖OpenPartialHomeomorph.univUnitBall z.1.1‖ < 1 :=
      mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _))
    have h2 : ‖(shrink z).1‖ ≤ 3 := by
      simp only [shrink]
      rw [norm_smul]
      norm_num
      linarith
    exact (PiLp.norm_apply_le (shrink z).1 k).trans h2

/-- **A connected set near the puncture.**  A connected set that meets a half-disc of the chart and
avoids its half-circle lies in the half-disc. -/
theorem subset_image_of_isPreconnected {r : ℝ} (hr : r ≤ 3) {K : Set S} (hK : IsPreconnected K)
    (hne : (K ∩ ψ '' {x | x ≠ 0 ∧ ‖x.1‖ < r}).Nonempty)
    (hd : ∀ x : EuclideanHalfSpace 2, ‖x.1‖ = r → ψ x ∉ K) :
    K ⊆ ψ '' {x | x ≠ 0 ∧ ‖x.1‖ < r} := by
  have hopen : IsOpen (ψ '' {x | x ≠ 0 ∧ ‖x.1‖ < r}) := by
    have h1 : ψ '' {x | x ≠ 0 ∧ ‖x.1‖ < r} = (ψ ∘ shrink) '' {z | ‖(shrink z).1‖ < r} := by
      ext y
      constructor
      · rintro ⟨x, ⟨h0, hx⟩, rfl⟩
        obtain ⟨z, rfl⟩ := exists_shrink_eq h0 (hx.trans_le hr)
        exact ⟨z, hx, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨_, ⟨shrink_ne_zero z, hz⟩, rfl⟩
    rw [h1]
    exact (isOpenEmbedding_comp_shrink hψ).isOpenMap _ (isOpen_lt
      (continuous_norm.comp (continuous_subtype_val.comp contMDiff_shrink.continuous))
      continuous_const)
  have hclosed : IsClosed (ψ '' {x | x ≠ 0 ∧ ‖x.1‖ ≤ r}) := by
    have h1 : ψ '' {x | x ≠ 0 ∧ ‖x.1‖ ≤ r} =
        (standardHalfDisc \ {0}).domRestrict ψ '' {x | ‖x.1.1‖ ≤ r} := by
      ext y
      constructor
      · rintro ⟨x, ⟨h0, hx⟩, rfl⟩
        exact ⟨⟨x, fun k => (PiLp.norm_apply_le x.1 k).trans (hx.trans hr), h0⟩, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨x.2.2, hx⟩, rfl⟩
    rw [h1]
    exact hψ.2.2.1.isClosedMap _ (isClosed_le (continuous_norm.comp
      (continuous_subtype_val.comp continuous_subtype_val)) continuous_const)
  refine hK.subset_left_of_subset_union hopen hclosed.isOpen_compl (disjoint_left.2 ?_)
    (fun y hy => ?_) hne
  · rintro _ ⟨x, ⟨h0, hx⟩, rfl⟩ h1
    exact h1 ⟨x, ⟨h0, hx.le⟩, rfl⟩
  by_contra hy'
  rw [mem_union, mem_compl_iff, not_or, not_not] at hy'
  obtain ⟨h1, x, ⟨h0, hx⟩, rfl⟩ := hy'
  exact hd x (hx.eq_of_not_lt fun h2 => h1 ⟨x, ⟨h0, h2⟩, rfl⟩) hy

end Chart

end FurtherTheorems.SLnInjective
