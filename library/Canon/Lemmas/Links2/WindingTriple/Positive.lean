/-
Orientations of winding regions.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.Links2.WindingTriple.Torus
import Canon.Lemmas.Links2.WindingTriple.Turns

/-!
# Orientations of winding regions

In the coordinates of the plane with the height as real and the angle as imaginary part a winding
region is an immersion of a strip.  So it preserves or reverses the orientation, and exactly one of
the two directions of its circles makes it positive.  In a positive region a curve that goes up
crosses the meridian with the sign `1`.

## Main results

* `Published2.WindingTriple.WindingRegion.isPositive_reverse_iff`: the reversed region.
* `Published2.WindingTriple.WindingRegion.IsPositive.crossingSign_eq_one`: the crossing.
-/

open scoped Manifold ContDiff Real Topology
open Set FloerAnalysis HeegaardFloer

noncomputable section

namespace Published2.WindingTriple.WindingRegion

attribute [local instance] SmoothEmbedding.isManifold_real

/-- The coordinates of the annulus: the height is the real part and the angle the imaginary part. -/
def annulusCoord (z : ℂ) : Circle × Icc (0 : ℝ) 1 :=
  (Circle.exp z.im, projIcc 0 1 zero_le_one z.re)

/-- The coordinates are smooth. -/
theorem contMDiffAt_annulusCoord {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡∂ 1)) ∞ annulusCoord z :=
  (contMDiff_circleExp.contMDiffAt.comp z Complex.imCLM.contDiff.contMDiff.contMDiffAt).prodMk
    (((contMDiffOn_projIcc (n := ∞) (x := (0 : ℝ)) (y := 1)).contMDiffAt
      (Icc_mem_nhds hz.1 hz.2)).comp z Complex.reCLM.contDiff.contMDiff.contMDiffAt)

/-- The coordinates have an invertible differential. -/
theorem bijective_mfderiv_annulusCoord {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) ((𝓡 1).prod (𝓡∂ 1)) annulusCoord z) := by
  have h := (TorusWinding.hasMFDerivAt_band hz).mfderiv
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (TorusWinding.band ∘ annulusCoord) z = _ at h
  rw [mfderiv_comp z (TorusWinding.band.contMDiff.mdifferentiableAt (by simp))
    ((contMDiffAt_annulusCoord hz).mdifferentiableAt (by simp))] at h
  refine ((TorusWinding.band.bijective_mfderiv _).of_comp_iff' _).1 ?_
  rw [← ContinuousLinearMap.coe_comp]
  exact h ▸ Function.bijective_id

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} (R : WindingRegion a b)

/-- The strip that is mapped to the interior of the region. -/
private def strip : Set ℂ := {z | z.re ∈ Ioo 0 1}

/-- The region in the coordinates of the strip. -/
private def param : ℂ → S := R.band ∘ annulusCoord

/-- The Jacobian of the region in the coordinates of the strip. -/
private def jacobian (z : ℂ) : ℝ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) R.param z : ℂ →L[ℝ] ℂ).det

/-- The region is smooth in the coordinates. -/
private theorem contMDiffAt_param {z : ℂ} (hz : z ∈ strip) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ R.param z :=
  (R.band.contMDiff _).comp z (contMDiffAt_annulusCoord hz)

/-- The Jacobian has no zero. -/
private theorem jacobian_ne_zero {z : ℂ} (hz : z ∈ strip) : R.jacobian z ≠ 0 := fun h0 => by
  have hlt := LinearMap.bot_lt_ker_of_det_eq_zero h0
  rw [LinearMap.ker_eq_bot.2] at hlt
  · exact lt_irrefl _ hlt
  · have hb : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) R.param z) := by
      rw [param, mfderiv_comp z (R.band.contMDiff.mdifferentiableAt (by simp))
        ((contMDiffAt_annulusCoord hz).mdifferentiableAt (by simp))]
      exact (R.band.bijective_mfderiv _).injective.comp
        (bijective_mfderiv_annulusCoord hz).injective
    exact hb

/-- The conjugate of a point of the strip lies in the strip. -/
private theorem conj_mem_strip {z : ℂ} (hz : z ∈ strip) : (starRingEnd ℂ) z ∈ strip := by
  simpa [strip] using hz

/-- The Jacobian of the reversed region. -/
private theorem jacobian_reverse {z : ℂ} (hz : z ∈ strip) :
    R.reverse.jacobian z = -R.jacobian ((starRingEnd ℂ) z) := by
  have hrev : R.reverse.param = R.param ∘ Complex.conjCLE := funext fun z =>
    congrArg R.band (Prod.ext (Circle.exp_neg z.im).symm rfl)
  have h1 := det_mfderiv_comp (g := R.param) (f := Complex.conjCLE) (x := z)
    ((R.contMDiffAt_param (conj_mem_strip hz)).mdifferentiableAt (by simp))
    Complex.conjCLE.differentiableAt.mdifferentiableAt
  rw [jacobian, hrev, h1, mfderiv_eq_fderiv, Complex.conjCLE.fderiv]
  have h2 : ((Complex.conjCLE : ℂ →L[ℝ] ℂ)).det = -1 := Complex.det_conjAe
  erw [h2]
  exact mul_neg_one _

/-- The places of the strip with positive Jacobian are an open set. -/
private theorem isOpen_jacobian_pos : IsOpen (strip ∩ {z | 0 < R.jacobian z}) :=
  isOpen_iff_mem_nhds.2 fun z hz =>
    have hU : strip ∈ 𝓝 z := (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hz.1
    Filter.inter_mem hU (eventually_det_mfderiv_pos
      (Filter.eventually_of_mem hU fun _ h => R.contMDiffAt_param h) hz.2)

/-- **Exactly one of the two directions of the circles makes a winding region positive.** -/
theorem isPositive_reverse_iff : R.reverse.IsPositive ↔ ¬ R.IsPositive := by
  have hneg : R.reverse.IsPositive ↔ ∀ z ∈ strip, R.jacobian z < 0 := by
    constructor
    · intro h z hz
      have h1 : 0 < R.reverse.jacobian _ := h _ (conj_mem_strip hz)
      rw [jacobian_reverse R (conj_mem_strip hz), Complex.conj_conj] at h1
      exact neg_pos.1 h1
    · exact fun h z hz => (neg_pos.2 (h _ (conj_mem_strip hz))).trans_eq
        (R.jacobian_reverse hz).symm
  have hN : IsOpen (strip ∩ {z | R.jacobian z < 0}) := by
    convert R.reverse.isOpen_jacobian_pos.preimage Complex.continuous_conj using 1
    ext z
    refine ⟨fun h => ⟨conj_mem_strip h.1, ?_⟩, fun h => ?_⟩
    · rw [mem_ofPred_eq, jacobian_reverse R (conj_mem_strip h.1), Complex.conj_conj]
      exact neg_pos.2 h.2
    · have hz : z ∈ strip := Complex.conj_conj z ▸ conj_mem_strip h.1
      have h1 : 0 < R.reverse.jacobian _ := h.2
      rw [jacobian_reverse R (conj_mem_strip hz), Complex.conj_conj] at h1
      exact ⟨hz, neg_pos.1 h1⟩
  have hc : IsPreconnected strip :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).isPreconnected
  rw [hneg]
  refine ⟨fun h h' => ?_, fun h z hz => ?_⟩
  · have hz : (1 / 2 : ℂ) ∈ strip := by norm_num [strip]
    exact lt_asymm (h _ hz) (h' _ hz)
  · rcases hc.subset_or_subset R.isOpen_jacobian_pos hN
      (disjoint_left.2 fun z h h' => lt_asymm (show 0 < R.jacobian z from h.2) h'.2)
      (fun z hz => (R.jacobian_ne_zero hz).lt_or_gt.symm.imp (⟨hz, ·⟩) (⟨hz, ·⟩)) with h' | h'
    · exact absurd (fun z hz => (h' hz).2) h
    · exact (h' hz).2

variable {R}

/-- A curve that goes up in a positive winding region crosses the meridian, run by increasing
angles, with the sign `1`. -/
theorem IsPositive.crossingSign_eq_one (hR : R.IsPositive) {c : Circle → S} {s z : Circle}
    {g : ℝ → ℝ} {v : ℝ} (hg : HasDerivAt g v 0) (hv : 0 < v) (h0 : g 0 = 1 / 2)
    (hc : ∀ᶠ θ in 𝓝 0, c (s * Circle.exp θ) = R.band (z, projIcc 0 1 zero_le_one (g θ))) :
    crossingSign c R.band.core s z = 1 := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective z
  set z₀ : ℂ := ⟨1 / 2, θ₀⟩
  have hz₀ : z₀ ∈ strip := by norm_num [strip, z₀]
  have hF : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) R.param z₀ :=
    (R.contMDiffAt_param hz₀).mdifferentiableAt (by simp)
  have key : ∀ {e : Circle → S} {t : Circle} {f : ℝ → ℂ} {w : ℂ}, HasDerivAt f w 0 → f 0 = z₀ →
      (fun θ => e (t * Circle.exp θ)) =ᶠ[𝓝 0] R.param ∘ f →
      velocity e t = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) R.param z₀ w := fun {e t f w} hf h0 he => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (R.param ∘ f) 0 _ :=
      HasMFDerivAt.comp 0 (h0 ▸ hF.hasMFDerivAt) hf.hasFDerivAt.hasMFDerivAt
    have h2 := h1.congr_of_eventuallyEq he
    rw [MOV.velocity_eq_mfderiv h2.mdifferentiableAt, h2.mfderiv]
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) R.param (f 0)) (one_smul ℝ w)).trans (by rw [h0])
  have e1 : velocity c s = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) R.param z₀ (v : ℂ) := by
    refine key (f := fun θ => g θ + θ₀ * Complex.I) (hg.ofReal_comp.add_const _) ?_ ?_
    · apply Complex.ext <;> simp [h0, z₀]
    · filter_upwards [hc] with θ h
      simpa [param, annulusCoord] using h
  have e2 : velocity R.band.core (Circle.exp θ₀) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) R.param z₀ Complex.I := by
    refine key (f := fun θ => z₀ + θ * Complex.I) ?_ ?_ ?_
    · simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).const_add z₀
    · simp
    · refine Filter.Eventually.of_forall fun θ => congrArg R.band (Prod.ext ?_ ?_)
      · simp [annulusCoord, z₀, Circle.exp_add]
      · norm_num [annulusCoord, z₀, projIcc]
  have h1 : ((starRingEnd ℂ) (velocity c s) * velocity R.band.core (Circle.exp θ₀)).im =
      R.jacobian z₀ * v := by
    rw [e1, e2]
    exact (MOV.im_conj_mul_apply _ _ _).trans (congrArg (R.jacobian z₀ * ·) (by simp))
  have h2 : 0 < R.jacobian z₀ := hR z₀ hz₀
  rw [crossingSign, h1, sign_pos (mul_pos h2 hv), SignType.coe_one]

end Published2.WindingTriple.WindingRegion
