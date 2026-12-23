/-
Cobordisms on which the time has no local minima give ribbon discs.
-/
import Canon.Knot.RibbonKnot
import Canon.Lemmas.Knot.BallSurfaceChart
import Canon.Lemmas.Knot.RadialPush
import Canon.Lemmas.Manifold.LeviFormMaximum
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.RibbonTime
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.SlabNorm

/-!
# Ribbon discs from cobordisms

The distance from the centre on the surface in the ball is an affine decreasing function of the
time.  So a disc is ribbon if the time is a Morse function without local minima on its cobordism.

## Main results

* `FurtherProofs.DiscPair.isRibbonDisc_ballSurface`.
-/

noncomputable section

open Knot FarFloer.HaydenSundberg Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace FurtherProofs.DiscPair

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The point of `ℝ³ × ℝ` that corresponds to a point of the ball. -/
def ballToSlab (y : EuclideanSpace ℝ (Fin 4)) : E3 × ℝ :=
  (stereoProj (‖y‖⁻¹ • y), 2 * (1 - ‖y‖))

theorem ballToSlab_slabToBall {p : E3 × ℝ} (hp : p.2 < 2) : ballToSlab (slabToBall p) = p := by
  refine Prod.ext (stereoProj_normalize_smul_stereoInv (by linarith) p.1) ?_
  rw [ballToSlab, norm_slabToBall_eq hp]
  ring

theorem contDiffAt_ballToSlab {p : E3 × ℝ} (hp : p.2 < 2) :
    ContDiffAt ℝ ∞ ballToSlab (slabToBall p) := by
  have hne : slabToBall p ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_slabToBall_eq hp]; linarith)
  exact (contDiffAt_stereoProj_normalize (by linarith) p.1).prodMk
    (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_norm ℝ hne)))

/-- At a local minimum the second derivative is not negative. -/
theorem hessian_nonneg_of_isLocalMin {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {q : F} (hf : ContDiffAt ℝ 2 f q) (h : IsLocalMin f q) (v : F) :
    0 ≤ fderiv ℝ (fderiv ℝ f) q v v := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => q + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add q
  have hq : Tendsto (fun s : ℝ => q + s • v) (𝓝 0) (𝓝 q) := by
    simpa using (hl 0).continuousAt.tendsto
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => -f (q + s • v))
      (-fderiv ℝ f (q + s • v) v) s := by
    filter_upwards [hq.eventually (hf.eventually (by simp))] with s hs
    exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hl s)).neg
  have h2 : HasDerivAt (fun s : ℝ => -fderiv ℝ f (q + s • v) v)
      (-fderiv ℝ (fderiv ℝ f) q v v) 0 := by
    have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) q) (q + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    have hd' : HasDerivAt (fun s : ℝ => fderiv ℝ f (q + s • v)) (fderiv ℝ (fderiv ℝ f) q v) 0 :=
      hd.comp_hasDerivAt 0 (hl 0)
    have he : HasFDerivAt (fun A : F →L[ℝ] ℝ => A v) (ContinuousLinearMap.apply ℝ ℝ v)
        (fderiv ℝ f (q + (0 : ℝ) • v)) := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt
    exact (he.comp_hasDerivAt 0 hd').neg
  have h3 : IsLocalMax (fun s : ℝ => -f (q + s • v)) 0 := by
    filter_upwards [hq.eventually h] with s hs
    simpa using hs
  linarith [(h3.eq_zero_and_nonpos_of_hasDerivAt h1 h2).2]

variable {n : ℕ} {L : Link 𝓘(ℝ, E3) E3 n} {E : Link 𝓘(ℝ, E3) E3 0}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **A disc is ribbon** if the time is a Morse function without local minima on its cobordism. -/
theorem isRibbonDisc_ballSurface (hn : n = 1) {C : LinkCobordism L E}
    (h : IsProperBallSurface K C.ballSurface 0) (hC : IsRibbonTime C.carrier) :
    IsRibbonDisc K C.ballSurface := by
  subst hn
  have hmem : ∀ y ∈ C.ballSurface, ∃ p ∈ C.carrier, 0 ≤ p.2 ∧ p.2 < 1 ∧ slabToBall p = y := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp.1, hp.2.1, C.snd_lt_one_of_mem_surface hp, rfl⟩
  refine ⟨h, fun h0 => ?_, fun V φ hV hφ hVS q hq hinj hcrit => ?_, fun y hy hy1 hmax => ?_⟩
  · obtain ⟨p, -, -, hp, he⟩ := hmem _ h0
    have := norm_slabToBall_eq (show p.2 < 2 by linarith)
    rw [he, norm_zero] at this
    linarith
  · have hV' : ∀ᶠ r in 𝓝 q, r ∈ V := hV.mem_nhds hq
    have hψ : ∀ r ∈ V, ballToSlab (φ r) ∈ C.carrier ∧ slabToBall (ballToSlab (φ r)) = φ r ∧
        ‖φ r‖ = 1 - (ballToSlab (φ r)).2 / 2 := fun r hr => by
      obtain ⟨p, hp, -, hp1, he⟩ := hmem _ (hVS hr)
      have hp2 : p.2 < 2 := by linarith
      rw [← he, ballToSlab_slabToBall hp2]
      exact ⟨hp, rfl, norm_slabToBall_eq hp2⟩
    have hφq := hφ.contDiffAt hV'
    have hψq : ContDiffAt ℝ ∞ (fun r => ballToSlab (φ r)) q := by
      obtain ⟨p, -, -, hp1, he⟩ := hmem _ (hVS hq)
      have hb := contDiffAt_ballToSlab (show p.2 < 2 by linarith)
      rw [he] at hb
      exact hb.comp q hφq
    have hd := hψq.differentiableAt (by simp)
    have hi : Injective (fderiv ℝ (fun r => ballToSlab (φ r)) q) := by
      have he : φ =ᶠ[𝓝 q] slabToBall ∘ fun r => ballToSlab (φ r) :=
        hV'.mono fun r hr => (hψ r hr).2.1.symm
      rw [he.fderiv_eq, fderiv_comp q (contDiff_slabToBall.differentiable (by simp) _) hd] at hinj
      exact Injective.of_comp hinj
    have hn : (fun r => ‖φ r‖) =ᶠ[𝓝 q]
        fun r => 1 + (-(1 / 2) : ℝ) • (fun r => (ballToSlab (φ r)).2) r := by
      filter_upwards [hV'] with r hr
      rw [(hψ r hr).2.2, smul_eq_mul]
      ring
    have hn' : fderiv ℝ (fun r => ‖φ r‖) =ᶠ[𝓝 q]
        (-(1 / 2) : ℝ) • fderiv ℝ fun r => (ballToSlab (φ r)).2 := by
      refine hn.fderiv.trans (.of_forall fun r => ?_)
      rw [fderiv_const_add]
      exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun r => (ballToSlab (φ r)).2)
        (-(1 / 2) : ℝ)) r
    obtain ⟨hH, -⟩ := hC _ q ⟨hψq, hi, hV'.mono fun r hr => (hψ r hr).1⟩ (by
      rw [hn'.self_of_nhds, Pi.smul_apply] at hcrit
      exact (smul_eq_zero.1 hcrit).resolve_left (by norm_num))
    rw [hn'.fderiv_eq, congrFun (fderiv_const_smul_field (𝕜 := ℝ)
      (f := fderiv ℝ fun r => (ballToSlab (φ r)).2) (-(1 / 2) : ℝ)) q]
    exact fun v w hvw => hH (smul_right_injective _ (by norm_num : (-(1 / 2) : ℝ) ≠ 0) hvw)
  · obtain ⟨p, hp, -, hp1, rfl⟩ := hmem _ hy
    have hp0 : 0 < p.2 := by
      rw [norm_slabToBall_eq (by linarith)] at hy1
      linarith
    obtain ⟨V, χ, hχ, q, hq, rfl⟩ := C.exists_chart' p hp
    have hχq := hχ.contDiffOn.contDiffAt (hχ.isOpen.mem_nhds hq)
    have hf : ContDiffAt ℝ ∞ (fun r => (χ r).2) q := hχq.snd
    have hev : ∀ᶠ r in 𝓝 q, χ r ∈ C.carrier ∧ 0 < (χ r).2 ∧ (χ r).2 < 1 := by
      filter_upwards [hχ.isOpen.mem_nhds hq, hf.continuousAt.eventually_const_lt hp0,
        hf.continuousAt.eventually_lt_const hp1] with r hr h0 h1
      exact ⟨hχ.mapsTo hr, h0, h1⟩
    have hmin : IsLocalMin (fun r => (χ r).2) q := by
      have ht : Tendsto (slabToBall ∘ χ) (𝓝 q) (𝓝[C.ballSurface] slabToBall (χ q)) :=
        tendsto_nhdsWithin_iff.2 ⟨(contDiff_slabToBall.continuous.continuousAt.comp
          hχq.continuousAt), hev.mono fun r hr => ⟨χ r, ⟨hr.1, hr.2.1.le, hr.2.2.le⟩, rfl⟩⟩
      filter_upwards [ht.eventually hmax, hev] with r hr hr'
      rw [comp_apply, norm_slabToBall_eq (by linarith), norm_slabToBall_eq (by linarith)] at hr
      linarith
    obtain ⟨-, v, hv⟩ := hC χ q ⟨hχq, hχ.injective_fderiv hq, hev.mono fun r hr => hr.1⟩
      hmin.fderiv_eq_zero
    exact (hessian_nonneg_of_isLocalMin (hf.of_le (WithTop.coe_le_coe.2 le_top)) hmin v).not_gt hv

end FurtherProofs.DiscPair

end
