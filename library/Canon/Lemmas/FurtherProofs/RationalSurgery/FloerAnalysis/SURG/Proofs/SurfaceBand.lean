/-
The band about the meridian on the surface of a tube with tunnels.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandStraighten
import Canon.Lemmas.FloerAnalysis.SURG.SurfaceLift
import Canon.Lemmas.FloerAnalysis.SURG.UpperComplement
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.SurfaceCollar

/-!
# The band about the meridian

A piece `|a - a₀| ≤ 2 δ` of the boundary torus without feet is a band on the surface about the
meridian at `a₀`, with the angle about the knot as periodic coordinate `s` and the height
`t = -(a - a₀) / δ`, against the direction of the knot.

## Main definitions and results

* `FloerAnalysis.Surgery.bandPlane`: the band in the three-manifold.
* `FloerAnalysis.Surgery.exists_band`: the band on the Riemann surface.
-/

open scoped Manifold ContDiff Topology Real
open FloerAnalysis.Isotopy (IsBand)
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}

/-- The band coordinates about the meridian at `a₀`, of half width `δ`, in the three-manifold. -/
def bandPlane (T : Knot.Tube K) (a₀ δ : ℝ) (x : ℝ × ℝ) : Y :=
  T 0 (a₀ - δ * clampParam x.2, (Circle.exp x.1 : ℂ))

/-- The band coordinates are smooth. -/
theorem contMDiff_bandPlane (T : Knot.Tube K) (a₀ δ : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (bandPlane T a₀ δ) := by
  refine (T.contMDiff 0).comp (ContMDiff.prodMk ?_ ?_)
  · exact (contDiff_const.sub (contDiff_const.mul
      (contDiff_clampParam.comp contDiff_snd))).contMDiff
  · simp only [Circle.coe_exp]
    exact (Complex.contDiff_exp.comp
      (((Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul contDiff_const)).contMDiff

/-- On the strip the differential of the band coordinates is injective. -/
theorem injective_mfderiv_bandPlane (T : Knot.Tube K) (a₀ : ℝ) {δ : ℝ} (hδ : δ ≠ 0) {x : ℝ × ℝ}
    (hx : |x.2| < 1) : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (bandPlane T a₀ δ) x) := by
  have he : bandPlane T a₀ δ =ᶠ[𝓝 x]
      T 0 ∘ fun y : ℝ × ℝ => (a₀ - δ * y.2, (Circle.exp y.1 : ℂ)) := by
    filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds hx)] with y hy
    simp only [bandPlane, comp_apply, clampParam_of_abs_le (le_of_lt hy)]
  have hA : HasFDerivAt (fun y : ℝ × ℝ => a₀ - δ * y.2)
      (-(δ • ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    (hasFDerivAt_snd.const_mul δ).const_sub a₀
  have hZ : HasFDerivAt (fun y : ℝ × ℝ => (Circle.exp y.1 : ℂ))
      ((ContinuousLinearMap.toSpanSingleton ℝ ((Circle.exp x.1 : ℂ) * Complex.I)).comp
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) x := by
    have h1 : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ))
        ((Circle.exp x.1 : ℂ) * Complex.I) x.1 := by
      simpa only [Circle.coe_exp, Complex.ofReal_one, one_mul, id_eq] using
        (((hasDerivAt_id x.1).ofReal_comp).mul_const Complex.I).cexp
    exact h1.hasFDerivAt.comp x hasFDerivAt_fst
  have hcomp := ((T.contMDiff 0).mdifferentiable (by simp)
      (a₀ - δ * x.2, (Circle.exp x.1 : ℂ))).hasMFDerivAt.comp x
    (hA.hasMFDerivAt.prodMk hZ.hasMFDerivAt)
  rw [he.mfderiv_eq, hcomp.mfderiv]
  refine Injective.comp (g := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0)
    (a₀ - δ * x.2, (Circle.exp x.1 : ℂ))) (T.mfderiv_injective 0 _) ?_
  intro v w hvw
  have h1 : -(δ * (v : ℝ × ℝ).2) = -(δ * (w : ℝ × ℝ).2) := congrArg Prod.fst hvw
  have h2 : ((v : ℝ × ℝ).1) • ((Circle.exp x.1 : ℂ) * Complex.I) =
      ((w : ℝ × ℝ).1) • ((Circle.exp x.1 : ℂ) * Complex.I) := congrArg Prod.snd hvw
  exact Prod.ext
    (smul_left_injective ℝ (mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero) h2)
    (mul_left_cancel₀ hδ (neg_injective h1))

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {t : ℕ}
  {φ : Fin t → E3 → Y} {T : Knot.Tube K} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The piece of the torus of a band without feet lies on the surface. -/
theorem bandPlane_mem_frontier (hφ : IsTunnelCharts T.closedTube φ) {a₀ δ : ℝ} (hδ : 0 < δ)
    (hfeet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) (x : ℝ × ℝ) :
    bandPlane T a₀ δ x ∈ frontier (tunnelBody T φ) := by
  rw [frontier_tunnelBody hφ]
  refine Or.inl ⟨T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩, fun h => hfeet _ _ ?_
    (iUnion_mono (fun i => image_mono fun y (hy : y ∈ tunnelFeet) =>
      (⟨hy.1, hy.2.le⟩ : y ∈ closedFeet)) h)⟩
  rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos hδ, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (abs_clampParam_le _) hδ.le

/-- **The band on the Riemann surface.** -/
theorem exists_band (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {a₀ δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π)
    (hfeet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) :
    ∃ G : ℝ × ℝ → S, IsBand G ∧ ∀ x, level C (Φ (G x)) = bandPlane T a₀ δ x := by
  obtain ⟨γ, hγs, hγ⟩ := exists_contMDiff_lift (X := X) h.isLocalDiffeomorph h.injective
    (contMDiff_bandPlane T a₀ δ) (by
      rw [h.range_level]
      exact range_subset_iff.2 (bandPlane_mem_frontier hφ hδ hfeet))
  set G : ℝ × ℝ → S := Φ.symm ∘ γ with hG
  have hGs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G := Φ.symm.contMDiff.comp hγs
  have hlev : ∀ x, level C (Φ (G x)) = bandPlane T a₀ δ x := fun x => by
    rw [hG, comp_apply, Φ.apply_symm_apply, hγ]
  have hlevi : Injective (level C) := fun _ _ e => congrArg Prod.fst (h.injective e)
  refine ⟨G, ⟨hGs, fun s u => ?_, fun x hx => ?_, fun x y hx hy e => ?_⟩, hlev⟩
  · refine Φ.injective (hlevi ?_)
    refine (hlev _).trans (Eq.trans ?_ (hlev _).symm)
    simp only [bandPlane, Circle.periodic_exp s]
  · have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x) := by
      rw [hG, mfderiv_comp x (Φ.symm.contMDiff.mdifferentiable (by simp) _)
        (hγs.mdifferentiable (by simp) _)]
      refine Injective.comp (g := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) Φ.symm (γ x)) ?_
        (injective_mfderiv_of_level h.isLocalDiffeomorph hγ (hγs.mdifferentiable (by simp) _)
          (injective_mfderiv_bandPlane T a₀ hδ.ne' hx))
      rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) (γ x)).injective
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hGs y) ?_
    set A : (ℝ × ℝ) →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩
  · have e' := congrArg (fun p => level C (Φ p)) e
    simp only [hlev, bandPlane] at e'
    obtain ⟨-, hw, k, hk⟩ := T.injective e'
    rw [clampParam_of_abs_le hx.le, clampParam_of_abs_le hy.le] at hk
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.coe_injective hw)
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ) * (2 * π)| < 2 * π := by
        rw [← hk, abs_lt]
        constructor <;> nlinarith [Real.pi_pos]
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at h1
      have h2 : |k| < 1 := by
        exact_mod_cast (mul_lt_iff_lt_one_left (by positivity : (0 : ℝ) < 2 * π)).1 h1
      rw [abs_lt] at h2
      omega
    rw [hk0, Int.cast_zero, zero_mul] at hk
    exact ⟨mul_left_cancel₀ hδ.ne' (by linarith), m, by linarith⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
