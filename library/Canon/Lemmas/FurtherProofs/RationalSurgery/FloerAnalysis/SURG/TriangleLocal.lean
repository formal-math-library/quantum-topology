/-
The thin families next to the crossings of the lower circles with the coarse picture.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleCircles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleWindows

/-!
# The thin families next to a crossing

Next to a core both thin families are small graphs in the coordinates of the tunnel.  Next to the
longitude, off the origin, the middle curve is a small graph over it and the third family is the
longitude itself; next to the meridian the middle curve is a small graph over it, being its own
inverse, and the third family is away.  So a lower circle meets them once in each window.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold Manifold3 HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- A scalar comes out of an area. -/
theorem signedArea_smul_right (u v : ℂ) (c : ℝ) : signedArea u (c • v) = c * signedArea u v := by
  simp [signedArea]
  ring

namespace TriangleFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The coordinates along the meridian are local diffeomorphisms on the cross. -/
theorem isLocalDiffeomorphAt_meridianChart {p : ℝ × ℝ}
    (hp : (p.2, p.1 / (2 * Real.pi)) ∈ cross F.radius) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ F.meridianChart p := by
  set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')))) with hL
  have hL' : ∀ q : ℝ × ℝ, L q = (q.2, q.1 / (2 * Real.pi)) := fun q => by
    simp [hL, div_eq_mul_inv]
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ L p :=
    L.toDiffeomorph.isLocalDiffeomorph p
  have h2 := IsLocalDiffeomorphAt.comp (hf := h1) (g := F.torus)
    (hg := F.torus_isLocalDiffeomorphAt (L p) (by rwa [hL']))
  rwa [show F.torus ∘ L = F.meridianChart from funext fun q => by
    simp [meridianChart, hL']] at h2

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- The coordinates along the longitude turn a horizontal step into one along the longitude. -/
theorem mfderiv_longitudeChart (u₀ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.longitudeChart (u₀ * (2 * Real.pi), 0) ((1 : ℝ), (0 : ℝ)) =
      ((2 * Real.pi)⁻¹ : ℝ) •
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (u₀, 0) ((1 : ℝ), (0 : ℝ)) : ℂ) := by
  have hu : u₀ * (2 * Real.pi) / (2 * Real.pi) = u₀ := by field_simp
  have h1 := curveVelocity_comp (G := F.longitudeChart) (q := fun s => (s, (0 : ℝ)))
    (θ := u₀ * (2 * Real.pi)) ((F.isLocalDiffeomorphAt_longitudeChart
      (F.longitude_mem_cross _)).mdifferentiableAt (by simp))
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0 : ℝ))) EventuallyEq.rfl
  have h2 := curveVelocity_comp (G := F.torus) (q := fun s => (s / (2 * Real.pi), (0 : ℝ)))
    (θ := u₀ * (2 * Real.pi)) ((F.torus_isLocalDiffeomorphAt _
      (F.longitude_mem_cross _)).mdifferentiableAt (by simp))
    (((hasDerivAt_id' _).div_const _).prodMk (hasDerivAt_const _ (0 : ℝ)))
    (c := F.longitudeChart ∘ fun s => (s, (0 : ℝ))) (Eventually.of_forall fun s => rfl)
  have h3 := h1.symm.trans h2
  have h4 := (Isotopy.bandDeriv F.torus (u₀, 0)).map_smul ((2 * Real.pi)⁻¹ : ℝ) ((1 : ℝ), (0 : ℝ))
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Isotopy.bandDeriv] at h4
  refine h3.trans (Eq.trans ?_ h4)
  rw [one_div]
  congr 2
  exact Prod.ext hu rfl

omit [RiemannSurface S] in
/-- The coordinates along the meridian turn a horizontal step into one along the meridian. -/
theorem mfderiv_meridianChart (v₀ : ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.meridianChart (v₀ * (2 * Real.pi), 0) ((1 : ℝ), (0 : ℝ)) =
      ((2 * Real.pi)⁻¹ : ℝ) •
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F.torus (0, v₀) ((0 : ℝ), (1 : ℝ)) : ℂ) := by
  have hv : v₀ * (2 * Real.pi) / (2 * Real.pi) = v₀ := by field_simp
  have h1 := curveVelocity_comp (G := F.meridianChart) (q := fun s => (s, (0 : ℝ)))
    (θ := v₀ * (2 * Real.pi)) ((F.isLocalDiffeomorphAt_meridianChart
      (F.meridian_mem_cross _)).mdifferentiableAt (by simp))
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0 : ℝ))) EventuallyEq.rfl
  have h2 := curveVelocity_comp (G := F.torus) (q := fun s => ((0 : ℝ), s / (2 * Real.pi)))
    (θ := v₀ * (2 * Real.pi)) ((F.torus_isLocalDiffeomorphAt _
      (F.meridian_mem_cross _)).mdifferentiableAt (by simp))
    ((hasDerivAt_const _ (0 : ℝ)).prodMk ((hasDerivAt_id' _).div_const _))
    (c := F.meridianChart ∘ fun s => (s, (0 : ℝ))) (Eventually.of_forall fun s => rfl)
  have h3 := h1.symm.trans h2
  have h4 := (Isotopy.bandDeriv F.torus (0, v₀)).map_smul ((2 * Real.pi)⁻¹ : ℝ) ((0 : ℝ), (1 : ℝ))
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Isotopy.bandDeriv] at h4
  refine h3.trans (Eq.trans ?_ h4)
  rw [one_div]
  congr 2
  exact Prod.ext rfl hv

end TriangleFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
