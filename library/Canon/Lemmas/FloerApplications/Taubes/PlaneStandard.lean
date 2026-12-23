/-
The standard parametrisation of the translates of the hyperboloid plane.
-/
import Canon.Lemmas.FloerApplications.Taubes.GivenSign
import Canon.Lemmas.FloerApplications.Taubes.PlaneChart
import Canon.Lemmas.FloerApplications.Taubes.PlanePullback

/-!
# The standard parametrisation

The once punctured sphere with the map of the plane, moved up, parametrises a translate.  Its
coordinate is forced to be the coordinate of the sphere, so the end coordinate at infinity has the
real part `log |w| / 2π`.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.exists_standard_parametrisation`.
-/

open scoped Manifold ContDiff Topology
open Set Filter EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- **The plane moved up parametrises the translate**: it is immersed, has one puncture, and in
every coordinate of it the real part of the end coordinate depends on the modulus alone. -/
theorem exists_standard_parametrisation (c : ℝ) :
    ∃ u : ↥(translate c planeCurrent).support → Parametrisation Space3,
      Parametrises form adaptedStructure (Finsupp.single (range circle) 1) 0
        (translate c planeCurrent) u ∧
      (∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z)) ∧
      ∀ k, ∀ p ∈ (u k).punctures, ∀ P : PlaneChart (u k), ∀ s t : ℝ,
        P.point (phase (-s) (-t)) ∈ (chartAt ℂ p).source ∧
          (endCoordinate (u k) p 1 (P.point (phase (-s) (-t)))).re = s := by
  classical
  set S := (fun q : ℝ × Space3 => (q.1 + c, q.2)) '' range planeFun
  have h𝒞 : translate c planeCurrent = Finsupp.single S 1 := Finsupp.mapDomain_single
  have hsupp : (translate c planeCurrent).support = {S} := by
    rw [h𝒞, Finsupp.support_single _ one_ne_zero]
  have huniq : ∀ k : ↥(translate c planeCurrent).support, (k : Set (ℝ × Space3)) = S := fun k =>
    Finset.mem_singleton.1 (hsupp ▸ k.2)
  have hsum : ∀ f : ↥(translate c planeCurrent).support → Set Space3 →₀ ℕ,
      ∑ k, f k = f ⟨S, by simp [hsupp]⟩ := fun f =>
    Fintype.sum_eq_single _ fun k hk => absurd (Subtype.ext (huniq k)) hk
  refine ⟨fun _ => plane.shift c, ⟨fun _ => ?_, fun k => ?_,
    fun _ => Finsupp.single (range circle) 1, fun _ => 0, fun _ => hasEnds_plane.shift c, ?_, ?_⟩,
    fun k z hz => ?_, fun k p hp P s t => ?_⟩
  · refine (isCurve_plane.shift c).congr_structure ?_
    rintro q ⟨x, hx, rfl⟩
    obtain ⟨w, rfl⟩ := Hyperboloid.mem_interior_iff.1 hx
    exact (adaptedStructure_eq (discMap_two w)).symm
  · rw [huniq k, image_shift, image_plane]
  · have h1 : translate c planeCurrent S = 1 := by rw [h𝒞, Finsupp.single_eq_same]
    rw [hsum]
    simp only
    rw [h1, one_smul]
  · simp
  · obtain ⟨w, rfl⟩ := Hyperboloid.mem_interior_iff.1 hz
    have he : ∀ x, curveDeriv (plane.shift c) ((w : OnePoint ℂ)) x = fderiv ℝ planeFun w x :=
      fun x => Prod.ext
        ((congrArg (fun L : ℂ →L[ℝ] ℝ => L x) (heightDeriv_shift plane c _)).trans
          (heightDeriv_plane w x))
        (projDeriv_plane w x)
    refine (injective_iff_map_eq_zero _).2 fun x hx => by_contra fun h0 => ?_
    exact fderiv_planeFun_ne_zero w h0 ((he x).symm.trans hx)
  · set w := phase (-s) (-t) with hw
    have hw0 : w ≠ 0 := cylinderPoint_ne_zero s t
    obtain ⟨w', hw'⟩ := Hyperboloid.mem_interior_iff.1 (P.point_mem w)
    have h1 : ((plane.shift c).map (P.point w)).2 = discMap w := congrArg Prod.snd (P.map_point w)
    rw [← hw'] at h1
    rw [discMap_injective h1] at hw'
    obtain rfl : p = (OnePoint.infty : OnePoint ℂ) := Finset.mem_singleton.1 hp
    rw [← hw']
    have hc : chartAt ℂ (OnePoint.infty : OnePoint ℂ) =
        Canon.Models.RiemannSphereOnePoint.chartInfty := rfl
    refine ⟨?_, ?_⟩
    · show (w : OnePoint ℂ) ∈ (chartAt ℂ (OnePoint.infty : OnePoint ℂ)).source
      rw [hc, Canon.Models.RiemannSphereOnePoint.chartInfty_source]
      exact ⟨w⁻¹, (Canon.Models.RiemannSphereOnePoint.sphereInv_coe_of_ne hw0).symm⟩
    · show (-((((1 : ℤˣ) : ℤ) : ℂ) / (2 * Real.pi)) * Complex.log
        (chartAt ℂ (OnePoint.infty : OnePoint ℂ) (w : OnePoint ℂ) -
          chartAt ℂ (OnePoint.infty : OnePoint ℂ) OnePoint.infty)).re = s
      rw [hc, Canon.Models.RiemannSphereOnePoint.chartInfty_apply,
        Canon.Models.RiemannSphereOnePoint.chartInfty_apply,
        Canon.Models.RiemannSphereOnePoint.sphereInv_coe_of_ne hw0,
        Canon.Models.RiemannSphereOnePoint.sphereInv_infty,
        Canon.Models.RiemannSphereOnePoint.chartZero_coe,
        Canon.Models.RiemannSphereOnePoint.chartZero_coe, sub_zero,
        show -((((1 : ℤˣ) : ℤ) : ℂ) / (2 * Real.pi)) = ((-(1 / (2 * Real.pi)) : ℝ) : ℂ) by simp,
        Complex.re_ofReal_mul, Complex.log_re, norm_inv, Real.log_inv, hw, norm_cylinderPoint,
        Real.log_exp]
      field_simp

end FarFloer.Taubes.HyperboloidPlane

end
