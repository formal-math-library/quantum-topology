/-
The coherent orientation along the plane in the hyperboloid.
-/
import Canon.Lemmas.FloerApplications.Taubes.PlaneHeight
import Canon.Lemmas.FloerApplications.Taubes.PlaneSign

/-!
# The coherent orientation along the plane

For the data in which the end at the circle reads the real part in the radial frame, the height at
the origin frames the normal operator along the plane with the opposite of the coherent orientation.

## Main result

* `FarFloer.Taubes.HyperboloidPlane.isCoherentOrientation_heightBorder`
-/

open scoped Manifold ContDiff Topology
open Set Filter EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)
open SingularInstanton (Border)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The real part of the end coordinate of the plane depends on the modulus alone. -/
private theorem endCoordinate_plane_re (P : PlaneChart plane) (s t : ℝ) :
    P.point (phase (-s) (-t)) ∈ (chartAt ℂ (OnePoint.infty : OnePoint ℂ)).source ∧
      (endCoordinate plane OnePoint.infty 1 (P.point (phase (-s) (-t)))).re = s := by
  set w := phase (-s) (-t) with hw
  have hw0 : w ≠ 0 := cylinderPoint_ne_zero s t
  obtain ⟨w', hw'⟩ := Hyperboloid.mem_interior_iff.1 (P.point_mem w)
  have h1 : (plane.map (P.point w)).2 = discMap w := congrArg Prod.snd (P.map_point w)
  rw [← hw'] at h1
  rw [discMap_injective h1] at hw'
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

/-- The plane is a holomorphic curve for the adapted structure. -/
private theorem isCurve_plane_adapted : plane.IsCurve form adaptedStructure := by
  refine isCurve_plane.congr_structure ?_
  rintro q ⟨x, hx, rfl⟩
  obtain ⟨w, rfl⟩ := Hyperboloid.mem_interior_iff.1 hx
  exact (adaptedStructure_eq (discMap_two w)).symm

/-- The plane is immersed. -/
private theorem injective_curveDeriv_plane {z : plane.Domain} (hz : z ∈ plane.interior) :
    Function.Injective (curveDeriv plane z) := by
  obtain ⟨w, rfl⟩ := Hyperboloid.mem_interior_iff.1 hz
  have he : ∀ x, curveDeriv plane ((w : OnePoint ℂ)) x = fderiv ℝ planeFun w x := fun x =>
    Prod.ext (heightDeriv_plane w x) (projDeriv_plane w x)
  refine (injective_iff_map_eq_zero _).2 fun x hx => by_contra fun h0 => ?_
  exact fderiv_planeFun_ne_zero w h0 ((he x).symm.trans hx)

/-- **The coherent orientation along the plane** is that of the framing which reads the height at
the origin downwards, for the data in which the end at the circle reads the real part in the radial
frame. -/
theorem isCoherentOrientation_heightBorder :
    IsCoherentOrientation Hyperbolic.orientationData planeCurve (heightBorder.negRow (0 : Fin 1)) ∧
      ¬ IsCoherentOrientation Hyperbolic.orientationData planeCurve heightBorder := by
  classical
  have hcurve := isCurve_plane_adapted
  have : ∀ k, CompactSpace (planeCurve k).Domain := fun _ => hcurve.1
  have : ∀ k, T2Space (planeCurve k).Domain := fun _ => hcurve.2.1
  have : ∀ k, IsManifold 𝓘(ℂ) ω (planeCurve k).Domain := fun _ => hcurve.2.2.2.1
  obtain ⟨P⟩ := nonempty_planeChart_plane
  have hp : (planeCurve default).punctures = {OnePoint.infty} := rfl
  obtain ⟨τ, hτ⟩ := exists_turn isEnd_plane
  have hmem : ∀ {e : Σ k, (planeCurve k).Domain}, e.2 ∈ (planeCurve e.1).punctures →
      e = ⟨default, OnePoint.infty⟩ := fun {e} he =>
    Sigma.ext rfl (heq_of_eq (Finset.mem_singleton.1 he))
  have hb := isTranslationBorder_origin (u := planeCurve) fun _ => P
  rw [← heightBorder_eq P] at hb
  refine ⟨isCoherentOrientation_iff.2 ⟨fun _ => hcurve, fun _ _ => injective_curveDeriv_plane,
    ⟨0, rfl⟩, hb.2.2.1.negRow (fun _ => neg_mem_normalForms) _,
    fun _ _ => (1, range circle, 1, τ), [], [⟨default, OnePoint.infty⟩],
    ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩, ⟨fun k z hz => ?_,
      ⟨List.nodup_nil, fun e => ⟨fun h => (List.not_mem_nil h).elim, fun h => ?_⟩,
        List.Pairwise.nil⟩,
      ⟨List.nodup_singleton _, fun e => ⟨fun h => ?_, fun h => ?_⟩, List.pairwise_singleton _ _⟩⟩,
    isComplexNormalFraming_empty fun _ => P, ?_⟩, fun h => ?_⟩
  · obtain rfl : z = OnePoint.infty := Finset.mem_singleton.1 hz
    refine ⟨isEnd_plane, fun φ hφ x hx W hW => (hτ W hW).mono fun r hr t => ?_⟩
    obtain rfl : x = circle 0 := (Option.some_injective _ hx).symm
    rw [eq_flow hφ, flow_circle]
    simpa [EndLabels.cover, EndLabels.turn, EndLabels.sign, EndLabels.orbit,
      Hyperbolic.orientationData] using hr t
  · exact absurd h.2 (by decide : (1 : ℤˣ) ≠ -1)
  · obtain rfl := List.mem_singleton.1 h
    exact ⟨Finset.mem_singleton_self _, rfl⟩
  · exact List.mem_singleton.2 (hmem h.1)
  · have h := carriesWithSign_neg_one (u := planeCurve) (lab := fun _ _ => (1, range circle, 1, τ))
      (fun _ => P) hp rfl (endCoordinate_plane_re P)
    rw [← heightBorder_eq P] at h
    exact neg_neg (1 : ℤ) ▸ h.negRow (0 : Fin 1)
  · obtain ⟨-, -, -, -, lab, neg, pos, c, ⟨hlab, hneg, hpos⟩, hc, hg⟩ :=
      isCoherentOrientation_iff.1 h
    have hs : ∀ e : Σ k, (planeCurve k).Domain, e.2 ∈ (planeCurve e.1).punctures →
        lab.sign e.1 e.2 = 1 := fun e he => by
      obtain rfl := hmem he
      exact (hlab _ _ he).1.sign_unique isEnd_plane
    obtain rfl : neg = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => by
      obtain ⟨h1, h2⟩ := (hneg.2.1 e).1 he
      exact absurd ((hs e h1).symm.trans h2) (by decide)
    have hin := (hpos.2.1 ⟨default, OnePoint.infty⟩).2
      ⟨Finset.mem_singleton_self _, hs ⟨default, OnePoint.infty⟩ (Finset.mem_singleton_self _)⟩
    obtain rfl : pos = [⟨default, OnePoint.infty⟩] := List.perm_singleton.1
      ((List.perm_ext_iff_of_nodup hpos.1 (List.nodup_singleton _)).2 fun e =>
        ⟨fun he => List.mem_singleton.2 (hmem ((hpos.2.1 e).1 he).1), fun he =>
          List.mem_singleton.1 he ▸ hin⟩)
    exact absurd (eq_neg_one_of_carriesWithSign (fun _ => P) hp
      (hs ⟨default, OnePoint.infty⟩ (Finset.mem_singleton_self _)) hb hc one_ne_zero hg) (by decide)

end FarFloer.Taubes.HyperboloidPlane

end
