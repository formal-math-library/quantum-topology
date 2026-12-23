/-
Positive tubes carried by homeomorphisms of the 3-sphere isotopic to the identity.
-/
import Canon.Knot.PositiveTube
import Canon.Lemmas.Topology.SphereIsotopyOrientation
import Canon.Topology.Isotopy

/-!
# Positive tubes and isotopies of the 3-sphere

The radial extension of a homeomorphism of the sphere that is isotopic to the identity has local
degree one away from the origin, so such a homeomorphism carries positive tubes to positive tubes.

## Main results

* `Knot.IsPositiveTube.comp_isotopic`: the image of a positive tube is a positive tube.
-/

open Metric Set Filter Topology

namespace Sphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Multiplication by a positive number preserves orientation at every point. -/
theorem isOrientationPreservingAt_const_smul {c : ℝ} (hc : 0 < c) (x : E) :
    IsOrientationPreservingAt (fun y : E => c • y) x := by
  have h := ((c • ContinuousLinearMap.id ℝ E).isOrientationPreservingAt_iff_det_pos x).2 (by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
      ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
    exact pow_pos hc _)
  exact h

/-- The radial extension of a map of the whole sphere that preserves orientation preserves
orientation at every point `c • p` with `c > 0`. -/
theorem IsOrientationPreserving.isOrientationPreservingAt_smul
    {f : ↥(univ : Set (sphere (0 : E) 1)) → ↥(univ : Set (sphere (0 : E) 1))}
    (hf : IsOrientationPreserving f) (p : sphere (0 : E) 1) {c : ℝ} (hc : 0 < c) :
    IsOrientationPreservingAt (coneExtension f) (c • (p : E)) := by
  have hp := (isOrientationPreserving_iff_forall_coneExtension isOpen_univ).1 hf ⟨p, trivial⟩
  have h1 := isOrientationPreservingAt_const_smul (inv_pos.2 hc) (c • (p : E))
  have h2 : IsOrientationPreservingAt (coneExtension f) (c⁻¹ • c • (p : E)) := by
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    exact hp
  refine ((isOrientationPreservingAt_const_smul hc _).comp (h2.comp h1)).congr ?_
  have hne : c • (p : E) ≠ 0 := smul_ne_zero hc.ne' (ne_zero_of_mem_unit_sphere p)
  filter_upwards [isOpen_ne.mem_nhds hne] with y hy
  have hs : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hmem : ‖y‖⁻¹ • y ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne']
  have hy' : y = ‖y‖ • (((⟨⟨_, hmem⟩, trivial⟩ : ↥(univ : Set (sphere (0 : E) 1))) :
      sphere (0 : E) 1) : E) := eq_norm_smul_of_eq hy rfl
  rw [Function.comp_apply, Function.comp_apply, hy', smul_smul,
    coneExtension_smul _ _ (mul_pos (inv_pos.2 hc) hs), coneExtension_smul _ _ hs, smul_smul,
    ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

end Sphere

namespace Knot.IsPositiveTube

/-- A homeomorphism of the 3-sphere isotopic to the identity carries a positive tube of a set to
a positive tube of the image. -/
theorem comp_isotopic {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsPositiveTube K ν)
    {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : (Homeomorph.refl _).IsotopicB g) : IsPositiveTube (g '' K) (g ∘ ν) := by
  refine ⟨⟨g.isEmbedding.comp h.isTube.1, by rw [image_comp, h.isTube.2.1], ?_⟩,
    fun u hu0 hu => ?_⟩
  · refine mem_nhdsSet_iff_forall.2 ?_
    rintro - ⟨x, hx, rfl⟩
    rw [range_comp, ← g.map_nhds_eq]
    exact image_mem_map (mem_nhdsSet_iff_forall.1 h.isTube.2.2 x hx)
  let U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := univ
  let f : ↥U → ↥U := fun p => ⟨g p, trivial⟩
  obtain ⟨H⟩ := hg
  have hf : Sphere.IsOrientationPreserving f :=
    Sphere.isOrientationPreserving_of_isotopy isOpen_univ
      (h := fun q => H (q.2, q.1)) (H.continuous.comp continuous_swap)
      (fun t => (H.prop t).injective) (fun x => H.apply_zero x) fun p => (H.apply_one _).symm
  have hbase : solidTorusCone ν u =
      u 0 • (ν (Circle.exp (u 1), discPoint ⟨u 2, u 3⟩) : EuclideanSpace ℝ (Fin 4)) := by
    rw [solidTorusCone, if_pos hu.le]
  refine (IsOrientationPreservingAt.comp (k := Sphere.coneExtension f) ?_
    (h.isOrientationPreservingAt u hu0 hu)).congr ?_
  · rw [hbase]
    exact hf.isOrientationPreservingAt_smul _ hu0
  · have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 4) | 0 < v 0 ∧ v 2 ^ 2 + v 3 ^ 2 < 1} :=
      (isOpen_lt continuous_const (show Continuous fun v : EuclideanSpace ℝ (Fin 4) => v 0 by fun_prop)).inter
        (isOpen_lt (show Continuous fun v : EuclideanSpace ℝ (Fin 4) => v 2 ^ 2 + v 3 ^ 2 by fun_prop)
          continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hu0, hu⟩] with v hv
    rw [Function.comp_apply, solidTorusCone, if_pos hv.2.le, solidTorusCone, if_pos hv.2.le]
    exact Sphere.coneExtension_smul f ⟨_, trivial⟩ hv.1

end Knot.IsPositiveTube
