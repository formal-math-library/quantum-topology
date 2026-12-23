/-
The critical points of the power maps of the sphere.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Assembly
import Canon.Lemmas.GromovWitten.FixedMaps.PowerMap
import Canon.Lemmas.GromovWitten.VirtualClass.GluedBranch
import Canon.Lemmas.GromovWitten.VirtualClass.PolynomialMap

/-!
# The critical points of the power maps

## Main results

* `GromovWitten.FixedMaps.mapRamification_map_pow_endPoint`: the map `z ↦ z ^ m` has `m - 1`
  critical points at `0` and at `∞`.
* `GromovWitten.FixedMaps.mapRamification_map_pow_eq_zero`: it has no others.
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {m : ℕ}

/-- The critical points of a power map in the coordinate `z`. -/
theorem mapRamification_map_pow_coe (hm : 0 < m) (w : ℂ) :
    mapRamification (OnePoint.map fun z : ℂ => z ^ m) (w : OnePoint ℂ) =
      ramification (fun z : ℂ => z ^ m) w := by
  have h0 : ((w ^ m : ℂ) : OnePoint ℂ) ∈ chartZero.source := chartZero_source ▸ mem_range_self _
  rw [mapRamification_eq_of_eventuallyEq (isLocalDiffeomorphAt_coe w) (.refl _ _)]
  refine (ramification_comp_coordinate (φ := chartZero) (.of_forall fun z => ?_) ?_ ?_).symm.trans
    (congrArg (ramification · w) (funext fun z => chartZero_coe _))
  · exact (mdifferentiable_map_pow hm.ne' _).comp z (CFT.mdifferentiable_coe_onePoint z)
  · exact eventually_of_mem (chartZero.open_source.mem_nhds h0) fun z hz =>
      mdifferentiableAt_atlas chartZero_mem_atlas hz
  · exact order_sub_eq_one_of_isLocalDiffeomorphAt (isLocalDiffeomorphAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas chartZero_mem_atlas) h0)

/-- A power map has `m - 1` critical points at `0` and at `∞`. -/
theorem mapRamification_map_pow_endPoint (hm : 0 < m) (s : Bool) :
    mapRamification (OnePoint.map fun z : ℂ => z ^ m) (endPoint s) = m - 1 := by
  have h0 : mapRamification (OnePoint.map fun z : ℂ => z ^ m) ((0 : ℂ) : OnePoint ℂ) = m - 1 := by
    rw [mapRamification_map_pow_coe hm, ramification,
      (ramification_eq_of_factor (g := fun _ => 1) (m := m) analyticAt_const one_ne_zero
        (.of_forall fun z => by simp [hm.ne'])).1]
    simp
  cases s
  · exact h0
  · let E : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ) :=
      ⟨sphereInvHomeomorph.toEquiv, mdifferentiable_sphereInv, mdifferentiable_sphereInv⟩
    have h1 := mapRamification_comp_right E (OnePoint.map fun z : ℂ => z ^ m) ((0 : ℂ) : OnePoint ℂ)
    have h2 := mapRamification_comp_left E (x := ((0 : ℂ) : OnePoint ℂ))
      (.of_forall fun y => mdifferentiable_map_pow hm.ne' y)
    refine Eq.trans ?_ (h1.symm.trans (Eq.trans ?_ (h2.trans h0)))
    · exact congrArg (mapRamification _) sphereInv_zero.symm
    · refine congrArg (mapRamification · _) (funext fun y => ?_)
      change OnePoint.map (fun z : ℂ => z ^ m) (sphereInv y) = sphereInv (OnePoint.map _ y)
      induction y using OnePoint.rec with
      | infty => simp [hm.ne']
      | coe y =>
        rcases eq_or_ne y 0 with rfl | hy
        · simp [hm.ne']
        · rw [sphereInv_coe_of_ne hy, OnePoint.map_some, OnePoint.map_some,
            sphereInv_coe_of_ne (pow_ne_zero _ hy), inv_pow]

/-- A power map has no critical points but `0` and `∞`. -/
theorem mapRamification_map_pow_eq_zero (hm : 0 < m) {z : OnePoint ℂ} (hz : ∀ s, z ≠ endPoint s) :
    mapRamification (OnePoint.map fun z : ℂ => z ^ m) z = 0 := by
  induction z using OnePoint.rec with
  | infty => exact absurd rfl (hz true)
  | coe w =>
    have hw : w ≠ 0 := fun h => hz false (congrArg _ h)
    rw [mapRamification_map_pow_coe hm, ramification,
      (ramification_eq_of_factor (m := 1)
        (g := fun z => ∑ i ∈ Finset.range m, z ^ i * w ^ (m - 1 - i))
        (Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_id.pow i).mul analyticAt_const) ?_
        (.of_forall fun z => by rw [pow_one, mul_comm, Commute.geom_sum₂_mul (Commute.all _ _)])).1]
    · rfl
    · rw [Finset.sum_congr rfl fun i hi => by
        rw [← pow_add, show i + (m - 1 - i) = m - 1 by
          have := Finset.mem_range.1 hi
          omega], Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') (pow_ne_zero _ hw)

end GromovWitten.FixedMaps
