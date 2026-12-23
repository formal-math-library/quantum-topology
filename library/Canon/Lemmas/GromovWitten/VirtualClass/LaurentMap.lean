/-
Maps of the sphere with poles at zero and infinity.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PolynomialMap

/-!
# Maps of the sphere with two poles

A polynomial in `z` and `1 / z` is a holomorphic map of the sphere to itself with the poles `0` and
`∞`.

## Main definitions

* `GromovWitten.laurentMap`: the map `p z + r (1 / z)`.

## Main results

* `GromovWitten.mdifferentiable_laurentMap`.
* `GromovWitten.order_laurentMap_infty`, `GromovWitten.order_laurentMap_zero`: the orders.
-/

open Function Set OnePoint Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint Polynomial
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {p r : ℂ[X]}

open scoped Classical in
/-- The map `p z + r (1 / z)` of the sphere, with poles at `0` and `∞`. -/
def laurentMap (p r : ℂ[X]) (x : OnePoint ℂ) : OnePoint ℂ :=
  if x = ((0 : ℂ) : OnePoint ℂ) then ∞ else OnePoint.map (fun z => p.eval z + r.eval z⁻¹) x

@[simp]
theorem laurentMap_infty : laurentMap p r ∞ = (∞ : OnePoint ℂ) := by
  simp [laurentMap]

@[simp]
theorem laurentMap_zero : laurentMap p r ((0 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ) :=
  if_pos rfl

theorem laurentMap_coe {z : ℂ} (hz : z ≠ 0) :
    laurentMap p r z = ((p.eval z + r.eval z⁻¹ : ℂ) : OnePoint ℂ) := by
  rw [laurentMap, if_neg (by simpa using hz), OnePoint.map_some]

/-- The inversion exchanges the poles. -/
theorem laurentMap_sphereInv (x : OnePoint ℂ) :
    laurentMap p r (sphereInv x) = laurentMap r p x := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [sphereInv_coe_of_ne hz, laurentMap_coe (inv_ne_zero hz), laurentMap_coe hz, inv_inv,
        add_comm]

theorem laurentMap_eq_infty_iff {x : OnePoint ℂ} :
    laurentMap p r x = (∞ : OnePoint ℂ) ↔ x = (∞ : OnePoint ℂ) ∨ x = ((0 : ℂ) : OnePoint ℂ) := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · simp [laurentMap_coe hz, hz]

/-- The denominator of the map in the coordinate `1 / z`. -/
private theorem ne_zero_of_reverse (hp : 0 < p.natDegree) :
    p.reverse.eval 0 + 0 ^ p.natDegree * r.eval 0 ≠ 0 := by
  rw [zero_pow hp.ne', zero_mul, add_zero]
  exact eval_zero_reverse_ne_zero (ne_zero_of_natDegree_gt hp)

/-- The map in the coordinate `w = 1 / z`. -/
theorem laurentMap_sphereInv_coe (hp : 0 < p.natDegree) {w : ℂ}
    (hw : p.reverse.eval w + w ^ p.natDegree * r.eval w ≠ 0) :
    laurentMap p r (sphereInv w) = sphereInv ((w ^ p.natDegree *
      (p.reverse.eval w + w ^ p.natDegree * r.eval w)⁻¹ : ℂ) : OnePoint ℂ) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [hp.ne']
  · let := invertibleOfNonzero (inv_ne_zero hw0)
    have h1 := eval₂_reverse_mul_pow (RingHom.id ℂ) w⁻¹ p
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h1
    rw [sphereInv_coe_of_ne hw0, sphereInv_coe_of_ne (mul_ne_zero (pow_ne_zero _ hw0)
      (inv_ne_zero hw)), laurentMap_coe (inv_ne_zero hw0), ← h1, inv_inv, OnePoint.coe_eq_coe,
      mul_inv, inv_inv, mul_add, inv_mul_cancel_left₀ (pow_ne_zero _ hw0), inv_pow, mul_comm]

/-- The map near `∞`. -/
theorem eventually_laurentMap (hp : 0 < p.natDegree) : ∀ᶠ w : ℂ in 𝓝 0,
    laurentMap p r (sphereInv w) = sphereInv ((w ^ p.natDegree *
      (p.reverse.eval w + w ^ p.natDegree * r.eval w)⁻¹ : ℂ) : OnePoint ℂ) := by
  have hc : Continuous fun w => p.reverse.eval w + w ^ p.natDegree * r.eval w := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne (ne_zero_of_reverse hp)] with w hw
  exact laurentMap_sphereInv_coe hp hw

/-- The map is holomorphic. -/
theorem mdifferentiable_laurentMap (hp : 0 < p.natDegree) (hr : 0 < r.natDegree) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (laurentMap p r) := by
  have h : ∀ {p r : ℂ[X]}, 0 < p.natDegree →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => laurentMap p r (sphereInv w)) 0 := fun hp => by
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ (eventually_laurentMap hp)
    refine (mdifferentiable_sphereInv _).comp (0 : ℂ) ((CFT.mdifferentiable_coe_onePoint _).comp
      (0 : ℂ) (DifferentiableAt.mdifferentiableAt ?_))
    exact (differentiableAt_id.pow _).mul
      (DifferentiableAt.inv (by fun_prop) (ne_zero_of_reverse hp))
  refine mdifferentiable_of_coordinates (fun z => ?_) (h hp)
  rcases eq_or_ne z 0 with rfl | hz
  · simpa only [laurentMap_sphereInv] using h (r := p) hr
  · have h1 : DifferentiableAt ℂ (fun z => p.eval z + r.eval z⁻¹) z := by
      fun_prop (disch := exact hz)
    refine MDifferentiableAt.congr_of_eventuallyEq
      ((CFT.mdifferentiable_coe_onePoint _).comp z h1.mdifferentiableAt) ?_
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw using laurentMap_coe hw

/-- The order of the pole at `∞`. -/
theorem order_laurentMap_infty (hp : 0 < p.natDegree) :
    RiemannSurface.order (fun x => chartInfty (laurentMap p r x)) ∞ = p.natDegree := by
  have h1 : AnalyticAt ℂ (fun w => p.reverse.eval w + w ^ p.natDegree * r.eval w) 0 :=
    Differentiable.analyticAt (by fun_prop) 0
  have h := order_of_pole (isLocalDiffeomorphAt_sphereInv_coe 0) (h1.inv (ne_zero_of_reverse hp))
    (inv_ne_zero (ne_zero_of_reverse hp)) (eventually_laurentMap hp)
  rwa [sphereInv_zero] at h

/-- The order of the pole at `0`. -/
theorem order_laurentMap_zero (hr : 0 < r.natDegree) :
    RiemannSurface.order (fun x => chartInfty (laurentMap p r x)) ((0 : ℂ) : OnePoint ℂ) =
      r.natDegree := by
  have h1 : AnalyticAt ℂ (fun w => r.reverse.eval w + w ^ r.natDegree * p.eval w) 0 :=
    Differentiable.analyticAt (by fun_prop) 0
  refine order_of_pole (isLocalDiffeomorphAt_coe 0) (h1.inv (ne_zero_of_reverse hr))
    (inv_ne_zero (ne_zero_of_reverse hr)) ?_
  have h := eventually_laurentMap (r := p) hr
  simp only [laurentMap_sphereInv] at h
  exact h

end GromovWitten
