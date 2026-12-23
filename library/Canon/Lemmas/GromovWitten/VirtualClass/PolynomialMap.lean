/-
Polynomials as maps of the sphere.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GluedMap
import Canon.Lemmas.GromovWitten.VirtualClass.Roots
import Canon.Lemmas.RiemannSurface.InjectiveMaps

/-!
# Polynomials as maps of the sphere

A polynomial that is not constant is a holomorphic map of the sphere to itself, whose only pole is
`∞`.  The order of the pole is the degree.

## Main results

* `GromovWitten.mdifferentiable_map_eval`, `GromovWitten.order_map_eval`.
-/

open Function Set OnePoint Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint Polynomial
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- A map of the sphere is holomorphic when it is so in the coordinates `z` and `1 / z`. -/
theorem mdifferentiable_of_coordinates {F : OnePoint ℂ → OnePoint ℂ}
    (h : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun z : ℂ => F z)
    (h' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ => F (sphereInv w)) 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := fun x => by
  induction x using OnePoint.rec with
  | infty =>
    have h1 := infty_mem_chartInfty_source
    have h2 : chartInfty ∞ = 0 := by rw [chartInfty_apply, sphereInv_infty, chartZero_coe]
    refine (MDifferentiableAt.comp (∞ : OnePoint ℂ) (f := chartInfty) (by rwa [h2])
      (mdifferentiableAt_atlas chartInfty_mem_atlas h1)).congr_of_eventuallyEq ?_
    filter_upwards [chartInfty.open_source.mem_nhds h1] with y hy
    exact congrArg F (chartInfty.left_inv hy).symm
  | coe z =>
    have h1 : (z : OnePoint ℂ) ∈ chartZero.source := chartZero_source ▸ mem_range_self z
    refine (MDifferentiableAt.comp (z : OnePoint ℂ) (f := chartZero) (h _)
      (mdifferentiableAt_atlas (mem_insert _ _) h1)).congr_of_eventuallyEq ?_
    filter_upwards [chartZero.open_source.mem_nhds h1] with y hy
    exact congrArg F (chartZero.left_inv hy).symm

/-- The coordinate `z` of the sphere is a local biholomorphism. -/
theorem isLocalDiffeomorphAt_coe (z : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℂ => (z : OnePoint ℂ)) z :=
  isLocalDiffeomorphAt_of_injOn isOpen_univ CFT.mdifferentiable_coe_onePoint.mdifferentiableOn
    OnePoint.coe_injective.injOn (mem_univ z)

/-- The coordinate `1 / z` of the sphere is a local biholomorphism. -/
theorem isLocalDiffeomorphAt_sphereInv_coe (w : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℂ => sphereInv (w : OnePoint ℂ)) w :=
  isLocalDiffeomorphAt_of_injOn isOpen_univ
    (mdifferentiable_sphereInv.comp CFT.mdifferentiable_coe_onePoint).mdifferentiableOn
    (sphereInvHomeomorph.injective.comp OnePoint.coe_injective).injOn (mem_univ w)

/-- The order of a pole in a local parameter. -/
theorem order_of_pole {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {F : X → OnePoint ℂ} {A : ℂ → X} (hA : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω A 0) {d : ℕ}
    {K : ℂ → ℂ} (hK : AnalyticAt ℂ K 0) (h0 : K 0 ≠ 0)
    (h : ∀ᶠ u in 𝓝 0, F (A u) = sphereInv ((u ^ d * K u : ℂ) : OnePoint ℂ)) :
    RiemannSurface.order (fun x => chartInfty (F x)) (A 0) = d := by
  have hm : MeromorphicAt (fun u : ℂ => u ^ d * K u) 0 := by
    have := hK.meromorphicAt
    fun_prop
  have he : (fun x => chartInfty (F x)) ∘ A =ᶠ[𝓝[≠] 0] fun u => u ^ d * K u := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    filter_upwards [h] with u hu
    rw [comp_apply, hu, chartInfty_apply, sphereInv_sphereInv, chartZero_coe]
  rw [← order_comp_isLocalDiffeomorphAt hA, order_eq_of_plane, meromorphicOrderAt_congr he]
  exact (meromorphicOrderAt_eq_int_iff (n := d) hm).2
    ⟨K, hK, h0, Eventually.of_forall fun u => by simp⟩

variable {Q : ℂ[X]}

/-- The reversed polynomial does not vanish at zero. -/
theorem eval_zero_reverse_ne_zero (hQ : Q ≠ 0) : Q.reverse.eval 0 ≠ 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  exact leadingCoeff_ne_zero.2 hQ

/-- A polynomial at `1 / w`. -/
theorem map_eval_sphereInv (hQ : 0 < Q.natDegree) :
    ∀ᶠ w : ℂ in 𝓝 0, OnePoint.map (fun z => Q.eval z) (sphereInv w) =
      sphereInv ((w ^ Q.natDegree * (Q.reverse.eval w)⁻¹ : ℂ) : OnePoint ℂ) := by
  filter_upwards [Q.reverse.continuous.continuousAt.eventually_ne
    (eval_zero_reverse_ne_zero (ne_zero_of_natDegree_gt hQ))] with w hw
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [hQ.ne']
  · let := invertibleOfNonzero (inv_ne_zero hw0)
    have h1 := eval₂_reverse_mul_pow (RingHom.id ℂ) w⁻¹ Q
    rw [invOf_eq_inv, inv_inv, eval₂_id, eval₂_id] at h1
    rw [sphereInv_coe_of_ne hw0, sphereInv_coe_of_ne (mul_ne_zero (pow_ne_zero _ hw0)
      (inv_ne_zero hw)), OnePoint.map_some, ← h1, mul_inv, inv_inv, inv_pow, mul_comm]

/-- A polynomial is a holomorphic map of the sphere. -/
theorem mdifferentiable_map_eval (hQ : 0 < Q.natDegree) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (OnePoint.map fun z => Q.eval z) := by
  refine mdifferentiable_of_coordinates
    (CFT.mdifferentiable_coe_onePoint.comp Q.differentiable.mdifferentiable)
    (MDifferentiableAt.congr_of_eventuallyEq ?_ (map_eval_sphereInv hQ))
  refine (mdifferentiable_sphereInv _).comp (0 : ℂ) ((CFT.mdifferentiable_coe_onePoint _).comp
    (0 : ℂ) (DifferentiableAt.mdifferentiableAt ?_))
  exact (differentiableAt_id.pow _).mul
    (Q.reverse.differentiableAt.inv (eval_zero_reverse_ne_zero (ne_zero_of_natDegree_gt hQ)))

/-- The order of the pole of a polynomial is its degree. -/
theorem order_map_eval (hQ : 0 < Q.natDegree) :
    RiemannSurface.order (fun x => chartInfty (OnePoint.map (fun z => Q.eval z) x)) ∞ =
      Q.natDegree := by
  have h0 := eval_zero_reverse_ne_zero (ne_zero_of_natDegree_gt hQ)
  have h1 : AnalyticAt ℂ (fun w => Q.reverse.eval w) 0 :=
    Q.reverse.differentiable.analyticAt 0
  have h := order_of_pole (isLocalDiffeomorphAt_sphereInv_coe 0) (h1.inv h0) (inv_ne_zero h0)
    (map_eval_sphereInv hQ)
  rwa [sphereInv_zero] at h

end GromovWitten
