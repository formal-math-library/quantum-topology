/-
The map of a nodal curve that is glued from two maps with poles.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.SphereDisc

/-!
# The map of a glued curve

The two sides of a glued curve may be exchanged, with `1 / f` for the map `f`, and `f` is
holomorphic.

## Main results

* `GromovWitten.IsGlued.symm`: the exchange of the two sides.
* `GromovWitten.IsGlued.mdifferentiable`: the map is holomorphic.
-/

open Function Set OnePoint Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n : ℕ} {μ : Fin n → ℕ} {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ} {P Q : PolarMap μ}
  {R : ℝ} {D : Fin n → ℂ → P.curve.carrier} {E : Fin n → ℂ → Q.curve.carrier}
  {j : P.curve.carrier → C.carrier} {k : Q.curve.carrier → C.carrier}

/-- The inversion of the sphere is holomorphic. -/
theorem mdifferentiable_sphereInv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) sphereInv :=
  ComplementaryLemmas.Plumbing.mdifferentiable_of_finite continuous_sphereInv (finite_singleton 0)
    (g := fun z => z⁻¹) fun _ hz => ⟨differentiableAt_inv hz, sphereInv_coe_of_ne hz⟩

/-- The two sides of a glued curve may be exchanged. -/
theorem IsGlued.symm (h : IsGlued f P Q R D E j k) :
    IsGlued (fun x => sphereInv (f x)) Q P R E D k j where
  isLocalDiffeomorphAt_left := h.isLocalDiffeomorphAt_right
  isLocalDiffeomorphAt_right := h.isLocalDiffeomorphAt_left
  bijOn_left := h.bijOn_right
  bijOn_right := by simpa only [sphereInv_sphereInv] using h.bijOn_left
  apply_left x hx := by rw [h.apply_right x hx, sphereInv_sphereInv]
  apply_right x hx := by rw [h.apply_left x hx]
  apply_root i u hu hu' h0 := by
    simpa only [inv_inv] using (h.apply_root i u⁻¹ hu' (by rwa [inv_inv]) (inv_ne_zero h0)).symm
  nodePairs_eq := by rw [h.nodePairs_eq, union_comm]

/-- On the left side of a glued curve the map is that of the left curve. -/
theorem IsGlued.comp_eventuallyEq (h : IsGlued f P Q R D E j k) {x : P.curve.carrier}
    (hx : P.toFun x ∈ sphereDisc R) : f ∘ j =ᶠ[𝓝 x] P.toFun := by
  filter_upwards [(P.isOpen_preimage R).mem_nhds hx] with y hy using h.apply_left y hy

/-- The map of a glued curve is holomorphic on the left side. -/
theorem IsGlued.mdifferentiableAt (h : IsGlued f P Q R D E j k) {y : C.carrier}
    (hy : f y ∈ sphereDisc R) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y := by
  obtain ⟨x, hx, rfl⟩ := h.bijOn_left.surjOn hy
  have hj := h.isLocalDiffeomorphAt_left x hx
  have hinv : hj.localInverse (j x) = x := hj.localInverse_left_inv hj.localInverse_mem_target
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) hj.localInverse (j x) :=
    hj.localInverse_contMDiffAt.mdifferentiableAt (by simp)
  refine ((P.mdifferentiable _).comp (j x) hd).congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ y in 𝓝 (j x), P.toFun (hj.localInverse y) ∈ sphereDisc R :=
    hd.continuousAt.eventually (by
      rw [hinv]
      exact (P.isOpen_preimage R).mem_nhds hx)
  filter_upwards [hj.localInverse_eventuallyEq_right, h1] with y hy1 hy2
  rw [comp_apply, ← h.apply_left _ hy2]
  exact congrArg f hy1.symm

/-- The map of a glued curve is holomorphic. -/
theorem IsGlued.mdifferentiable (hR : 1 < R) (h : IsGlued f P Q R D E j k) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun y => by
  rcases mem_sphereDisc_or hR (f y) with hy | hy
  · exact h.mdifferentiableAt hy
  · have h1 := (mdifferentiable_sphereInv _).comp y (h.symm.mdifferentiableAt hy)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    rw [comp_apply, sphereInv_sphereInv]

end GromovWitten
