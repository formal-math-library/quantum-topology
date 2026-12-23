/-
The three-sphere as a non-empty example of a small perturbation without irreducible classes.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SectionSubmodules
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.InstantonFloer.Closed.SphereModel
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The three-sphere with constant cylinder functions

On the three-sphere every element of the family of constant cylinder functions is small, and no
irreducible connection is critical.

* `GaugeAnalysis.isSmall_sphereFamily`: smallness.
* `GaugeAnalysis.isEmpty_irreducibleCriticalClass_sphere`: there is no generator.
-/

open scoped Manifold ContDiff Quaternion
open InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis

/-- The three-sphere is an integral homology sphere: it is simply connected. -/
theorem isIntegralHomologySphere_unitSphere :
    Manifold3.IsIntegralHomologySphere (𝓡 3) Manifold.RoundThree :=
  haveI : SimplyConnectedSpace Manifold.RoundThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv⟩

/-- The gradients of constant cylinder functions on the three-sphere vanish. -/
theorem gradient_sphereFamily (π : sphereFamily.Element) (A : Form Manifold.RoundThree) :
    sphereFamily.gradient π A = 0 := by
  funext a x
  simp [PerturbationFamily.gradient, sphereFamily, loopFreeFamily, PerturbationFamily.ofConstant]

/-- Constant cylinder functions do not move the critical points: these are the flat connections. -/
theorem criticalSet_sphereFamily (π : sphereFamily.Element) :
    criticalSet sphereFamily π = criticalSet sphereFamily sphereFamily.zero := by
  simp [criticalSet, vectorField, gradient_sphereFamily]

/-- Constant cylinder functions do not move the extended Hessians. -/
theorem hessian_sphereFamily (π : sphereFamily.Element) :
    hessian sphereFamily π = hessian sphereFamily sphereFamily.zero := by
  have h : ∀ π' A b, sphereFamily.gradientDeriv π' A b = 0 := fun π' A b => by
    funext a x
    simp [PerturbationFamily.gradientDeriv, gradient_sphereFamily]
  funext A u
  simp [hessian, h]

/-- On the three-sphere the trivial connection is, up to gauge, the only critical point of a
constant cylinder function, and it is non-degenerate. -/
theorem hasOnlyTrivialReducible_sphereFamily (π : sphereFamily.Element) :
    HasOnlyTrivialReducible sphereFamily π := by
  obtain ⟨h0, hnd, hred⟩ :=
    hasOnlyTrivialReducible_zero sphereFamily isIntegralHomologySphere_unitSphere
  exact ⟨criticalSet_sphereFamily π ▸ h0,
    by simpa [IsNondegenerate, hessian_sphereFamily π] using hnd,
    by simpa [criticalSet_sphereFamily π] using hred⟩

/-- **The trivial connection of the three-sphere is non-degenerate.** -/
theorem isNondegenerate_zero_sphere (π : sphereFamily.Element) :
    IsNondegenerate sphereFamily π (0 : Form Manifold.RoundThree) :=
  (hasOnlyTrivialReducible_sphereFamily π).2.1

/-- **Constant cylinder functions on the three-sphere are small**, of whatever norm. -/
theorem isSmall_sphereFamily (π : sphereFamily.Element) : IsSmall sphereFamily π :=
  ⟨sphereFamily.norm π + 1, lt_add_one _, fun π' _ => hasOnlyTrivialReducible_sphereFamily π'⟩

/-- The gauge image of the trivial connection of a non-empty manifold is fixed by a conjugate of
the gauge transformation `i`, so it is reducible. -/
theorem not_isIrreducible_trivialOrbit {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [Nonempty M]
    {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) : ¬ IsIrreducible e (gaugeTransform e g 0) := by
  intro h
  set u : M → ℍ[ℝ] := fun _ => SingularInstanton.imUnit 0 with hu_def
  have hu : u ∈ gaugeGroup M := ⟨contMDiff_const, fun _ => SingularInstanton.norm_imUnit 0⟩
  have hk : (fun y => star (g y) * (u y * g y)) ∈ gaugeGroup M :=
    mul_mem_gaugeGroup (star_mem_gaugeGroup hg) (mul_mem_gaugeGroup hu hg)
  have hgk : (fun y => g y * (star (g y) * (u y * g y))) = fun y => u y * g y :=
    funext fun y => by rw [← mul_assoc, mul_star_of_mem_gaugeGroup hg, one_mul]
  have hd : ∀ a y, e.deriv a u y = 0 := fun a y => by
    rw [hu_def, OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]
    rfl
  have hfix : gaugeTransform e (fun y => star (g y) * (u y * g y)) (gaugeTransform e g 0) =
      gaugeTransform e g 0 := by
    rw [← gaugeTransform_mul e hg hk, hgk, gaugeTransform_mul e hu hg]
    exact congrArg _ (funext fun a => funext fun y => by
      simp [gaugeTransform, hd a y])
  obtain ⟨x⟩ := ‹Nonempty M›
  have hre : (star (g x) * (u x * g x)).re = 0 := by
    rw [hu_def, ← mul_assoc, re_star_mul_mul (star_mul_of_mem_gaugeGroup hg x)]
    exact SingularInstanton.re_imUnit 0
  rcases h _ hk hfix with h1 | h1
  all_goals
    have h2 := congrArg QuaternionAlgebra.re (congrFun h1 x)
    rw [hre] at h2
    simp at h2

/-- No critical connection of the three-sphere is irreducible. -/
theorem not_isIrreducible_of_mem_criticalSet_sphere (π : sphereFamily.Element)
    {A : Form Manifold.RoundThree} (hA : A ∈ criticalSet sphereFamily π) :
    ¬ IsIrreducible sphereModel A := by
  have : SimplyConnectedSpace Manifold.RoundThree :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hπ : _root_.commutator
      (FundamentalGroup Manifold.RoundThree (Classical.arbitrary Manifold.RoundThree)) = ⊤ :=
    commutator_eq_top_of_isIntegralHomologySphere isIntegralHomologySphere_unitSphere _
  rw [criticalSet_sphereFamily, criticalSet_zero_eq_flat] at hA
  intro hirr
  obtain ⟨g, hg, rfl⟩ := exists_eq_gaugeTransform_zero_of_simplyConnected hA.1 hA.2
  exact not_isIrreducible_trivialOrbit hg hirr

/-- The three-sphere has no generator, for any constant cylinder function. -/
theorem isEmpty_irreducibleCriticalClass_sphere (π : sphereFamily.Element) :
    IsEmpty (IrreducibleCriticalClass sphereFamily π) :=
  ⟨fun c => by
    obtain ⟨B, -⟩ := c.2
    exact not_isIrreducible_of_mem_criticalSet_sphere π B.2.1 B.2.2⟩

end GaugeAnalysis

end
