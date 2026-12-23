import Canon.HeegaardFloer.Holomorphic.LinkComplex

/-!
# Complexes with vanishing differential

When no class of Whitney disks between two generators has Maslov index one, no disk is counted:
the count of disks vanishes, and with it the differential of `CF⁻` and every differential
obtained by counting disks of Maslov index one.  This is the case on the diagram of genus zero,
for two lines in the plane, and whenever the tangent lines of the curves are not defined at a
generator.

When the differential vanishes and there is one generator, the homology is spanned by this
generator.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.VanishingDifferential.diskCount_eq_zero`: no disk is
  counted. -/

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

namespace VanishingDifferential

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {q : (Fin d → S) → X} {a b : Fin d → Set S}
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- No disk from `x` to `y` is counted when no class from `x` to `y` has Maslov index one. -/
theorem diskCount_eq_zero {x y : X}
    (h : ∀ φ : WhitneyClass (torus.model q a) (torus.model q b) x y, ¬ HasClassMaslovIndex q a b φ 1)
    (P : WhitneyClass (torus.model q a) (torus.model q b) x y → Prop) : diskCount q a b J x y P = 0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  rw [if_neg]
  exact fun h' => h φ h'.1

end VanishingDifferential

end FurtherProofs.DInvariant.HeegaardFloer
