/-
The bigon between the real axis and the unit circle, in the first symmetric product of the plane.
-/
import Canon.FloerAnalysis.Domain
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.Lemmas.HeegaardFloer.BigonCount
import Canon.Lemmas.HeegaardFloer.CoefficientDiffeomorph
import Canon.Lemmas.HeegaardFloer.ComplexTransport

/-!
# The bigon in the first symmetric product of the plane

The real axis and the unit circle without `-i` bound the upper half disc, which carries one
holomorphic disk from `-1` to `1`.  The statements about it in the model `ℂ^1` are carried to the
first symmetric product of the plane.

## Main results

* `Published2.WeightedCounts.Bigon.isClassMultiplicity_inside`,
  `Published2.WeightedCounts.Bigon.isClassMultiplicity_outside`: the multiplicities of the bigon.
* `Published2.WeightedCounts.Bigon.isMaslovIndex_iff`: its classes have Maslov index one.
* `Published2.WeightedCounts.Bigon.ncard_unparametrizedModuli`: it is the only holomorphic disk.
-/

open Complex HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.ComplexTransport
open HeegaardFloer.MaslovTransport HeegaardFloer.ModuliTransport FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Published2.WeightedCounts.Bigon

/-- The real axis, as a family of one curve. -/
abbrev line : Fin 1 → Set ℂ := fun _ => {z | z.im = 0}

/-- The unit circle without `-i`, as a family of one curve. -/
abbrev arc : Fin 1 → Set ℂ := fun _ => {z | ‖z‖ = 1 ∧ z ≠ -I}

/-- A point of the plane, as a point of its first symmetric product. -/
abbrev point (p : ℂ) : SymmetricProductSpace ℂ 1 := CoefficientDiffeomorph.plane ω fun _ => p

theorem point_eq (p : ℂ) : point p = SymmetricProductSpace.mk fun _ => p :=
  CoefficientDiffeomorph.plane_apply ω _

/-- The classes of disks in the model and in the symmetric product correspond. -/
abbrev classes (p q : ℂ) :
    WhitneyClass realAxisTorus puncturedCircleTorus (fun _ => p) (fun _ => q) ≃
      WhitneyClass (torus line) (torus arc) (point p) (point q) :=
  classEquiv (CoefficientDiffeomorph.plane ω).toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) line arc (fun _ => p) fun _ => q

/-- The class of the bigon. -/
def bigon : WhitneyClass (torus line) (torus arc) (point (-1)) (point 1) := classes _ _ bigonClass

/-- The bigon covers the points inside it once. -/
theorem isClassMultiplicity_inside {p : ℂ} (hp : ‖p‖ < 1) (him : 0 < p.im) (n : ℤ) :
    IsClassMultiplicity line arc p bigon n ↔ n = 1 :=
  (hasClassMultiplicity_classEquiv_iff (CoefficientDiffeomorph.plane ω).toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) line arc p bigonClass n).trans
    (hasClassMultiplicity_bigonClass_iff_of_im_pos hp him)

/-- The bigon misses the points below the axis and those outside the circle. -/
theorem isClassMultiplicity_outside {p : ℂ}
    (hp : ‖p‖ < 1 ∧ p.im < 0 ∨ 1 < ‖p‖ ∧ p.im ≠ 0) (n : ℤ) :
    IsClassMultiplicity line arc p bigon n ↔ n = 0 :=
  (hasClassMultiplicity_classEquiv_iff (CoefficientDiffeomorph.plane ω).toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) line arc p bigonClass n).trans
    (hasClassMultiplicity_bigonClass_iff_of_off hp)

/-- Every class from `-1` to `1` has Maslov index one and no other. -/
theorem isMaslovIndex_iff (φ : WhitneyClass (torus line) (torus arc) (point (-1)) (point 1))
    (μ : ℤ) : IsMaslovIndex line arc φ μ ↔ μ = 1 := by
  obtain ⟨φ, rfl⟩ := (classes (-1) 1).surjective φ
  exact (hasClassMaslovIndex_classEquiv_iff (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) line arc φ μ).trans (hasClassMaslovIndex_bigon_iff φ μ)

/-- For the complex structure there is one holomorphic disk from `-1` to `1` up to translation, in
the class of the bigon. -/
theorem ncard_unparametrizedModuli
    (φ : WhitneyClass (torus line) (torus arc) (point (-1)) (point 1)) [Decidable (φ = bigon)] :
    (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath (SymmetricProductSpace ℂ 1))
      (torus line) (torus arc) (point (-1)) (point 1) φ).ncard = if φ = bigon then 1 else 0 := by
  obtain ⟨φ, rfl⟩ := (classes (-1) 1).surjective φ
  refine (ncard_unparametrizedModuli_classEquiv (CoefficientDiffeomorph.plane ω)
    (CoefficientDiffeomorph.plane_apply ω) line arc (intertwines_smul_I _) _ _ φ).trans ?_
  split_ifs with h
  · rw [(classes (-1) 1).injective h]
    exact ncard_unparametrizedModuli_bigonClass
  · rw [unparametrizedModuli_eq_empty_of_ne_bigonClass fun e => h (congrArg _ e),
      Set.ncard_empty]

end Published2.WeightedCounts.Bigon
