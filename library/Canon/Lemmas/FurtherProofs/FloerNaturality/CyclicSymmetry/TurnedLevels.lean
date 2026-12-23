/-
The numbers of rigid triangles of each multiplicity with the vertices permuted.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationClassIndex

/-!
# Triangle counts with the vertices permuted

The automorphism of the disc that permutes the vertices carries the holomorphic triangles of a
family to those of the family read at the moved point, and keeps indices and multiplicities.  So
both families have as many rigid triangles of each multiplicity.

## Main results

* `FurtherProofs.FloerNaturality.isTriangleIndex_rotateClass_iff`,
  `FurtherProofs.FloerNaturality.isTriangleMultiplicity_rotateClass_iff`: rotated classes.
* `FurtherProofs.FloerNaturality.triangleLevelCount_rotateFamily`: the numbers of triangles.
-/

open Function Metric Set FloerAnalysis HeegaardFloer
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {x y v : SymmetricProductSpace S d}

/-- A class and the rotated one have the same multiplicities. -/
theorem isTriangleMultiplicity_rotateClass_iff {Tα Tβ Tγ : Set (SymmetricProductSpace S d)} {p : S}
    {ψ : TriangleClass Tα Tβ Tγ x y v} {n : ℤ} :
    IsTriangleMultiplicity p (rotateClass ψ) n ↔ IsTriangleMultiplicity p ψ n :=
  ⟨fun h => by
    have := isTriangleMultiplicity_rotateClass (isTriangleMultiplicity_rotateClass h)
    rwa [rotateClass_rotateClass_rotateClass] at this, isTriangleMultiplicity_rotateClass⟩

variable {a b c : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
  (hb : CurveFamily.IsCurveFamily b) (hc : CurveFamily.IsCurveFamily c)
  (hab : CurveFamily.Crosses a b) (hac : CurveFamily.Crosses a c) (hbc : CurveFamily.Crosses b c)
include ha hb hc hab hac hbc

/-- A class and the rotated one have the same indices. -/
theorem isTriangleIndex_rotateClass_iff
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v} {μ : ℤ} :
    IsTriangleIndex (range ∘ c) (range ∘ a) (range ∘ b) (rotateClass ψ) μ ↔
      IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ := by
  refine ⟨fun h => ?_, isTriangleIndex_rotateClass ha hb hc hac hbc⟩
  have := isTriangleIndex_rotateClass hb hc ha (Duality.crosses_symm hab)
    (Duality.crosses_symm hac) (isTriangleIndex_rotateClass hc ha hb (Duality.crosses_symm hbc) hab
      h)
  rwa [rotateClass_rotateClass_rotateClass] at this

/-- **The number of rigid triangles of each multiplicity** is that of the family read through the
automorphism, with the vertices permuted. -/
theorem triangleLevelCount_rotateFamily
    {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, J z q (J z q w) = -w) (p : S) (n : ℤ) :
    triangleLevelCount (range ∘ c) (range ∘ a) (range ∘ b) p (rotateFamily J) v x y n =
      triangleLevelCount (range ∘ a) (range ∘ b) (range ∘ c) p J x y v n := by
  refine congrArg (Nat.cast (R := ZMod 2)) ((congrArg Set.ncard ?_).trans
    (ncard_image_of_injective _ rotateTriangle.injective))
  ext u
  constructor
  · rintro ⟨ψ', hμ, hm, hu⟩
    obtain ⟨ψ, rfl⟩ := bijective_rotateClass.2 ψ'
    obtain ⟨w, rfl⟩ := rotateTriangle.surjective u
    exact ⟨w, ⟨ψ, fun μ => (isTriangleIndex_rotateClass_iff ha hb hc hab hac hbc).symm.trans (hμ μ),
      fun m => isTriangleMultiplicity_rotateClass_iff.symm.trans (hm m),
      (rotateTriangle_mem_triangleModuli_iff hJ).1 hu⟩, rfl⟩
  · rintro ⟨w, ⟨ψ, hμ, hm, hw⟩, rfl⟩
    exact ⟨rotateClass ψ, fun μ => (isTriangleIndex_rotateClass_iff ha hb hc hab hac hbc).trans
      (hμ μ), fun m => isTriangleMultiplicity_rotateClass_iff.trans (hm m),
      rotateTriangle_mem_triangleModuli hJ hw⟩

end FurtherProofs.FloerNaturality
