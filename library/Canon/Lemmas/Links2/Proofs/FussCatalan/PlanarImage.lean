/-
The planar algebra of a tower as an image of the Fuss–Catalan planar algebra.
-/
import Canon.Published2.FussCatalan
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FreeComposition.Universality

/-!
# Images of the Fuss–Catalan planar algebra

The planar algebra of a Jones tower is an image of the Fuss–Catalan planar algebra modulo its
negligible elements exactly if it is the Fuss–Catalan planar algebra with these loop values.

## Main results

* `Published2.Links.FussCatalan.isFussCatalanImage_iff`
-/

namespace Published2.Links.FussCatalan

open PlanarAlgebraB Subfactor TemperleyLiebB FarTopology.Subfactor.FreeComposition

universe u w

/-- The negligible elements are those orthogonal to all elements for the form of the trace and the
adjoint. -/
theorem markovTrace_mul_eq_zero_iff {k : ℕ} [NeZero k] (a : Fin k → ℂ) (n : ℕ)
    (x : FussCatalan ℂ a n) :
    (∀ y, FussCatalan.markovTrace a n (FussCatalan.adjoint a n y * x) = 0) ↔
      ∀ y, FussCatalan.markovTrace a n (x * y) = 0 := by
  refine ⟨fun h y => ?_, fun h y => by rw [FussCatalan.markovTrace_mul_comm]; exact h _⟩
  rw [FussCatalan.markovTrace_mul_comm, ← FussCatalan.adjoint_adjoint y]
  exact h _

/-- The planar algebra of a tower is an image of the Fuss–Catalan planar algebra exactly if it is
the Fuss–Catalan planar algebra. -/
theorem isFussCatalanImage_iff {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {a b : ℝ}
    {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
    {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
    {Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl}
    {Ψ : ∀ k, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] k →ₗ[ℂ] relativeCommutant (T 0) (T k)} :
    IsFussCatalanImage a b N M T e tr Φ Ψ ↔
      IsTowerPlanarAlgebra N M (a * b) T e tr Φ ∧ IsFussCatalan ![(b : ℂ), (a : ℂ)] Φ Ψ :=
  ⟨fun h => ⟨h.planar, h.morphism, h.map_adjoint, h.surjective, fun n x =>
      (h.map_eq_zero_iff n x).trans (markovTrace_mul_eq_zero_iff _ n x)⟩,
    fun h => ⟨h.1, h.2.isPlanarMorphism, h.2.map_adjoint, fun n x =>
      (h.2.map_eq_zero_iff n x).trans (markovTrace_mul_eq_zero_iff _ n x).symm, h.2.surjective⟩⟩

end Published2.Links.FussCatalan
