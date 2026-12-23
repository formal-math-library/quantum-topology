/-
Three times Meyer's signature is a coboundary on every surface of genus one.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.TorusSignature
import Canon.Lemmas.Surface.HomologyActionForm
import Canon.Surface.MeyerCocycle
import Canon.Surface.ToHomeoMod

/-!
# A primitive of three times the signature in genus one

In a symplectic basis of two elements the action of a mapping class on the homology is a matrix
of `SL(2, ℤ)`.  The function `FiniteTypeFoundations.TorusSignature.core` of this matrix has
coboundary three times Meyer's signature and is zero where the action is trivial.

## Main results

* `FurtherTheory.exists_genusOne_signaturePrimitive`: such a function exists.
-/

open CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory

open FiniteTypeFoundations.TorusSignature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}
  {b : Module.Basis (Fin 1 ⊕ Fin 1) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}

/-- In genus one three times the signature is the coboundary of a rational function that is zero
at the classes acting trivially on the homology. -/
theorem exists_genusOne_signaturePrimitive (hb : Surface.IsSymplecticBasis o b) :
    ∃ D : Surface.Mod o (∅ : Set S) → ℚ,
      (∀ φ ψ, D φ + D ψ - D (φ * ψ) = 3 * (Surface.HomeoMod.homologySignature o b
        (Surface.Mod.toHomeoMod o ∅ φ, Surface.Mod.toHomeoMod o ∅ ψ) : ℚ)) ∧
      ∀ φ, Surface.HomeoMod.homologyAction o (Surface.Mod.toHomeoMod o ∅ φ) = 1 → D φ = 0 := by
  let mat : Surface.Mod o (∅ : Set S) → Matrix (Fin 2) (Fin 2) ℤ := fun φ =>
    (LinearMap.toMatrix b b (Surface.HomeoMod.homologyAction o
      (Surface.Mod.toHomeoMod o ∅ φ))).submatrix
        (finSumFinEquiv (m := 1) (n := 1)).symm (finSumFinEquiv (m := 1) (n := 1)).symm
  have hdet : ∀ φ, (mat φ).det = 1 := fun φ => by
    have h := SymplecticGroup.mem_iff.1
      (Surface.HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb
        (Surface.Mod.toHomeoMod o ∅ φ))
    have e := congrArg (fun M : Matrix _ _ ℤ => M (.inl 0) (.inr 0)) h
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.J] at e
    rw [Matrix.det_fin_two]
    simp only [mat, Matrix.submatrix_apply,
      show (finSumFinEquiv (m := 1) (n := 1)).symm (0 : Fin 2) = (Sum.inl 0 : Fin 1 ⊕ Fin 1)
        from rfl,
      show (finSumFinEquiv (m := 1) (n := 1)).symm (1 : Fin 2) = (Sum.inr 0 : Fin 1 ⊕ Fin 1)
        from rfl]
    linarith
  let hom : Surface.Mod o (∅ : Set S) →* SL(2, ℤ) :=
    { toFun := fun φ => ⟨mat φ, hdet φ⟩
      map_one' := Subtype.ext (by simp [mat, LinearMap.toMatrix_one])
      map_mul' := fun φ ψ => Subtype.ext (by
        show _ = mat φ * mat ψ
        simp only [mat, map_mul, LinearMap.toMatrix_mul, Matrix.submatrix_mul_equiv]) }
  have hreal : ∀ φ, realMatrix (hom φ) =
      Surface.realHomologyMatrix o b (Surface.Mod.toHomeoMod o ∅ φ) := fun φ => by
    refine Units.ext ?_
    show ((mat φ).map (Int.cast : ℤ → ℝ)).submatrix (finSumFinEquiv (m := 1) (n := 1))
      (finSumFinEquiv (m := 1) (n := 1)) = _
    ext i j
    simp [mat]
    rfl
  refine ⟨fun φ => core (hom φ), fun φ ψ => ?_, fun φ h => ?_⟩
  · rw [Surface.HomeoMod.homologySignature,
      dif_pos ⟨by rw [← hreal]; exact realMatrix_mem _, by rw [← hreal]; exact realMatrix_mem _⟩,
      show (⟨_, _⟩ : Matrix.symplecticGroup (Fin 1) ℝ) = ⟨_, realMatrix_mem (hom φ)⟩ from
        Subtype.ext (congrArg Units.val (hreal φ).symm),
      show (⟨_, _⟩ : Matrix.symplecticGroup (Fin 1) ℝ) = ⟨_, realMatrix_mem (hom ψ)⟩ from
        Subtype.ext (congrArg Units.val (hreal ψ).symm),
      meyerSignature_realMatrix]
    beta_reduce
    rw [map_mul, core_coboundary]
  · have h1 : hom φ = 1 := Subtype.ext (by
      show mat φ = 1
      simp [mat, h, LinearMap.toMatrix_one])
    simp [h1, core_one]

end FurtherTheory

end
