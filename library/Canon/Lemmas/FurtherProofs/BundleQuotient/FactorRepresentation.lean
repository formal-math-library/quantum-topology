/-
Representations in blocks of simple algebraic groups.
-/
import Canon.ClassicalLanglands.BasicLineBundle
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.FaithfulComodule
import Canon.Lemmas.FurtherProofs.BundleQuotient.AlgebraicBlocks
import Canon.Lemmas.FurtherProofs.BundleQuotient.Doubling
import Canon.Lemmas.FurtherProofs.CompactFactors.TraceIndex
import Canon.Lemmas.FurtherProofs.CompactFactors.UnitaryBlocks

/-!
# The representation of a simple group

A faithful unitary representation of a compact group with simple Lie algebra and its conjugate
together are a representation in blocks of the complexification, whose trace form is a multiple of
the form normalised by the long roots.

## Main result

* `BundleQuotient.exists_isIrreducible_of_isSimple`
-/

noncomputable section

open HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace BundleQuotient

/-- **The representation for frames with an invertible determinant**, for the complexification
of a compact group with a faithful unitary representation and a simple Lie algebra. -/
theorem exists_isIrreducible_of_isSimple {n : ℕ} {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] {ρ : K →* Matrix.unitaryGroup (Fin n) ℂ} (hρ : Continuous ρ)
    (hinj : Function.Injective ρ) {A : Type} [CommRing A] [HopfAlgebra ℂ A] [Algebra.FiniteType ℂ A]
    [IsDomain A] {κ : K →* WithConv (A →ₐ[ℂ] ℂ)} (hκ : IsComplexification κ) {L : Type} [LieRing L]
    [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L] [LieAlgebra.IsSimple ℂ L]
    {H : LieSubalgebra ℂ L} (η : L ≃ₗ⁅ℂ⁆ PointDerivation ℂ A)
    {β : LinearMap.BilinForm ℂ (PointDerivation ℂ A)}
    (hβ : H.IsLongRootNormalized (β.compl₁₂ η.toLinearMap η.toLinearMap)) :
    ∃ (V : BlockRepresentation ℂ A) (m : ℕ), 0 < m ∧ V.IsIrreducible ∧
      (FDComod.ofMatrix V.c V.isComatrix).traceForm = m • β := by
  have : LieAlgebra.IsKilling ℂ (PointDerivation ℂ A) := LieAlgebra.isKilling_of_equiv η
  obtain ⟨u, block, hblock, hind⟩ := FurtherProofs.CompactFactors.exists_unitaryBlocks ρ
  let w : K →* Matrix.unitaryGroup (Fin n) ℂ := (MulAut.conj u).toMonoidHom.comp ρ
  have hw : Continuous w := (continuous_const.mul hρ).mul continuous_const
  obtain ⟨V, -, -, hV⟩ := exists_doubling hκ hw ((MulAut.conj u).injective.comp hinj) hblock hind
  let M := FDComod.ofMatrix V.c V.isComatrix
  let φ : L →ₗ⁅ℂ⁆ Matrix (Fin V.n) (Fin V.n) ℂ :=
    (LinearMap.toMatrixAlgEquiv' : Module.End ℂ (Fin V.n → ℂ) ≃ₐ[ℂ] _).toAlgHom.toLieHom.comp
      ((PointDerivation.differential M).comp η.toLieHom)
  have hM : Algebra.adjoin ℂ (FDComod.coeffSpan (FDComod.ofMatrix V.c V.isComatrix) : Set A) =
      ⊤ := by
    refine top_le_iff.1 (V.adjoin_eq_top.ge.trans (Algebra.adjoin_mono ?_))
    rw [FDComod.coeffSpan_eq_span_of_basis _ (Pi.basisFun ℂ (Fin V.n)) V.c fun j ↦ by
      simpa only [Pi.basisFun_apply] using FDComod.ofMatrix_coact_single V.c V.isComatrix j]
    exact Submodule.subset_span
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x hx ↦
    (map_eq_zero_iff η η.injective).1 (eq_zero_of_action_eq_zero hM
      ((map_eq_zero_iff _ LinearMap.toMatrixAlgEquiv'.injective).1 hx))
  obtain ⟨m, hm, h⟩ := FurtherProofs.CompactFactors.exists_trace_mul_eq hβ hφ
  refine ⟨V, m, hm, V.isIrreducible_of_linearIndependent hV, ?_⟩
  refine LinearMap.ext₂ fun ξ ζ ↦ ?_
  obtain ⟨x, rfl⟩ := η.surjective ξ
  obtain ⟨y, rfl⟩ := η.surjective ζ
  refine Eq.trans ?_ ((h x y).trans (by simp))
  refine (LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin V.n)) _).trans ?_
  rw [LinearMap.toMatrix_eq_toMatrix']
  exact congrArg Matrix.trace (LinearMap.toMatrix'_mul _ _)

end BundleQuotient

end
