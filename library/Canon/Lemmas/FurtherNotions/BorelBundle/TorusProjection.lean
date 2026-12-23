import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure

/-!
# The projection of a Borel subgroup to its maximal torus

In a connected reductive group a Borel subgroup is the semidirect product of its maximal torus `T`
and its unipotent radical `N`, so there is exactly one homomorphism to `T` that is the identity on
`T` and trivial on `N`.

## Main results

* `FurtherNotions.BorelBundle.existsUnique_torusProjection`
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra HopfAlgebra.BorelTorus
open scoped MonObj TensorProduct

namespace FurtherNotions.BorelBundle

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The functions of a maximal torus of a reductive group map to those of the Borel subgroup by
the projection along the unipotent radical. -/
theorem exists_retraction (hG : IsReductive k H) (P : BorelTorus k H X) :
    Function.Injective P.productHom ∧ ∃ r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel,
      ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1 := by
  classical
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  exact ⟨hinj, P.exists_torusRetraction hinj hdeg⟩

/-- A Borel subgroup of a reductive group has exactly one homomorphism to its maximal torus that is
the identity on the torus and trivial on the unipotent radical. -/
theorem existsUnique_torusProjection (hG : IsReductive k H) (P : BorelTorus k H X) :
    ∃! π : P.borelGroup ⟶ P.torusGroup,
      IsMonHom π ∧ P.torusInclusion ≫ π = 𝟙 P.torusGroup ∧ P.radicalInclusion ≫ π = 1 := by
  obtain ⟨hinj, r, hr⟩ := exists_retraction hG P
  refine ⟨borelProjection r, ⟨inferInstance, torusInclusion_borelProjection hr,
    radicalInclusion_borelProjection hr⟩, ?_⟩
  rintro π ⟨_, h₁, h₂⟩
  obtain ⟨τ, n, h⟩ := exists_torus_mul_radical hinj hr (𝟙 P.borelGroup)
  have key (ρ : P.borelGroup ⟶ P.torusGroup) [IsMonHom ρ] (h₁ : P.torusInclusion ≫ ρ = 𝟙 _)
      (h₂ : P.radicalInclusion ≫ ρ = 1) : ρ = τ := by
    have := congrArg (· ≫ ρ) h
    simpa only [Category.id_comp, MonObj.mul_comp, Category.assoc, h₁, h₂, MonObj.comp_one, mul_one,
      Category.comp_id] using this
  exact (key π h₁ h₂).trans (key _ (torusInclusion_borelProjection hr)
    (radicalInclusion_borelProjection hr)).symm

end FurtherNotions.BorelBundle
