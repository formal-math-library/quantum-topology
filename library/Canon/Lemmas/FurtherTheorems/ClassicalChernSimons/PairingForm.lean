/-
The two-form of a surface that pairs the curvature of a connection with a section of the adjoint
bundle.
-/
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.CurvaturePairing

/-!
# The two-form `⟨Ω(A) ∧ ζ⟩`

For a connection `A` and a section `ζ` of the adjoint bundle, read as an equivariant function on the
total space, there is exactly one two-form of the surface that pulls back to `⟨Ω(A), ζ⟩`. It is
smooth.

## Main definitions and results

* `FurtherTheorems.ClassicalChernSimons.IsCurvaturePairing`: the two-form.
* `FurtherTheorems.ClassicalChernSimons.exists_isCurvaturePairing`, `IsCurvaturePairing.eq`: it exists
  and is unique.
-/

open Bundle MulOpposite Set Manifold ChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : SurfaceBundle I G} {ζ : P.bundle.E → GroupLieAlgebra I G}
  {pol : LieGroup.InvariantQuadraticForm I G}

/-- The two-form `β` of the surface pulls back to `⟨Ω(A), ζ⟩`, for the curvature `Ω(A)` of the
connection `A`. -/
def IsCurvaturePairing (pol : LieGroup.InvariantQuadraticForm I G) (A : P.Connection)
    (ζ : P.bundle.E → GroupLieAlgebra I G)
    (β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  ∀ (q : P.bundle.E) (u v : TangentSpace P.IQ q),
    β (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
        mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
      pol.1 ![LieGroup.curvatureForm I P.IQ A.1 q u v, ζ q]

omit [FiniteDimensional ℝ E] in
/-- The form `⟨Ω(A) ∧ ζ⟩` is unique. -/
theorem IsCurvaturePairing.eq {A : P.Connection}
    {β β' : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : IsCurvaturePairing pol A ζ β) (hβ' : IsCurvaturePairing pol A ζ β') : β = β' :=
  surfaceForm_ext fun q u v => (hβ q u v).trans (hβ' q u v).symm

/-- The form `⟨Ω(A) ∧ ζ⟩` exists. -/
theorem exists_isCurvaturePairing (pol : LieGroup.InvariantQuadraticForm I G) (A : P.Connection)
    (hζ : ContMDiff P.IQ 𝓘(ℝ, E) ∞ fun q => @id E (ζ q))
    (hζg : ∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q)) :
    ∃ β, IsCurvaturePairing pol A ζ β :=
  (exists_curvaturePairing pol A hζ hζg).imp fun _ h => h.2

/-- The form `⟨Ω(A) ∧ ζ⟩` is smooth. -/
theorem IsCurvaturePairing.isSmoothForm {A : P.Connection}
    {β : (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : IsCurvaturePairing pol A ζ β) (hζ : ContMDiff P.IQ 𝓘(ℝ, E) ∞ fun q => @id E (ζ q))
    (hζg : ∀ (g : G) q, ζ (op g • q) = LieGroup.adjoint I G g⁻¹ (ζ q)) :
    IsSmoothForm (𝓡 2) β := by
  obtain ⟨β', hβ', h⟩ := exists_curvaturePairing pol A hζ hζg
  rwa [hβ.eq h]

end FurtherTheorems.ClassicalChernSimons

end
