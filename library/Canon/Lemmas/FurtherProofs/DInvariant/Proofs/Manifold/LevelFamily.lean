import Canon.Lemmas.Manifold.NormalisedField
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Following the regular levels of a family of functions

Let `H t`, `t ∈ ℝ`, be a smooth family of functions on a compact manifold with boundary and `C` a
closed set of values which, for `t ∈ [0, 1]`, are regular values taken only at interior points.
Then a smooth family of diffeomorphisms `ψ t`, starting at the identity and fixed near the
boundary, carries the levels of `H 0` at the values in `C` to those of `H t`, side by side.

On `ℝ × M` the time field is corrected by a vertical field on which the differential of `H` is
`1` near the levels, so that the result keeps `H` constant there; its flow, read at the times
`τ t`, is the family.
-/

open Set Filter Function Topology Bundle

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The time field on the product with the line is smooth. -/
theorem contMDiff_timeField :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      (fun p : ℝ × M => (⟨p, ((1 : ℝ), (0 : E))⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ).tangent ∞
      (fun p : ℝ × M => (⟨p.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (contMDiff_modelSpace_constField 𝓘(ℝ, ℝ) (1 : ℝ)).comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M => zeroSection E (TangentSpace I) p.2) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I)
    (M' := M)).comp (h1.prodMk h2)

end FurtherProofs.DInvariant.Manifold
