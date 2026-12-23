/-
The Lie algebra of the complexification of a compact simply connected Lie group.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.LowDimensionalTopology.Complexification.Differential
import Canon.Lemmas.FurtherProofs.CompactFactors.MatrixForm
import Canon.Lemmas.FurtherProofs.CompactFactors.Products
import Canon.Lemmas.FurtherProofs.VerlindeGroup.Differential

/-!
# The Lie algebra of the complexification

The differential at the identity identifies the complexified Lie algebra of a compact simply
connected Lie group with the Lie algebra of the complexification.

## Main results

* `FurtherProofs.CompactFactors.exists_lieEquiv_pointDerivation`
-/

open LowDimensionalTopology.Complexification HopfAlgebra LieGroup WithConv
open scoped ContDiff Manifold Matrix.Norms.L2Operator TensorProduct

namespace FurtherProofs.CompactFactors

/-- The Lie algebra of the complexification is the complexified Lie algebra. -/
theorem exists_lieEquiv_pointDerivation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
    [SimplyConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G] {A : Type*} [CommRing A] [HopfAlgebra ℂ A]
    {ι : G →* WithConv (A →ₐ[ℂ] ℂ)} (hι : IsComplexification ι)
    {δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] PointDerivation ℂ A} (hδ : IsDifferential 𝓘(ℝ, E) ι δ) :
    ∃ Δ : (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆ PointDerivation ℂ A,
      ∀ Z : GroupLieAlgebra 𝓘(ℝ, E) G, Δ (1 ⊗ₜ Z) = δ Z := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨n, ρ₀, Φ, hρ₀, hinj₀, hΦ, hd⟩ := exists_matrixForm E G
  let ρ : G →* Matrix (Fin n) (Fin n) ℂ := (Matrix.unitaryGroup (Fin n) ℂ).subtype.comp ρ₀
  have hρ : Continuous ρ := continuous_subtype_val.comp hρ₀
  have hinj : Function.Injective ρ := Subtype.val_injective.comp hinj₀
  have hu (g) : ρ g ∈ Matrix.unitaryGroup (Fin n) ℂ := (ρ₀ g).2
  have hrange : LinearMap.range Φ = Submodule.span ℂ (Gauge.lieAlgebra (MonoidHom.mrange ρ)) := by
    rw [hΦ.range_eq, ← MonoidHom.map_mrange]
    rfl
  obtain ⟨η, hη⟩ := VerlindeRow.exists_lieEquiv hρ hinj hu hΦ.map_lie hΦ.injective hrange
  have hι' := isComplexification_toPoints hρ hinj hu
  obtain ⟨f, hf⟩ := exists_bialgHom hι hι' (q := MonoidHom.id G) continuous_id
  obtain ⟨g, hg⟩ := exists_bialgHom hι' hι (q := MonoidHom.id G) continuous_id
  have hfg (x) : f (g x) = x := hι.injective (funext fun h => (hf h _).trans (hg h x))
  have hgf (x) : g (f x) = x := hι'.injective (funext fun h => (hg h _).trans (hf h x))
  let Δ : PointDerivation ℂ (ClosureRing ρ) ≃ₗ⁅ℂ⁆ PointDerivation ℂ A :=
    { PointDerivation.map g with
      invFun := PointDerivation.map f
      left_inv := fun D => PointDerivation.ext fun x =>
        congrArg (PointDerivation.toForm ℂ _ D) (hgf x)
      right_inv := fun D => PointDerivation.ext fun x =>
        congrArg (PointDerivation.toForm ℂ _ D) (hfg x) }
  refine ⟨η.trans Δ, fun Z => ?_⟩
  have hZ : η (1 ⊗ₜ Z) = differential E hρ hu Z := derivMatrix_injective <| by
    rw [hη, hd, derivMatrix_differential]
  refine PointDerivation.ext fun a => ?_
  obtain ⟨D, hD, hDZ⟩ := hδ a
  obtain ⟨D', hD', hDZ'⟩ := isDifferential_differential (E := E) hρ hu (g a)
  rw [show (fun h => (toPoints ρ h).ofConv (g a)) = fun h => (ι h).ofConv a from
    funext fun h => hg h a] at hD'
  rw [hDZ, hasMFDerivAt_unique hD hD']
  change PointDerivation.toForm ℂ A (PointDerivation.map g (η (1 ⊗ₜ Z))) a = _
  rw [hZ, PointDerivation.toForm_map]
  exact hDZ' Z

end FurtherProofs.CompactFactors
