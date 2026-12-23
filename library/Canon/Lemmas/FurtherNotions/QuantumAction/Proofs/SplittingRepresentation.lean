/-
The quantum representation on the space of a Heegaard splitting by operators of links.
-/
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SplittingOperators
import Canon.WRT.QuantumRepresentation

/-!
# The quantum representation and the operators of links

Let `s` be a Heegaard splitting of the 3-sphere along a surface `F`.  A homomorphism from the
mapping class group of `F` to the automorphisms of the space of the splitting modulo scalars is the
quantum representation exactly when its lifts carry the operator of every framed link of `F × ℝ` to
that of its image.  This holds for every splitting and at every index of the theory.

## Main result

* `FurtherNotions.QuantumAction.isQuantumRepresentation_iff`
-/

open scoped Manifold ContDiff
open Skein WRT

noncomputable section

namespace FurtherNotions.QuantumAction

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

/-- **The quantum representation by operators of links.**  The quantum representation of the theory
of index `p` at `A` is the homomorphism all of whose lifts carry the operator of a framed link of
`F × ℝ` to that of its image. -/
theorem isQuantumRepresentation_iff {p : ℕ} {A : ℂˣ}
    {ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)} :
    IsQuantumRepresentation s p A ρ ↔ 3 ≤ p ∧ IsPrimitiveRoot A (2 * p) ∧
      ∀ (f : Surface.diffeoGroup oF (∅ : Set F)) (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
        QuotientGroup.mk T = ρ (QuotientGroup.mk f) →
          ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
            (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
              T.toLinearMap ∘ₗ
                  skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
                skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ
                  T.toLinearMap := by
  refine and_congr_right fun hp => and_congr_right fun hA => ⟨fun h => (h ρ).2 rfl, fun h ρ' =>
    ⟨fun h' => MonoidHom.ext fun φ => ?_, fun e => e ▸ h⟩⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨T, hT⟩ := QuotientGroup.mk_surjective (ρ (QuotientGroup.mk f))
  obtain ⟨T', hT'⟩ := QuotientGroup.mk_surjective (ρ' (QuotientGroup.mk f))
  rw [← hT, ← hT']
  refine mk_eq_mk_of_comp_skeinOperator s
    (span_range_skeinOperator_eq_top s hp hA.eq_orderOf.symm) f ?_
  rintro U (rfl | rfl)
  exacts [h' f _ hT', h f _ hT]

end FurtherNotions.QuantumAction
