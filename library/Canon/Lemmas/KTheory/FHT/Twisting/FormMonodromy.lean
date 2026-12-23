/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Twisting.AlcoveSplitting
import Canon.Lemmas.KTheory.FHT.Twisting.FieldMonodromy

/-!
# Twistings with the monodromy of a form

An integral symmetric form on the coordinates of the torus of a frame, a multiple of each root at
its coroot, is the monodromy of a twisting of the group acting on itself by conjugation, on a
separable Hilbert space of infinite dimension.

## Main results

* `LieStrata.IsCompactFrame.exists_twisting_monodromy`: the twisting.
-/

noncomputable section

open LieAlgebra KTheory KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

namespace LieStrata.IsCompactFrame

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {F : LinearMap.BilinForm ℝ (ι → ℝ)} (hF : IsCompactFrame (matrixSubmonoid G) φ b τ)
  (hsymm : ∀ x y, F x y = F y x)
  (hint : ∀ x y, IsIntegral x → IsIntegral y → ∃ z : ℤ, F x y = z)
  (hFr : ∀ α ∈ rootForms b, ∃ q : ℤ, ∀ x, F x (corootOf b τ α) = q * α x)

include hF hsymm hint hFr

/-- **A twisting with the monodromy of a form.** -/
theorem exists_twisting_monodromy :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (σ : CompactOperatorBundle G (Conjugation G) K P),
      TopologicalSpace.SeparableSpace K ∧ ¬ FiniteDimensional ℂ K ∧
      ∀ i, σ.HasLoopMonodromy hF.torusElement
        (fun s => Conjugation.mk (hF.torusElement (Pi.single i s)))
        fun j => F (Pi.single i 1) (Pi.single j 1) := by
  obtain ⟨D⟩ := hF.nonempty_twistingDatum hFr
  exact ⟨StepSpace D.Index, inferInstance, inferInstance, inferInstance, inferInstance,
    D.Frames hFr, inferInstance, inferInstance, D.twisting hFr, separableSpace_stepSpace,
    not_finiteDimensional_stepSpace, hF.hasLoopMonodromy_of_alcoveSplitting hsymm hint hFr
      (D.alcoveSplitting hFr) (D.isContinuousFamily_alcoveSplitting hFr)
      (D.point_alcoveSplitting hFr) fun a _ hA => D.exists_map_alcoveSplitting hFr hsymm a hA⟩

end LieStrata.IsCompactFrame
