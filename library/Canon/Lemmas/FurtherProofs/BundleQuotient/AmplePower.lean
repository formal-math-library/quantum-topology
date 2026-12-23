/-
Chern forms of ample line bundles on the quotient of a stack by charts modulo a group.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.Powers
import Canon.Lemmas.FurtherProofs.ThetaMetric.Generators
import Canon.Lemmas.StatementNotions.AmpleLineBundle.Basic

/-!
# Powers of ample line bundles on the quotient of a stack

## Main results

* `AlgebraicGeometry.QuotientCharts.Quotient.exists_isAmple_tensorPower`: the power of an ample line
  bundle, with its inverse image and its Chern form.
-/

universe v w

open CategoryTheory StatementNotions
open scoped Manifold ContDiff

namespace AlgebraicGeometry.QuotientCharts.Quotient

open Scheme.Modules

/-- A power of an ample line bundle on the quotient with a given Chern form is an ample line bundle
whose inverse image is the power of the inverse image, and its Chern form is the multiple. -/
theorem exists_isAmple_tensorPower {H : Type} [CommRing H] [HopfAlgebra ℂ H] {Y : Type w}
    [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of ℂ))} {ι : Type}
    {A : QuotientCharts H π ι} (Q : A.Quotient) {N : Q.pt.left.Modules} [N.IsQuasicoherent]
    (hN : IsAmple N) {M' : StackModule π} {n : ℕ} (hn : 0 < n)
    (i : Nonempty ((Q.pullModule N).tensorPow n ≅ M'))
    {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] {j : M → analyticPoints Q.pt}
    {w : ∀ y : M, TangentSpace 𝓘(ℝ, F) y [⋀^Fin 2]→L[ℝ] ℝ} (h : HasChernForm 𝓘(ℝ, F) j N w) :
    ∃ N', IsAmple N' ∧ HasChernForm 𝓘(ℝ, F) j N' (n • w) ∧
      Nonempty (StackModule.ofScheme Q.q.app (Limits.Cocone.w ⟨Q.pt, Q.q⟩) N' ≅ M') := by
  obtain ⟨i₁⟩ := nonempty_tensorPower_tensorPower hN.1 n 1
  have h₁ := ThetaMetric.hasChernForm_of_tensorPower_iso h (isInvertible_tensorPower hN.1 n)
    (a := n) one_pos (by simpa using i₁)
  have h₂ : (fun y ↦ ((n : ℝ) / (1 : ℕ)) • w y) = n • w := funext fun y ↦ by
    rw [Nat.cast_one, div_one, Nat.cast_smul_eq_nsmul, Pi.smul_apply]
  rw [h₂] at h₁
  refine ⟨tensorPower N n, (isAmple_tensorPower_iff hN.1 hn).2 hN, h₁, ?_⟩
  rw [StackModule.ofScheme_eq]
  exact ⟨(Q.nonempty_pullModule_tensorPower hN.1 n).some ≪≫ i.some⟩

end AlgebraicGeometry.QuotientCharts.Quotient
