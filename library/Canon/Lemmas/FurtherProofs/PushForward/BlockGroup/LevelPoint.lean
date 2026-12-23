/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.Level
import Canon.Lemmas.FurtherProofs.PushForward.LevelPoint

/-!
# Level points of the powers of a group

The Verlinde ring of a group is evaluated at points of its maximal torus.  A tuple of such points is
one of the group of block diagonal matrices.

## Main results

* `FurtherProofs.PushForward.isLevelPoint_blockEquiv`: **a tuple of level points is a level
  point.**
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting LieAlgebra.IsKilling QuantumGroup
open QuantisationTheory.SurfaceCorrespondence
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- **A tuple of level points is a level point of the group of block diagonal matrices.** -/
theorem isLevelPoint_blockEquiv {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
    [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {N : ℕ}
    {C : CartanDatum (Fin N)} {e : (Σ _ : Unit, Fin N) ≃ ↥b.support} {κ : ℤ}
    (hτ : HasLevel φ H (fun _ => C) e τ (fun _ => κ)) {k : ℕ} {L' : Type} [LieRing L']
    [LieAlgebra ℂ L'] [LieAlgebra.IsKilling ℂ L'] [FiniteDimensional ℂ L']
    {φ' : L' →ₗ[ℂ] Matrix (n × Fin k) (n × Fin k) ℂ} {H' : LieSubalgebra ℂ L'}
    [H'.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H' L'] {b' : (rootSystem H').Base}
    {e' : (Σ _ : Fin k, Fin N) ≃ ↥b'.support}
    (he' : ∀ j i, φ' ((rootSystem H').coroot (e' ⟨j, i⟩ : H'.root) : H') =
      Matrix.blockDiagonal (Pi.single j (φ ((rootSystem H).coroot (e ⟨(), i⟩ : H.root) : H))))
    {h : ℕ} {σ : Fin k → Fin N → ℤ} {t : Fin k → G}
    (ht : ∀ i, IsLevelPoint φ H (fun _ => C) e (fun _ => h) (fun _ => σ i) (t i)) :
    IsLevelPoint φ' H' (fun _ => C) e' (fun _ => h) σ (blockEquiv G (Fin k) t) := by
  obtain ⟨a, ha, -⟩ := hτ.exists_torus
  choose y hy hσ using ht
  have hta : t = fun i => a (y i) := funext fun i =>
    Subtype.ext (Subtype.ext ((hy i).trans (ha _).symm))
  refine ⟨fun x => y x.1 ⟨(), x.2⟩, ?_, fun μ => ?_⟩
  · rw [hta]
    exact toMatrix_blockTorus he' ha fun x => y x.1 ⟨(), x.2⟩
  · have hμ : (weightExp (fun p : Σ _ : Fin k, Fin N => μ p.1 p.2) fun x => y x.1 ⟨(), x.2⟩ : ℂ) =
        ∏ i, (weightExp (fun p : Σ _ : Unit, Fin N => μ i p.2) (y i) : ℂ) := by
      simp only [weightExp, LieStrata.weightForm_apply, Fintype.sum_sigma, Finset.mul_sum,
        Circle.coe_exp, ← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul, Finset.univ_unique,
        Finset.sum_singleton]
    rw [hμ]
    exact Finset.prod_congr rfl fun i _ => (hσ i fun _ => μ i).trans (Fintype.prod_unique _)

end FurtherProofs.PushForward
