/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FactorDecomposition
import Mathlib.Algebra.Lie.Weights.IsSimple

/-!
# The one factor of a simple compact group

A simply connected compact group of unitary matrices with a simple Lie algebra has a Cartan
subalgebra, a base of its roots and one simple factor, with its coroots in the Lie algebra of the
group.

## Main results

* `FurtherProofs.VerlindeRow.exists_isFactorDecomposition_unit`: this factor.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup KTheory KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.VerlindeRow

/-- **A Cartan subalgebra with its base and the one factor of a simple Lie algebra.** -/
theorem exists_isFactorDecomposition_unit {n : Type} [Fintype n] [DecidableEq n]
    (G : Subgroup (Matrix.unitaryGroup n ℂ)) [CompactSpace G] (L : Type) [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ L]
    (φ : L →ₗ[ℂ] Matrix n n ℂ)
    (hG : IsSimplyConnectedCompactForm (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) φ) :
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (_ : LieModule.IsTriangularizable ℂ H L) (b : (rootSystem H).Base) (N : ℕ)
      (C : CartanDatum (Fin N)) (e : (Σ _ : Unit, Fin N) ≃ ↥b.support),
      IsFactorDecomposition H b (fun _ => C) e ∧ ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) •
        φ ((rootSystem H).coroot a : H) ∈
          Gauge.lieAlgebra (G.toSubmonoid.map (Matrix.unitaryGroup n ℂ).subtype) := by
  classical
  obtain ⟨H, hH, b, B, τ, hA, hBh, hF⟩ := LieStrata.exists_isCompactFrame hG
  obtain ⟨C, hC, hfin⟩ := B.exists_cartanDatum
  have hpair : ∀ x y : b.support,
      (rootSystem H).pairing (x : H.root) (y : H.root) = (C.cartan y x : ℂ) := fun x y => by
    rw [← hC x y, hA]
    simpa using (b.algebraMap_cartanMatrixIn_apply ℤ x y).symm
  let f := (Fintype.equivFin b.support).symm
  let e : (Σ _ : Unit, Fin (Fintype.card b.support)) ≃ b.support :=
    (Equiv.uniqueSigma fun _ : Unit => Fin (Fintype.card b.support)).trans f
  refine ⟨H, hH, inferInstance, b, _, C.comap f f.injective, e,
    ⟨fun _ => hfin.comap _ _, fun _ => ⟨?_, fun S hS hclosed => ?_⟩, fun _ i i' => hpair _ _,
      fun j j' _ _ hne => (hne rfl).elim⟩, fun a ha => ?_⟩
  · have h1 : Nontrivial (Dual ℂ H) := RootPairing.IsIrreducible.nontrivial (rootSystem H)
    have h2 : Nonempty H.root := by
      by_contra h
      have := not_nonempty_iff.1 h
      have h3 := RootPairing.IsRootSystem.span_root_eq_top (P := rootSystem H)
      rw [Set.range_eq_empty, Submodule.span_empty] at h3
      exact bot_ne_top h3
    exact b.support_nonempty.to_subtype.map f.symm
  · obtain ⟨s, hs⟩ := hS
    refine Finset.eq_univ_of_forall fun t => ?_
    have := b.induction_on_cartanMatrix (fun k => f.symm k ∈ S) (i := f s) (j := f t)
      (by simpa using hs) fun i j hi hij => ?_
    · simpa using this
    · by_contra hj
      refine hij ?_
      have h0 : C.cartan (f (f.symm i)) (f (f.symm j)) = 0 := hclosed _ hi _ hj
      rwa [f.apply_symm_apply, f.apply_symm_apply, ← hC, hA] at h0
  · have h := hF.torusDir_mem (Pi.single ⟨a, ha⟩ 1)
    rw [LieStrata.torusDir, map_smul] at h
    convert h using 2
    congr 1
    simp [LieStrata.cartanVec, Pi.single_apply, hBh]

end FurtherProofs.VerlindeRow
