/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CharacterInjective
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.HighestState
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.WeylRecurrence

/-!
# The unit ideal of the representation ring

The invariants of the group ring of the weights are the characters of the classes in the
representation ring of a simply connected compact group.  So the number one is a combination of the
representations whose highest weights are large multiples of a given one, with coefficients in the
representation ring.

## Main results

* `FurtherProofs.CoherentStates.exists_character_eq_weightValue`: invariants are characters;
* `FurtherProofs.CoherentStates.exists_sum_character_mul_trace_eq_one`: the unit ideal.
-/

open Module LieAlgebra LieAlgebra.IsKilling LieStrata QuantumGroup KTheory
  KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.CoherentStates

variable {ι : Type*} [Fintype ι] {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {n : Type*} [Fintype n] [DecidableEq n]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ}
  {b : LieAlgebra.Basis ι H} {τ : L →ₛₗ[starRingEnd ℂ] L} {C : CartanDatum ι}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b τ) (hC : ∀ i j, b.A i j = C.cartan j i)
  (hfin : C.IsFiniteType)

include hF hC hfin

/-- **Invariants are characters**: an invariant element of the group ring of the weights gives the
character of a class in the representation ring on the torus. -/
theorem exists_character_eq_weightValue {f : AddMonoidAlgebra ℤ (ι → ℤ)} (hf : f ∈ invariants C) :
    ∃ c : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)), ∀ (g : G) (z : ι → ℝ),
      toMatrix G g = torusPoint b φ z → equivariantK0.character g c = weightValue z f := by
  obtain ⟨a, ha, rfl⟩ := hfin.exists_eq_sum_smul_weylCharacter (mem_invariants.1 hf)
  choose k π ρ v h using exists_isHighestState (C := C) hF hC
  let c : a.support → equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) := fun μ =>
    idemClass 1 (π fun i => (μ.1 i).toNat) (h _).irreducible.continuous 1 IsIdempotentElem.one
      intertwines_one
  refine ⟨∑ μ : a.support, a μ • c μ, fun g z hg => ?_⟩
  rw [Finsupp.sum, map_sum, map_sum (weightValue z), ← Finset.sum_coe_sort a.support fun μ =>
    weightValue z (a μ • C.weylCharacter μ)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_zsmul, equivariantK0.character_idemClass_one, (h _).trace_eq z g hg, map_zsmul]
  congr 3
  exact funext fun i => Int.toNat_of_nonneg (ha μ μ.2 i)

/-- **The unit ideal**: if the representations `V m` have the characters of the multiples `m • l` of
a weight, then the number one is a combination of those with large `m`, with coefficients in the
representation ring. -/
theorem exists_sum_character_mul_trace_eq_one [DecidableEq ι] (l : ι → ℤ) {d : ℕ → ℕ}
    {V : ∀ m, G →* Matrix (Fin (d m)) (Fin (d m)) ℂ}
    (hV : ∀ (m : ℕ) (g : G) (z : ι → ℝ), toMatrix G g = torusPoint b φ z →
      (V m g).trace = weightValue z (C.weylCharacter (m • l))) (N : ℕ) :
    ∃ (s : Finset ℕ) (c : ℕ → equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))), (∀ m ∈ s, N < m) ∧
      ∀ g, ∑ m ∈ s, equivariantK0.character g (c m) * (V m g).trace = 1 := by
  obtain ⟨s, f, hs, h1⟩ := exists_sum_mul_weylCharacter_eq_one hfin l N
  choose c hc using fun m => exists_character_eq_weightValue hF hC hfin (f m).2
  refine ⟨s, c, hs, fun g => ?_⟩
  obtain ⟨k, hk⟩ := hF.exists_smul_torusElement (Conjugation.mk g)
  set y := hF.classPoint (Conjugation.mk g) with hy
  have hg : g = k * hF.torusElement y * k⁻¹ := hk.symm
  have ht := hF.toMatrix_torusElement y
  have hV' (m : ℕ) : (V m g).trace = weightValue y (C.weylCharacter (m • l)) := by
    rw [← hV m _ y ht, hg, map_mul, map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← map_mul,
      inv_mul_cancel, map_one, one_mul]
  have hc' (m : ℕ) : equivariantK0.character g (c m) = weightValue y (f m) := by
    rw [← hc m _ y ht, hg, equivariantK0.character_conj]
  simp only [hV', hc', ← map_mul, ← map_sum]
  rw [← map_one (weightValue y), ← h1]

end FurtherProofs.CoherentStates
