/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LowDimensionalTopology.Witten.WeylDimension
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.Basic
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.LineStabiliser
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.RepresentationRing
import Canon.Lemmas.FurtherProofs.PushForward.CoherentStates.UnitIdeal

/-!
# Coherent states of a simply connected compact group

The multiples `N ρ` of the half sum of the positive roots are the highest weights of irreducible
representations with highest weight vectors `v_N` of length one.  These are coherent states: the
dimensions are `(N + 1) ^ p` for the number `p` of the positive roots, the representations generate
the unit ideal of the representation ring, and only the elements of the maximal torus keep the line
of `v_1`.

## Main results

* `FurtherProofs.CoherentStates.IsHighestState.dim_eq`: the dimensions;
* `LieStrata.IsCompactFrame.exists_coherentStates`: coherent states.
-/

open Module LieAlgebra LieAlgebra.IsKilling LieStrata Matrix NormedSpace KTheory
  KTheory.ConjugationTwisting QuantumGroup
open scoped Matrix.Norms.L2Operator ComplexConjugate

noncomputable section

namespace FurtherProofs.CoherentStates

variable {ι : Type*} [Fintype ι] {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {n : Type*} [Fintype n] [DecidableEq n]
  {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H}
  {τ : L →ₛₗ[starRingEnd ℂ] L} {C : CartanDatum ι}

namespace IsHighestState

variable {c : ι → ℕ} {k : ℕ} {π : G →* Matrix (Fin k) (Fin k) ℂ}
  {ρ : L →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ} {v : Fin k → ℂ}

omit [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **The dimension** of the representation whose highest weight is a multiple of the half sum of
the positive roots. -/
theorem dim_eq (hfin : C.IsFiniteType) {N : ℕ}
    (h : IsHighestState G φ b τ C (fun _ => N) π ρ v) :
    k = (N + 1) ^ hfin.finite_positiveRoots.toFinset.card := by
  have h1 := h.trace_eq 0 1
    (show (1 : Matrix n n ℂ) = torusPoint b φ 0 by simp [torusPoint, torusDir])
  rw [map_one, trace_one, Fintype.card_fin, weightValue_apply] at h1
  have h2 := LowDimensionalTopology.Witten.sum_coeff_weylCharacter_mul_prod_form hfin fun _ => (N : ℤ)
  have h3 : (fun _ => (N : ℤ)) + C.rho = ((N + 1 : ℕ) : ℤ) • C.rho := by
    ext i
    simp [CartanDatum.rho]
  simp only [h3, C.form_smul_right, Int.cast_mul, Finset.prod_mul_distrib, Finset.prod_const] at h2
  have h4 := mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun β hβ => Int.cast_ne_zero.2
    (C.form_pos ((Set.Finite.mem_toFinset _).1 hβ).2
      (C.ne_zero_of_mem_roots ((Set.Finite.mem_toFinset _).1 hβ).1) fun _ => one_pos).ne') h2
  have h5 : ((k : ℝ) : ℂ) =
      ((((N + 1 : ℕ) : ℤ) : ℝ) ^ hfin.finite_positiveRoots.toFinset.card : ℝ) := by
    rw [← h4, Complex.ofReal_natCast, h1, Finsupp.sum, Finsupp.sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [weightCharacter]
  exact_mod_cast h5

/-- The overlap for the weight zero. -/
theorem overlap_eq_one [DecidableEq ι] (hF : IsCompactFrame (matrixSubmonoid G) φ b τ)
    (h : IsHighestState G φ b τ C (fun _ => 0) π ρ v) (g : G) : star v ⬝ᵥ π g *ᵥ v = 1 := by
  obtain ⟨w, hw, hg⟩ := exists_toMatrix_eq_exp hF g
  have h0 : IsHighestPair b (0 : L →ₗ[ℂ] Matrix (Fin 1) (Fin 1) ℂ)
      (fun _ => ((0 : ℕ) : ℂ)) 1 1 :=
    ⟨fun _ _ => by simp, fun _ => by simp, fun _ _ _ _ _ => by simp, fun _ => by simp, by simp⟩
  rw [h.exp_eq w hw g hg, dotProduct_exp_mulVec_eq (h.isHighestPair hF) h0 w]
  simp

end IsHighestState

/-- **The overlaps** of the multiples of a weight are powers. -/
theorem overlap_eq_pow [DecidableEq ι] (hF : IsCompactFrame (matrixSubmonoid G) φ b τ) {k : ℕ → ℕ}
    {π : ∀ N, G →* Matrix (Fin (k N)) (Fin (k N)) ℂ}
    {ρ : ∀ N, L →ₗ[ℂ] Matrix (Fin (k N)) (Fin (k N)) ℂ} {v : ∀ N, Fin (k N) → ℂ}
    (h : ∀ N, IsHighestState G φ b τ C (fun _ => N) (π N) (ρ N) (v N)) (N : ℕ) (g : G) :
    star (v N) ⬝ᵥ π N g *ᵥ v N = (star (v 1) ⬝ᵥ π 1 g *ᵥ v 1) ^ N := by
  induction N with
  | zero => rw [pow_zero, (h 0).overlap_eq_one hF]
  | succ N ih => rw [pow_succ, ← ih, ← IsHighestState.overlap_add hF (h N) (h 1) (h (N + 1))]

end FurtherProofs.CoherentStates

namespace LieStrata.IsCompactFrame

open FurtherProofs.CoherentStates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {n : Type*} [Fintype n]
  [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {τ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b τ)

/-- **Coherent states** of a simply connected compact group, for which only the elements of the
maximal torus have an overlap of absolute value one. -/
theorem exists_coherentStates : ∃ C : CoherentStates G, C.GeneratesUnit ∧
    ∀ g, ‖C.overlap g‖ = 1 → ∃ x, g = hF.torusElement x := by
  obtain ⟨D, hD, hfin⟩ := b.exists_cartanDatum
  choose k π ρ v h using fun N : ℕ => exists_isHighestState hF hD fun _ => N
  set p := hfin.finite_positiveRoots.toFinset.card with hp
  let C : CoherentStates G :=
    { dim := k
      rep := π
      irreducible := fun N => (h N).irreducible
      state := v
      costate := fun N => star (v N)
      overlap := fun g => star (v 1) ⬝ᵥ π 1 g *ᵥ v 1
      overlap_one := by rw [map_one, one_mulVec, (h 1).norm_eq_one]
      overlap_inv := (h 1).overlap_inv
      norm_overlap_le := (h 1).norm_overlap_le
      costate_dotProduct := overlap_eq_pow hF h
      growth := 2 ^ p
      dim_le := fun N => by
        rw [(h N).dim_eq hfin, (h (N / 2)).dim_eq hfin, ← hp]
        have h2 : N + 1 ≤ 2 * (N / 2 + 1) := by omega
        calc (((N + 1) ^ p : ℕ) : ℝ) ≤ ((2 * (N / 2 + 1)) ^ p : ℕ) :=
              Nat.cast_le.2 (Nat.pow_le_pow_left h2 p)
          _ = 2 ^ p * ((N / 2 + 1) ^ p : ℕ) := by rw [mul_pow]; push_cast; rfl }
  refine ⟨C, fun M => ?_, fun g hg => ?_⟩
  · obtain ⟨s, c, hs, hc⟩ := exists_sum_character_mul_trace_eq_one hF hD hfin (fun _ => 1)
      (d := k) (V := π) (fun m g z hg => by
        rw [(h m).trace_eq z g hg]
        congr 2
        ext i
        simp) M
    refine ⟨s.image (· - M), fun j => c (M + j), ?_⟩
    rw [Finset.sum_image fun m hm m' hm' hmm => by
      have := hs m hm
      have := hs m' hm'
      omega]
    refine equivariantK0.eq_of_character_eq fun g => ?_
    refine Eq.trans ?_ (equivariantK0.character_idemClass_one _ _).symm
    rw [map_sum, MonoidHom.one_apply, trace_one, Fintype.card_fin, Nat.cast_one, ← hc g]
    refine Finset.sum_congr rfl fun m hm => ?_
    show equivariantK0.character g (k0Product _ (c (M + (m - M))) _) = _
    rw [character_k0Product, Nat.add_sub_cancel' (hs m hm).le, CoherentStates.repClass,
      equivariantK0.character_idemClass_one]
  · obtain ⟨z, hz⟩ := (h 1).exists_eq_torusPoint hF (fun _ => one_pos) hg
    exact ⟨z, toMatrix_injective (hz.trans (hF.toMatrix_torusElement z).symm)⟩

end LieStrata.IsCompactFrame
