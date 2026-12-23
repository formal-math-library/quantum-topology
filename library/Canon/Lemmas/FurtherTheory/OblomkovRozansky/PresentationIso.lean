/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictRetract
import Canon.Lemmas.MatrixFactorization.EquivariantConstantMap
import Canon.Lemmas.StatementNotions.OblomkovRozansky.KoszulPresentation

/-!
# Factorizations with the same presentation are isomorphic

A linear equivalence that commutes with the group, the parity, the differential and all corrections
is an isomorphism of equivariant factorizations.  So a Koszul matrix, the action on its generators
and the corrections determine the factorization.

## Main results

* `FurtherTheory.KoszulPresentation.nonempty_iso`.
-/

noncomputable section

open MatrixFactorization
open MatrixFactorization.EquivariantFactorization (IsConstantMap)

namespace FurtherTheory

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

/-- A linear map that commutes with the group, the parity and the differentials at all forms is a
map of factorizations. -/
theorem isConstantMap_of_diff {F' : S.Point → ℂ} {X : MixedFactorization S F}
    {Y : MixedFactorization S F'} {L : X.carrier →ₗ[ℂ] Y.carrier}
    (hrep : ∀ h v, L (X.rep h v) = Y.rep h (L v)) (hsign : ∀ v, L (X.sign v) = Y.sign (L v))
    (hdiff : ∀ T z v, L (X.diff T z v) = Y.diff T z (L v)) : IsConstantMap X Y L where
  map_rep := hrep
  map_sign := hsign
  map_total v T z := by
    have hconj : ∀ (k : ℕ) U z v, L ((conjParity X.sign X.sign ^ k) (X.diff U z) v) =
        (conjParity Y.sign Y.sign ^ k) (Y.diff U z) (L v) := fun k => by
      induction k with
      | zero => exact hdiff
      | succ k ih =>
        intro U z v
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, conjParity_apply,
          conjParity_apply, hsign, ih, hsign]
    have hs : (fun T z => L ((Forms.single ∅ fun _ => v : Finset (Root n ℓ) → S.Point → _) T z)) =
        Forms.single ∅ fun _ => L v := IsConstantMap.comp_single L v
    have hce := congrFun (congrFun (BorelSpace.ceOn_pointwise X.rational Y.rational
      (L := fun _ => L) (fun w => const_mem_regularMaps (L w)) (fun a t _ w => hrep _ w)
      Finset.univ (BorelSpace.single_mem_cochains ∅ (const_mem_regularMaps v))) T) z
    rw [hs] at hce
    show L (S.ce X.rep _ T z + S.act X.sign X.sign X.diff _ T z) =
      S.ce Y.rep _ T z + S.act Y.sign Y.sign Y.diff _ T z
    rw [map_add, BorelSpace.ce, BorelSpace.ce, hce, BorelSpace.act, BorelSpace.act, Forms.mul,
      Forms.mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [map_smul]
    congr 1
    refine (hconj _ _ _ _).trans (congrArg _ ?_)
    exact congrFun (congrFun hs _) z

variable {ι : Type} [Fintype ι] {a b : ι → S.Point → ℂ}
  {ρ : EquivGroup G n ℓ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} {X X' : MixedFactorization S F}

/-- **The matrix, the action on the generators and the corrections determine the factorization.** -/
theorem KoszulPresentation.nonempty_iso (P : KoszulPresentation a b ρ X)
    (P' : KoszulPresentation a b ρ X') (h : ∀ T ≠ ∅, ∀ z v,
      P.gens.symm (X.diff T z (P.gens v)) = P'.gens.symm (X'.diff T z (P'.gens v))) :
    Nonempty (X ≅ X') := by
  refine ⟨IsConstantMap.iso (e := P.gens.symm.trans P'.gens) (isConstantMap_of_diff (fun h v => ?_)
    (fun v => ?_) fun T z v => ?_)⟩ <;> obtain ⟨v, rfl⟩ := P.gens.surjective v
  · simp [P.rep_gens, P'.rep_gens]
  · simp [P.sign_gens, P'.sign_gens]
  · rcases eq_or_ne T ∅ with rfl | hT
    · simp [P.diff_gens, P'.diff_gens]
    · simp [h T hT]

end FurtherTheory
