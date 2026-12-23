import Canon.Lemmas.FurtherTheory.Webster.CapBasis

/-!
# The bimodule of a cap with one strand besides it is free over the diagrams above the cap

For `𝔰𝔩₂`, the red labels `2`, `1`, `1` and the cap on the last two, each element of the bimodule of
a coevaluation is a unique combination of four diagrams below the cap, with diagrams above it as
coefficients.

## Main results

* `FurtherTheory.WebsterCapBasis.existsUnique_combination`: the coefficients exist and are unique.
-/

universe v

namespace FurtherTheory.WebsterCapBasis

open KLR QuantumGroup FoamCat.Webster KhovanovStudies.WebsterCapPassing
open scoped TensorProduct

variable {k : Type v} [Field k] (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k) (D : ℕ)
  [Fact (IsParameterPolynomials (CartanDatum.typeA 1) Q)]

/-- Modulo the relations of a cap with one strand besides it each element is a unique combination of
the four diagrams below the cap. -/
theorem existsUnique_combination {s : StendhalTriple ends below} (hs : HasPlaces s 0 2)
    (h₁ : s.Step (1 : Fin 3) (insertTriple (capPlace 1) middle))
    (b : Fin (Multiset.card below - 1)) (hb : s.Adjacent b) (z : Above Q ⊗[k] Below Q) :
    ∃! a : Fin 4 → Above Q, z - ∑ m, a m ⊗ₜ[k] shuffles Q h₁ b hb m ∈
      Submodule.span (Above Q ⊗[k] Below Q)
        (capKilled (CartanDatum.typeA 1) Q D [0] ends (1 : Fin 2) {0} :
          Set (Above Q ⊗[k] Below Q)) := by
  let t := topScalar Q (y := (DualNumber.eps : DualNumber k)) DualNumber.eps_mul_eps
  let M := eval Q (y := (DualNumber.eps : DualNumber k)) DualNumber.eps_mul_eps z
  have h : ∀ a : Fin 4 → Above Q, eval Q (y := (DualNumber.eps : DualNumber k))
      DualNumber.eps_mul_eps (z - ∑ m, a m ⊗ₜ[k] shuffles Q h₁ b hb m) * generator (DualNumber k) =
        0 ↔ ∀ m, t (a m) = M m 0 + M m 1 := fun a => by
    have e : ∀ m, eval Q (y := (DualNumber.eps : DualNumber k)) DualNumber.eps_mul_eps
        (a m ⊗ₜ[k] shuffles Q h₁ b hb m) * generator (DualNumber k) =
          Matrix.single m 0 (t (a m)) := fun m => by
      rw [← eval_shuffles Q h₁ b hb hs, dual_topScalar]
    rw [map_sub, sub_mul, sub_eq_zero, map_sum, Finset.sum_mul, Finset.sum_congr rfl fun m _ => e m,
      ← Matrix.ext_iff]
    refine forall_congr' fun m => ?_
    have hL : ∀ n, (M * generator (DualNumber k)) m n = if n = 0 then M m 0 + M m 1 else 0 :=
      fun n => by
      rw [mul_add, Matrix.add_apply]
      split_ifs with hn
      · rw [hn, Matrix.mul_single_apply_same, Matrix.mul_single_apply_same, mul_one, mul_one]
      · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hn, Matrix.mul_single_apply_of_ne _ _ _ _ _ hn,
          add_zero]
    have hR : ∀ n, (∑ i, Matrix.single i (0 : Fin 4) (t (a i))) m n =
        if n = 0 then t (a m) else 0 := fun n => by
      rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem m (Finset.mem_univ m) fun i _ hi =>
        Matrix.single_apply_of_row_ne hi _ _ _]
      split_ifs with hn
      · rw [hn, Matrix.single_apply_same]
      · exact Matrix.single_apply_of_col_ne _ _ (Ne.symm hn) _
    exact ⟨fun e => ((hR 0).symm.trans (e 0).symm).trans (hL 0), fun e n =>
      (hL n).trans ((if_congr Iff.rfl e.symm rfl).trans (hR n).symm)⟩
  simp only [mem_span_capKilled_iff, h]
  exact ⟨fun m => dual Q (M m 0 + M m 1), fun m => topScalar_dual Q _, fun a ha => funext fun m =>
    (dual_topScalar Q (a m)).symm.trans (congrArg (dual Q) (ha m))⟩

/-- The bimodule of a cap with one strand besides it is free of rank four over the diagrams above
the cap. -/
theorem exists_basis :
    ∃ v : Fin 4 → coevaluationBimodule (CartanDatum.typeA 1) Q D [0] ends (1 : Fin 2) {0},
      ∀ x, ∃! a : Fin 4 → Above Q, x = ∑ m, (a m ⊗ₜ[k] (1 : Below Q)) • v m := by
  obtain ⟨s, hs⟩ := exists_hasPlaces (ν := below) (p := 0) (q := 2) (by omega) card_below.ge
  have h₁ := (step_of_places hs (hasPlaces_capPlace 1)).1 rfl rfl
  let b : Fin (Multiset.card below - 1) := ⟨0, by rw [card_below]; omega⟩
  have hb := adjacent_of_places hs (by decide) (by decide) b
  let N : Submodule (Above Q ⊗[k] Below Q) (Above Q ⊗[k] Below Q) :=
    Submodule.span _ (capKilled (CartanDatum.typeA 1) Q D [0] ends (1 : Fin 2) {0})
  refine ⟨fun m => N.mkQ (1 ⊗ₜ[k] shuffles Q h₁ b hb m), fun x => ?_⟩
  obtain ⟨z, rfl⟩ := N.mkQ_surjective x
  refine (existsUnique_congr fun a => ?_).mp (existsUnique_combination Q D hs h₁ b hb z)
  refine (Submodule.Quotient.eq N).symm.trans (Eq.congr_right ?_)
  refine (map_sum N.mkQ _ _).trans (Finset.sum_congr rfl fun m _ =>
    congrArg N.mkQ (Eq.trans ?_ (RedCrossing.tensor_tmul_mul _ _ _ _).symm))
  rw [mul_one, one_mul]

end FurtherTheory.WebsterCapBasis
