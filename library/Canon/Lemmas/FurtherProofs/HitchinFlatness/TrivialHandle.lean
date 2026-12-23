/-
Irreducible representations of a surface group that are trivial on a curve of a handle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuaternionRep
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergExistence

/-!
# Irreducible representations trivial on a curve of a handle

In each of the cases in which the moduli space has a smooth projective model there is an irreducible
representation that is trivial on the first curve of a handle and commutes with a velocity on the
second.

## Main results

* `FurtherProofs.HitchinFlatness.exists_fixed_velocity_of_univ`: all classes are irreducible.
* `FurtherProofs.HitchinFlatness.exists_fixed_velocity_genusTwo`: genus two, rank two, degree
  zero.
-/

open FurtherTheory.Faithful FlatConnection Matrix Quaternion QuantumRep.SUn Set
open scoped commutatorElement

noncomputable section

namespace FurtherProofs.HitchinFlatness

/-- When all classes are irreducible, some representation is trivial on a handle. -/
theorem exists_fixed_velocity_of_univ {g n : ℕ} {d : ZMod n} (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hirr : irreducibleModuli g n d = univ) : ∃ (ρ : IrreducibleRep g n d) (i : Fin g)
      (X : skewTraceFree n), tuple ρ (i, 0) = 1 ∧ adjointAction ρ (FreeGroup.of (i, 1)) X = X ∧
        X ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, b, -, -, hab⟩ := exists_clock_shift d
  let k : Fin g := ⟨0, by omega⟩
  let i : Fin g := ⟨1, by omega⟩
  have hik : i ≠ k := fun h => by simpa [i, k] using congrArg Fin.val h
  obtain ⟨ρ, hρ⟩ := exists_tuple_eq_of_univ hirr
    (a := fun x => if x = (k, 0) then a else if x = (k, 1) then b else 1) (by
      rw [mk_surfaceWord, Goldman.commutatorPrefix_self, map_list_prod, List.map_ofFn,
        List.ofFn_eq_map, List.prod_map_eq_pow_single k _ fun i hi _ => ?_,
        List.count_eq_one_of_mem (List.nodup_finRange g) (List.mem_finRange k), pow_one, ← hab]
      · simp
      · simp [hi])
  have h1 : ∀ j, tuple ρ (i, j) = 1 := fun j => by simp [hρ, hik]
  have h2 : ρ.holonomy (FreeGroup.of (i, 1)) = 1 := by
    rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of]
    exact congrArg Subtype.val (h1 1)
  have h3 : 0 < Module.finrank ℝ (skewTraceFree n) := by
    have h4 : Module.finrank ℝ (skewTraceFree n) = n ^ 2 - 1 := finrank_suAlgebra n
    have h5 : 2 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
    omega
  have := Module.nontrivial_of_finrank_pos h3
  obtain ⟨X, hX⟩ := exists_ne (0 : skewTraceFree n)
  exact ⟨ρ, i, X, h1 0, Subtype.ext (by simp [adjointAction, h2]), hX⟩

/-- In genus two, rank two and degree zero the representation with the values `1`, `i`, `1`, `j` is
irreducible. -/
theorem exists_fixed_velocity_genusTwo : ∃ (ρ : IrreducibleRep 2 2 0) (i : Fin 2)
    (X : skewTraceFree 2), tuple ρ (i, 0) = 1 ∧ adjointAction ρ (FreeGroup.of (i, 1)) X = X ∧
      X ≠ 0 := by
  let p : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let q : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  let a : Tip.Quadruple := fun x => if x = (0, 1) then p else if x = (1, 1) then q else 1
  have hnorm : ∀ x : ℍ[ℝ], normSq x = 1 → ‖x‖ = 1 := fun x hx => by
    rw [normSq_eq_norm_mul_self] at hx
    nlinarith [norm_nonneg x]
  have hp : ‖p‖ = 1 := hnorm p (by rw [normSq_def']; simp only [p]; norm_num)
  have hq : ‖q‖ = 1 := hnorm q (by rw [normSq_def']; simp only [q]; norm_num)
  have hstar : ∀ x : ℍ[ℝ], ‖x‖ = 1 → x * star x = 1 := fun x hx => by
    rw [self_mul_star, ← coe_one, normSq_eq_norm_mul_self, hx, one_mul]
  have hpp := hstar p hp
  obtain ⟨ρ, hρ⟩ := Tip.exists_quad_eq (a := a) (fun x => by
      by_cases h0 : x = (0, 1)
      · simp [a, h0, hp]
      · by_cases h1 : x = (1, 1) <;> simp [a, h0, h1, hq])
    (by simp [Tip.relator, a, hpp, hstar q hq])
  have hirr : (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0) ∈ irreducibleModuli 2 2 0 :=
    Tip.mk_mem_irreducibleModuli.2 fun h => by
      have h1 : p * q = q * p := by simpa [hρ, a] using (h (0, 1) (1, 1)).eq
      have h2 := congrArg QuaternionAlgebra.imK h1
      rw [imK_mul, imK_mul] at h2
      simp only [p, q] at h2
      norm_num at h2
  have h1 : Tip.quat (ρ.1 (some (0, 0))) = 1 := (congrFun hρ (0, 0)).trans (by simp [a])
  have h2 : (ρ.1 (some (0, 1))).1 = toMatrix p := by
    rw [← Tip.toMatrix_quat]
    exact congrArg toMatrix ((congrFun hρ (0, 1)).trans (by simp [a]))
  let σ : IrreducibleRep 2 2 0 := ⟨ρ, isIrreducible_of_mk_mem hirr⟩
  have h3 : σ.holonomy (FreeGroup.of (0, 1)) = toMatrix p := by
    rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of]
    exact h2
  have h4 : toMatrix p * star (toMatrix p) = 1 := by rw [← toMatrix_star, ← map_mul, hpp, map_one]
  refine ⟨σ, 0, ⟨toMatrix p, ?_, ?_⟩, Tip.quat_injective (h1.trans (map_one _).symm),
    Subtype.ext ?_, fun h => ?_⟩
  · rw [← toMatrix_star, ← map_neg, star_eq_neg.2 (show p.re = 0 from rfl)]
  · rw [trace_toMatrix, show p.re = 0 from rfl, mul_zero, Complex.ofReal_zero]
  · change σ.holonomy _ * toMatrix p * star (σ.holonomy _) = toMatrix p
    rw [h3, mul_assoc, h4, mul_one]
  · have h5 : toMatrix p = 0 := congrArg Subtype.val h
    rw [h5, zero_mul] at h4
    exact zero_ne_one h4

end FurtherProofs.HitchinFlatness
