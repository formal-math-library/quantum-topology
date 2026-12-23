import Canon.Goldman.ParabolicPairing
import Canon.Lemmas.Gauge.UnitsLieAlgebra
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliHomeomorph
import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Canon.Lemmas.Goldman.Parabolic.RelatorChain
import Mathlib.Analysis.Quaternion

/-!
# A value of the parabolic pairing on the sphere with four holes

Around all four holes let the holonomy be the quaternion `i`, whose adjoint action changes the
sign of `j`.  Of the two cocycles with values `(j, 0, 0, j)` and `(0, j, 0, -j)` on the loops
the pairing is `-B (j, j) / 2`: the chain gives `0` and the boundary terms give everything.

## Main results

* `Surface.IsPresentedBySurfaceRelation.exists_cocycle`: cocycles with prescribed values.
* `Goldman.exists_parabolicCupPairing_fourHoledSphere`: the value, in both orders.
-/

open scoped Manifold ContDiff Quaternion commutatorElement

noncomputable section

namespace Surface.IsPresentedBySurfaceRelation

variable {π : Type*} [Group π] {r : ℕ} {c : Fin r → π}

/-- On the group of a sphere with holes a cocycle may have any values on the loops for which the
affine maps `X ↦ xⱼ + φ(cⱼ) • X` multiply to the identity. -/
theorem exists_cocycle {R V : Type*} [CommSemiring R] [AddCommGroup V] [Module R V]
    {a b : Fin 0 → π} (h : IsPresentedBySurfaceRelation a b c) (ρ : Representation R π V)
    (x : Fin r → V) (T : Fin r → Equiv.Perm V) (hT : ∀ j X, T j X = x j + ρ (c j) X)
    (hrel : (List.ofFn T).prod = 1) :
    ∃ u : π → V, (∀ γ δ, u (γ * δ) = u γ + ρ γ (u δ)) ∧ ∀ j, u (c j) = x j := by
  obtain ⟨Φ, hΦ⟩ := h.exists_hom (A := fun i => i.elim0) (B := fun i => i.elim0) (C := T)
    (by simpa using hrel)
  have hc : ∀ j, Φ (c j) = T j := fun j => by simpa using hΦ (Sum.inr j)
  let S : Subgroup π :=
    { carrier := {γ | ∀ X, Φ γ X = Φ γ 0 + ρ γ X}
      one_mem' := by simp
      mul_mem' := fun {γ δ} hγ hδ X => by
        rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hγ (Φ δ X), hγ (Φ δ 0),
          hδ X, map_add, Module.End.mul_apply, add_assoc]
      inv_mem' := fun {γ} hγ X => by
        apply (Φ γ).injective
        rw [hγ (_ + _), map_add, ← add_assoc, ← hγ, ← Module.End.mul_apply, ← map_mul,
          ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel]
        simp }
  have hS : ∀ γ, γ ∈ S := fun γ => by
    obtain ⟨w, rfl⟩ := h.1 γ
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact S.one_mem
    | of y =>
      rw [FreeGroup.lift_apply_of]
      rcases y with (i | i) | j
      · exact i.elim0
      · exact i.elim0
      · intro X; simp [hc, hT]
    | inv_of y hy => rw [map_inv]; exact S.inv_mem hy
    | mul y z hy hz => rw [map_mul]; exact S.mul_mem hy hz
  refine ⟨fun γ => Φ γ 0, fun γ δ => ?_, fun j => by simp [hc, hT]⟩
  show Φ (γ * δ) 0 = Φ γ 0 + ρ γ (Φ δ 0)
  rw [map_mul, Equiv.Perm.mul_apply, ← hS γ]

end Surface.IsPresentedBySurfaceRelation

namespace Goldman

variable {π : Type} [Group π] {a b : Fin 0 → π} {c : Fin 4 → π}

/-- The Lie algebra of the nonzero quaternions. -/
abbrev QuaternionLieAlgebra : Type := GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ


/-- **The sphere with four holes and holonomy `i` around each.**  Two parabolic cocycles pair to
`-B (j, j) / 2`, and to `B (j, j) / 2` in the other order, on the chain of the relation. -/
theorem exists_parabolicCupPairing_fourHoledSphere
    (h : Surface.IsPresentedBySurfaceRelation a b c) :
    ∃ (i : ℍ[ℝ]ˣ) (j : QuaternionLieAlgebra) (φ : π →* ℍ[ℝ]ˣ) (u v : π → QuaternionLieAlgebra)
        (ξ η : Fin 4 → QuaternionLieAlgebra),
      @id ℍ[ℝ] j = ⟨0, 0, 1, 0⟩ ∧ (∀ k, φ (c k) = i) ∧
      (∀ x y, u (x * y) = u x + LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ x) (u y)) ∧
      (∀ x y, v (x * y) = v x + LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ x) (v y)) ∧
      (∀ k, u (c k) = ξ k - LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ (c k)) (ξ k)) ∧
      (∀ k, v (c k) = η k - LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ (φ (c k)) (η k)) ∧
      ∀ B : LinearMap.BilinForm ℝ QuaternionLieAlgebra,
        parabolicCupPairing 𝓘(ℝ, ℍ[ℝ]) B φ (relatorChain a b c) c ξ u v = -(1 / 2) * B j j ∧
        parabolicCupPairing 𝓘(ℝ, ℍ[ℝ]) B φ (relatorChain a b c) c η v u = 1 / 2 * B j j := by
  let i : ℍ[ℝ]ˣ := ⟨Quaternion.ofFour 0 1 0 0, Quaternion.ofFour 0 (-1) 0 0,
    by ext <;> simp, by ext <;> simp⟩
  let j : QuaternionLieAlgebra := (Quaternion.ofFour 0 0 1 0 : ℍ[ℝ])
  have hi4 : i * i * i * i = 1 := by ext <;> simp [i]
  set A := LieGroup.adRepresentation 𝓘(ℝ, ℍ[ℝ]) ℍ[ℝ]ˣ
  have hj : A i j = -j := by
    refine (Units.mfderiv_conj_apply i (@id ℍ[ℝ] j)).trans ?_
    show _ = -(Quaternion.ofFour 0 0 1 0 : ℍ[ℝ])
    ext <;> simp [i, j]
  have hA4 : ∀ X, A i (A i (A i (A i X))) = X := fun X => by
    simp only [← Module.End.mul_apply, ← map_mul, ← mul_assoc, hi4, map_one, Module.End.one_apply]
  obtain ⟨φ, hφ⟩ := h.exists_hom (A := fun k => k.elim0) (B := fun k => k.elim0)
    (C := fun _ : Fin 4 => i) (by simpa [List.ofFn_succ, mul_assoc] using hi4)
  have hφc : ∀ k, φ (c k) = i := fun k => by simpa using hφ (Sum.inr k)
  let T : QuaternionLieAlgebra → Equiv.Perm QuaternionLieAlgebra := fun x =>
    ⟨fun X => x + A i X, fun X => A i (A i (A i (X - x))),
      fun X => by simp [hA4], fun X => by simp [hA4]⟩
  have hT : ∀ (x : Fin 4 → QuaternionLieAlgebra) k X,
      T (x k) X = x k + (A.comp φ) (c k) X := fun x k X => by
    simp [T, hφc]
  have hrel : ∀ x : Fin 4 → QuaternionLieAlgebra, x 0 + A i (x 1 + A i (x 2 + A i (x 3))) = 0 →
      (List.ofFn fun k => T (x k)).prod = 1 := fun x hx => Equiv.ext fun X => by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply, T, Equiv.coe_fn_mk, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, map_add, hA4]
    simp only [map_add] at hx
    rw [show (Fin.succ 2 : Fin 4) = 3 from rfl]
    linear_combination (norm := abel) hx
  obtain ⟨u, hu, hu'⟩ := h.exists_cocycle (A.comp φ) ![j, 0, 0, j] (fun k => T (![j, 0, 0, j] k))
    (hT _) (hrel _ (by simp [hj]))
  obtain ⟨v, hv, hv'⟩ := h.exists_cocycle (A.comp φ) ![0, j, 0, -j]
    (fun k => T (![0, j, 0, -j] k)) (hT _) (hrel _ (by simp [hj]))
  refine ⟨i, j, φ, u, v, fun k => (1 / 2 : ℝ) • ![j, 0, 0, j] k,
    fun k => (1 / 2 : ℝ) • ![0, j, 0, -j] k, rfl, hφc, hu, hv, fun k => ?_, fun k => ?_,
    fun B => ?_⟩
  · rw [hu', hφc]; fin_cases k <;> simp [map_smul, hj] <;> module
  · rw [hv', hφc]; fin_cases k <;> simp [map_smul, hj] <;> module
  have h1 : ∀ {w : π → QuaternionLieAlgebra},
      (∀ x y, w (x * y) = w x + (A.comp φ) x (w y)) → w 1 = 0 :=
    fun hw => by simpa using hw 1 1
  have hchain : ∀ w₁ w₂ : π → QuaternionLieAlgebra,
      (∀ x y, w₁ (x * y) = w₁ x + (A.comp φ) x (w₁ y)) →
      cupPairing 𝓘(ℝ, ℍ[ℝ]) B φ (relatorChain a b c) w₁ w₂ =
        B (w₁ (c 0)) (A i (w₂ (c 1))) +
          B (w₁ (c 0) + A i (w₁ (c 1))) (A i (A i (w₂ (c 2)))) +
          B (w₁ (c 0) + A i (w₁ (c 1)) + A i (A i (w₁ (c 2)))) (A i (A i (A i (w₂ (c 3))))) := by
    intro w₁ w₂ hw
    rw [cupPairing_eq_linearCombination_comp, relatorChain_eq, fanChain]
    simp [QuasiHamiltonian.handleLetters, List.ofFn_succ]
    erw [Fin.sum_univ_four]
    simp [hw, h1 hw, hφc, map_add, A]
    ring
  refine ⟨?_, ?_⟩
  · rw [parabolicCupPairing, hchain u v hu]
    simp [hu', hv', hj, Fin.sum_univ_succ]
  · rw [parabolicCupPairing, hchain v u hv]
    simp [hu', hv', hj, Fin.sum_univ_succ]
    ring

end Goldman
